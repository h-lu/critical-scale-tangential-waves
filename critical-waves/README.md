# Critical-scale tangential waves at an exchange of stabilities

Haibo Lu · Shanghai Institute of Technology

Read [the article](pdf/critical-waves.pdf) for the proofs, including the three finite calculations in Appendices A–C. [The optional note](pdf/Verification.pdf) explains three alternative verifications. The two data files are proof inputs. All arithmetic checks work offline once the listed packages are installed.

## Start here

Use a POSIX shell with GNU coreutils and grep. Run the commands from the extracted `critical-waves` directory. If an extractor discards Unix execute bits, use `sh verify.sh` in place of `./verify.sh`. Use Python 3.10 or later for the structural checks. The reference environment for the pinned packages is CPython 3.14.4 on Linux.

```sh
./verify.sh check
```

This checks `SHA256SUMS` against all supplied files except the manifest itself. It then checks both input digests, the continuous rate partition, the 26 polynomial records, harmonic restrictions, endpoint identities and frequency intervals. It requires only the Python standard library. It does not establish the inequalities.

If you run `period_check.py` or `period_balls.py` directly, compare the SHA-256 digest printed after `witness` with the digest at the start of Appendix C. The `primary` and `alternate` commands check `data/wave.txt` automatically.

## Reproduce the main calculation

If the Python packages are absent, create a virtual environment before running the checks. Only the installation step may require a network connection.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
./verify.sh primary
```

The primary calculation uses SymPy 1.14.0 and python-flint 0.9.0. Each command stops on failure. Keep assertions enabled. The driver uses `python3 -E -B` to ignore Python environment flags and avoid bytecode files. The following tests run after the integrity check.

| Proof | Program in `scripts/` | Expected result |
| --- | --- | --- |
| Lemma 3.3, Appendix A.1–A.3 | `crest_moments.py` | Exact series, moment, polynomial and derivative identities. The maximum of the 40 coefficients is −1271/787500. |
| Lemma 3.3, Appendix A.4 | `crest_boxes.py` | 39,191 nodes. The 19,596 leaves split into 172 energy, 1,098 curvature and 18,326 sign tests. Maximum depth 28. |
| Lemma 5.2, Appendix B | `section_cone.py --compare data/section-cone.tsv` | 576 finite elements. Recompute and match 50 contiguous intervals of maximum depth 11, followed by the ray from 32 to infinity. |
| Lemma 6.2, Appendix C | `period_check.py data/wave.txt` | Check the upper profile, the small-amplitude family, both normal thresholds, 24 whole frequency intervals from 1.62 down to 0.32, joins and terminal traces. The largest matrix has dimension 195. |
| Appendix C.1 | `margins.py` | Rational comparisons give upper residual below 1.237 × 10⁻¹⁰, small-amplitude residual below 6 × 10⁻⁸, derivative below 8 × 10⁻⁸ and 400r/δ² below 643/1000 on all 24 intervals. |

The tests bound functions on entire intervals by their coefficients. The spectral test includes the contribution of omitted modes, rounding errors and every elimination step.

The two residual summaries in `period_check.py` use `~` for values rounded to nearest, both when run directly and through `verify.sh`. For example, the computed bound for the upper profile rounds down to 1.236 × 10⁻¹⁰. The proof uses a tolerance of 10⁻⁸. The rational assertions in `margins.py` establish the sharper bounds in the table, including the strict upper bound of 1.237 × 10⁻¹⁰. To check those comparisons without matrix elimination, use `./verify.sh margins`.

## Alternative calculations

With the virtual environment active, run

```sh
python3 -m pip install -r requirements-alternate.txt
./verify.sh alternate
```

This adds NumPy 2.5.2 and SciPy 1.18.0. The three sections of `Verification.tex` follow the order of the programs.

1. `crest_dual.py` uses different product bounds on 22,542 leaves of maximum depth 28.
2. `section_averages.py` works on 1,260 cells for all 51 entries of the rate partition. It uses interval elimination with a single negative border.
3. `period_balls.py data/wave.txt` uses 168-bit Arb balls, a different set of retained modes and a different bound on the rest. The maximum dimension is 271. Floating point eigenvectors only suggest integer columns. The proof tests strict diagonal dominance after congruence using balls. Trial columns may vary across numerical libraries.

## Build the documents

The modular article starts in `paper/main.tex`. Citations are embedded in the TeX. A full TeX Live installation supplies `amsart`, Latin Modern, `mathtools`, `amssymb`, `geometry`, `microtype` and `hyperref`. The reference builds use pdfTeX 1.40.28 (TeX Live 2025/Debian) and latexmk 4.87. No shell escape or bibliography program is needed.

```sh
./verify.sh pdf
./verify.sh note
cmp build/main.pdf pdf/critical-waves.pdf
cmp build/Verification.pdf pdf/Verification.pdf
```

The build commands allow local edits and write only to `build/`. The byte comparisons are intended for the reference TeX environment. Other releases of the fonts or TeX packages can change PDF bytes and pagination. Use a fresh extraction to repeat the integrity check after editing. With both sets of dependencies installed, `./verify.sh all` checks the delivered files, runs both sets of calculations and builds both documents.

The two immutable numerical inputs are `data/section-cone.tsv` and `data/wave.txt`. Appendix B specifies the rational partition procedure and Appendix C.1 specifies the nested integer arrays and their normalization. No numerical search for trial profiles is needed.
