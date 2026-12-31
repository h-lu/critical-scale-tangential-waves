# Lean formalization

This project formalizes eight principal declarations and 28 supporting declarations of Haibo Lu's [53-page paper](../critical-waves/pdf/critical-waves.pdf). The exact declaration names are listed in [comparator.json](comparator.json), with paper correspondence in [CORRESPONDENCE.md](CORRESPONDENCE.md) and [formalization.yaml](formalization.yaml).

- Statement imports: [IndependentChallenge.lean](IndependentChallenge.lean). The frozen statement templates intentionally use proof placeholders; they are isolated from the solution.
- Solution import: [Proofs/Complete.lean](Proofs/Complete.lean). All 36 target proofs are complete; their only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
- The resource optimization preserves all 36 frozen target types and proof bodies, with equivalent integer-computation rewrites in internal proofs.
- Local exact comparison and a joint independent Con-Ron replay accepted 106,340 declarations. Hosted independent verification is tracked by the [official CI workflow](https://github.com/h-lu/critical-scale-tangential-waves/actions/workflows/lean.yml).

## Reproduce

With the pinned Lean toolchain and dependency manifest:

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build IndependentChallenge Proofs.Complete
```

The official CI separately builds and compares challenge and solution, checks allowed axioms, and performs independent kernel replay. See [LICENSE](LICENSE) and [NOTICE](NOTICE) for software and third-party terms. The paper retains its original CC BY 4.0 license.
