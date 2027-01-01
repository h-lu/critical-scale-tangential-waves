# Critical-scale tangential waves at an exchange of stabilities

[![Lean independent verification](https://github.com/h-lu/critical-scale-tangential-waves/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/critical-scale-tangential-waves/actions/runs/53000435448)

**Formalization scope:** 8 principal and 28 supporting results (36/36 official pass). See [paper-to-declaration correspondence](formalization/CORRESPONDENCE.md); NanoDa timed out as a non-blocking advisory, so this is not a three-kernel acceptance claim.

**Haibo Lu · Shanghai Institute of Technology**

[Read the paper (53 pages)](critical-waves/pdf/critical-waves.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25721412) · [Hexagon preprint](https://hexagonmath.org/2612.10488v1) · [Alternative verification (PDF)](critical-waves/pdf/Verification.pdf) · [Reproduction guide](critical-waves/README.md)

## Problem and significance

When two roots of a nonlinear reaction intersect transversely, a singularly perturbed solution may form a thin layer tracking their pointwise maximum. Existing methods for exchange of stabilities describe normal profiles, and earlier work on a disk finds local bifurcations of nonradial layers. Here the question is what happens when the tangential wavelength is as short as the thickness of the layer, on a general smooth closed curve.

For a smooth bounded connected plane domain Ω, let smooth functions $p,q$ have a single smooth closed interface $\Sigma=\lbrace q=0\rbrace$ lying strictly inside Ω, with $\kappa=\lVert\nabla q\rVert\gt0$ there. The equation is

$$
-h^3\Delta u+(u-p)^2-q^2=0,\qquad \partial_\nu u=0\text{ on }\partial\Omega,
$$

where $h=\varepsilon^{2/3}$ and $m=p+\lvert q\rvert$. If the tangential derivatives of the layer are slower than the critical scale, the limiting layer depends only on the normal coordinate. At the critical scale both coordinates matter: the local normal and tangential lengths are $h\kappa^{-1/3}$ and the amplitude unit is $h\kappa^{2/3}$.

The original exchange-of-stabilities problem was studied by [Butuzov, Nefedov and Schneider (2001)](https://doi.org/10.1006/jdeq.2000.3904) and [Karali and Sourdis (2012)](https://doi.org/10.1016/j.anihpc.2011.09.005), among others. The new contribution connects a full two-dimensional profile classification to exact waves and spectral oscillation on a curved interface.

## Main results

### 1. Classification of matched critical-scale profiles

The inner equation, with normal variable $s$ and tangential variable $z$, is

$$
-U_{ss}-U_{zz}+U^2=s^2,
\qquad \sup_{(s,z)\in\mathbb R^2}\bigl\lvert U(s,z)-\lvert s\rvert\bigr\rvert\lt\infty.
$$

The paper proves that the complete list, up to tangential translation, consists of two line states $V_-$ and $V_+$, one localized pulse, and one periodic wave for each least period $L\gt L_{\ast}=2\pi/k_{\ast}$. Here the negative normal eigenvalue of $-\partial_s^2+2V_-$ is $-k_{\ast}^2$.

In terms of the deficit $W=V_+-U$, the complete list is

$$
0,\quad V_+-V_-,\quad Q,\quad W_L\ (L\gt L_{\ast}).
$$

The pulse has Morse index one. On a tangential cylinder of circumference $T$, a wave of least period $L=T/n$ exists exactly for positive integers $n\lt T/L_{\ast}$. It has Morse index $2n-1$ and one-dimensional translation kernel. This is a classification of all matched cells in the stated planar model, not merely a local bifurcation.

### 2. Exact Neumann waves on a general closed interface

The frequency $k(j)$ is strictly decreasing with flux $j$. For the original bounded-domain Neumann problem, the paper constructs an effective frequency $K_h(y,I)$ and phase integral $D_h(I)=\int_\Sigma K_h(y,I)\,dy$. For fixed $P_{\ast}\gt0$, small $h$, and the stated flux range $0\lt I_0\lt I_{\max}$, each positive integer $n$ satisfying

$$
D_h(I_0)\leq 2\pi n h\leq D_h(h^{P_{\ast}})
$$

selects a unique flux $I$ with $D_h(I)=2\pi nh$. Critical phases give exact solutions with $n$ tangential crests. There are at least two distinct solutions for each such $n$. The Morse index is $2n-1$ or $2n$, determined by the sign of a simple, super-algebraically small phase eigenvalue. In particular, the construction yields order $h^{-1}$ admissible winding numbers on suitable fixed flux bands.

### 3. Oscillation theorem near the zero spectral level

For layers in the bounded scaled-deficit class, the paper introduces a Gaussian-weighted scalar average $G_hv$ of each real eigenmode $v$ across normal sections. If the scaled eigenvalue lies in the stated fixed near-zero window, the average has exactly

$$
2\lfloor i/2\rfloor
$$

simple zeros along the interface, where eigenvalues are ordered from $i=1$ with multiplicity. The multiplicity is at most two, and the gap between every other level is bounded below by $e^{-C/h}$. The count concerns the Gaussian average, not all nodal lines of the two-dimensional eigenfunction.

## Proof and scope

The approach combines normal profile analysis, global continuation via a conserved stress, strict frequency monotonicity, phase quantization and a two-coordinate spectral system on normal sections. Three computer-assisted inequalities are integral to the proof; their input data, scripts and two independent computational approaches are included. The results concern the stated elliptic model in the plane; global connection of the nonradial disk branches and the general higher-dimensional analogue are not established here.

## Reproduce

The immutable source bundle is in [critical-waves/](critical-waves/), with its own SHA-256 manifest, TeX, two numerical inputs, programs and complete instructions. From that folder:

```sh
sh verify.sh check     # integrity and structural checks
sh verify.sh margins   # exact rational margin checks
sh verify.sh primary   # primary proof calculations (dependencies required)
sh verify.sh alternate # alternative computations (dependencies required)
sh verify.sh pdf       # compile the article
sh verify.sh note      # compile the alternative-computation note
```

See the [detailed reproduction guide](critical-waves/README.md) for package versions, expected results and the distinction between data integrity, numerical inequalities and analytic proof.

Paper and original scholarly material: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [PAPER-LICENSE.md](PAPER-LICENSE.md) for the precise scope. The manuscript contains the author's AI-use disclosure.

## Lean formalization


The [Lean project](formalization/) contains exact formal proofs of **8 principal results and 28 supporting results**, with a [paper-to-declaration map](formalization/CORRESPONDENCE.md). All 36 passed local exact comparison and a joint independent Con-Ron replay. The [official verification run](https://github.com/h-lu/critical-scale-tangential-waves/actions/runs/53000435448) passed all 36 targets at the pinned proof commit. Lean's default kernel and Con-Ron accepted the solution (106,340 declarations); the advisory NanoDa check timed out at its resource limit, which the official report explicitly marks as non-blocking. This is an official pass, not a claim of three-kernel acceptance. The original paper and its license remain unchanged; original Lean code is Apache-2.0.
