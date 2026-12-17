# Verification of Theorem 1.1

[Report (PDF)](ORRW_Theorem11_Independent_Verification_79B.pdf) · [Evidence (ZIP)](ORRW_Theorem11_79B_Evidence.zip) · [Lean output for the theorem](Direct.log) · [Checksums](SHA256SUMS)

**The clean build and axiom audits passed.** This record accompanies Theorem 1.1 in the standalone manuscript. It documents the Lean proof in the original `ORRW` repository at [commit `6cb13360350d5256223bee870756678f7d555d83`](https://github.com/andreacollevecchio-ctrl/ORRW/commit/6cb13360350d5256223bee870756678f7d555d83). The [manuscript statement](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/ORRW.tex#L101-L118) and [Lean declaration](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/Theorem11/lean/ManuscriptTheorem11.lean#L16-L76) link to that exact revision.

The [original verification materials](https://github.com/andreacollevecchio-ctrl/ORRW/tree/f18ba406a7f0be57a22ddf0d011f50211b12ae21/verification/theorem-1.1) were added through [ORRW pull request #1](https://github.com/andreacollevecchio-ctrl/ORRW/pull/1). The PDF and ZIP here are byte-for-byte copies. The report’s manuscript line numbers refer to `ORRW.tex` in that original snapshot.

## Theorem 1.1 in the standalone manuscript

[Theorem 1.1](https://github.com/andreacollevecchio-ctrl/ORRW-Z-d/blob/4641891a3cac28355947171e54b24c2e6b5bb882/ORRW-Tra.tex#L115-L138) appears on page 4 of the [standalone paper](../../ORRW-Tra.pdf). The [definitions and symmetry condition](https://github.com/andreacollevecchio-ctrl/ORRW-Z-d/blob/4641891a3cac28355947171e54b24c2e6b5bb882/ORRW-Tra.tex#L83-L112) use “initial reinforced set” for the finite set of edges called the initial marking in the verification record. The graph, cutoff and Green constant are fixed before choosing the reinforcement parameter.

| Standalone manuscript | Corresponding conclusion | Lean output in this repository | Original Lean source |
| --- | --- | --- | --- |
| [(a) Green bound and transience](https://github.com/andreacollevecchio-ctrl/ORRW-Z-d/blob/4641891a3cac28355947171e54b24c2e6b5bb882/ORRW-Tra.tex#L119-L123) | The inverse-square bound counts time zero and holds for every starting vertex, cell and finite initial reinforced set $H$, with factor $a^{-\lvert H\rvert}$. The walk visits each vertex only finitely often almost surely. | [Lines 1–48](Direct.log#L1-L48) | [Lines 21–39](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/Theorem11/lean/ManuscriptTheorem11.lean#L21-L39) |
| [(b) Functional limit](https://github.com/andreacollevecchio-ctrl/ORRW-Z-d/blob/4641891a3cac28355947171e54b24c2e6b5bb882/ORRW-Tra.tex#L126-L131) | With no initial reinforced edges, the centered, interpolated genuine-jump walk converges in law on the half-line in the topology of uniform convergence on compact time intervals. The Brownian covariance is positive definite and independent of the starting vertex. | [Lines 49–55](Direct.log#L49-L55) | [Lines 40–42](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/Theorem11/lean/ManuscriptTheorem11.lean#L40-L42) |
| [(c) Nearest-neighbour lattice](https://github.com/andreacollevecchio-ctrl/ORRW-Z-d/blob/4641891a3cac28355947171e54b24c2e6b5bb882/ORRW-Tra.tex#L134-L137) | The same scalar variance appears in the limiting covariance and the second-moment estimate. It lies between $0.9/d$ and $1.1/d$ and equals $1/d$ at $a=1$. The $O_d(n^{0.56})$ error bound holds for every coordinate. | [Lines 56–101](Direct.log#L56-L101) | [Lines 43–60](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/Theorem11/lean/ManuscriptTheorem11.lean#L43-L60) |

## Lean verification

| Check | Result |
| --- | --- |
| Clean build | All 615 modules compiled from source with warnings treated as errors. No earlier ORRW objects were reused. |
| [Final theorem](Direct.log) | The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. |
| [Cumulative audit](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/Theorem11/audit/axioms.lean) | All 2,035 named declarations passed. The single-file run and seven batches agreed on every axiom set. |
| Kernel replay | Lean rechecked 13,630 distinct safe project declarations starting from external dependencies. |
| [Project-wide axiom check](all-axioms.log) | Traversal of 68,655 names found the same three axioms and no unsafe or partial dependency. |

Lean’s kernel checked the formal proof. ChatGPT (OpenAI) ran the clean build and compared the Lean definitions and quantifiers with the original statement of Theorem 1.1. This AI-assisted review found no discrepancy. The comparison with the standalone statement and hypotheses above also found no change to the mathematical claims. These comparisons are separate from human peer review. The kernel checks apply to the formal proof and do not certify each step of the rewritten prose proof.

## Reproduce the check

The [direct output](Direct.log) and [project-wide axiom check](all-axioms.log) can be read here. The same 615 sources, byte for byte, are now in [`Theorem11/`](../../Theorem11/README.md) of this repository. Lake builds them there, as described in [Building the Lean proof](../../README.md#building-the-lean-proof).

The commands below rebuild the original snapshot with its own build script. While the original `ORRW` repository is private, its source links and clone command require access to it. With Git, Bash and Lean’s `elan` toolchain manager installed, run these commands in a fresh directory. The first run requires network access for dependencies.

```bash
git clone https://github.com/andreacollevecchio-ctrl/ORRW.git ORRW-check
cd ORRW-check
git checkout --detach 6cb13360350d5256223bee870756678f7d555d83
lake update
lake exe cache get
bash Theorem11/build.sh
```

The snapshot pins [Lean 4.19.0](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/lean-toolchain) and [mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/lakefile.toml). The [build script](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/Theorem11/build.sh) uses an empty temporary directory, compiles every entry of the build order with `-DwarningAsError=true` and runs the cumulative audit. The independent build parallelized modules in dependency order. The archive includes its scripts and per-module logs.

The separate [direct test](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/Theorem11/audit/theorem11_main.lean) produced the [full statement and axiom report](Direct.log) from the freshly built modules.

```lean
import ManuscriptTheorem11

#check @ORRW.Theorem11.main
#print axioms ORRW.Theorem11.main
```

## Reproducibility notes

All 615 source digests matched the [source manifest](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/Theorem11/sources.sha256). Of the 615 fresh object digests, 614 matched the [historical record](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/Theorem11/logs/theorem11/compiled-objects.sha256). Repeated builds of `NearestNeighbourVariance.olean` produced the same new digest. Its [source](https://github.com/andreacollevecchio-ctrl/ORRW/blob/6cb13360350d5256223bee870756678f7d555d83/Theorem11/prerequisites/NearestNeighbourVariance.lean), seven local axiom checks and kernel replay passed. The original binary was unavailable, so the reason for the byte difference remains unresolved.

The prepared mathlib downloader skipped optional ProofWidgets assets. The changed downloader file was outside the proof imports. The archive records this difference and the corrections made to the review scripts, including the private-name handling in the extra kernel replay.

The PDF is the original report. In the distributed evidence archive, five machine-local path prefixes in a Python diagnostic were redacted and the archive manifest was updated. All Lean inputs and outputs are unchanged. The ZIP includes its own `README.md` and `SHA256SUMS`. No compiled project objects are distributed.
