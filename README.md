# ORRW-Z-d

**Transience and diffusion for once-reinforced random walk on periodic lattices**  
Andrea Collevecchio and Pierre Tarrès

[Manuscript (PDF)](ORRW-Tra.pdf) · [LaTeX source](ORRW-Tra.tex) · [Theorem 1.1](https://github.com/andreacollevecchio-ctrl/ORRW-Z-d/blob/4641891a3cac28355947171e54b24c2e6b5bb882/ORRW-Tra.tex#L115-L138)

For sufficiently weak reinforcement, once-reinforced random walk on $\mathbb{Z}^d$ with $d \ge 4$ is transient and satisfies a functional invariance principle. Theorem 1.1 also covers periodic lattices of rank at least four under a [symmetry condition](https://github.com/andreacollevecchio-ctrl/ORRW-Z-d/blob/4641891a3cac28355947171e54b24c2e6b5bb882/ORRW-Tra.tex#L96-L104).

## Lean verification of Theorem 1.1

The independent rebuild of the Lean proof compiled all 615 modules. All 2,035 named axiom checks passed, including the check of `ORRW.Theorem11.main`. The record below links parts (a)–(c) of the standalone paper to the checked Lean statement. It distinguishes Lean’s kernel checks from the AI-assisted mathematical review.

- [Verification record and reproduction instructions](verification/theorem-1.1/README.md)
- [Independent verification report (PDF)](verification/theorem-1.1/ORRW_Theorem11_Independent_Verification_79B.pdf)
- [Complete verification evidence (ZIP)](verification/theorem-1.1/ORRW_Theorem11_79B_Evidence.zip)

The report, logs and evidence are hosted here. Rebuilding the proof requires access to the original `ORRW` repository. The [reproducibility notes](verification/theorem-1.1/README.md#reproducibility-notes) explain one difference in a compiled file’s checksum.
