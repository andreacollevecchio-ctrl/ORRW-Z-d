# Lean proof of Theorem 1.1

[`ORRW.Theorem11.main`](lean/ManuscriptTheorem11.lean) states and proves Theorem 1.1 of the [manuscript](../ORRW-Tra.tex) in one declaration. The [verification record](../verification/theorem-1.1/README.md) links parts (a)–(c) of the theorem to the Lean statement. The [status table](../README.md#formalisation-status-of-the-proof) in the main README lists, for each lemma and step of the proof, the Lean theorems that establish it.

The 615 modules here are byte-for-byte the sources of the verified commit [`6cb1336`](https://github.com/andreacollevecchio-ctrl/ORRW/commit/6cb13360350d5256223bee870756678f7d555d83) of the original `ORRW` repository. [`sources.sha256`](sources.sha256) is that commit's source manifest, unchanged. The module names stay flat, as in the verified build, for example `import ManuscriptPathLaw`.

## Layout

| Folder | Lake library | Modules | Contents |
| --- | --- | ---: | --- |
| [`prerequisites/`](prerequisites) | `ORRWPrerequisites` | 73 | Earlier results the proof builds on, starting from [`Theorem11.lean`](prerequisites/Theorem11.lean) |
| [`lean/`](lean) | `ORRWLean` | 529 | The main development, ending with [`ManuscriptTheorem11.lean`](lean/ManuscriptTheorem11.lean) |
| [`fine77/`](fine77) | `ORRWFine77` | 13 | The fine continuation, which discharges the fine return in `FirstReturnReduction` |
| [`audit/`](audit) | none | 3 | Direct test, two rank-four applications and the combined audit of 2,035 declarations |

The three libraries in [`../lakefile.toml`](../lakefile.toml) list their modules by name. Together they are exactly the 615 modules of the verified build. A new module must be added to the list for its folder. The audit files are run on their own, so they are not part of any library.

## Build and check

From the repository root, with [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Theorem11/audit/theorem11_main.lean
lake env lean -DwarningAsError=true Theorem11/audit/theorem11_application.lean
lake env lean -DwarningAsError=true Theorem11/audit/axioms.lean
(cd Theorem11 && sha256sum -c --quiet sources.sha256)
```

`lake exe cache get` downloads the prebuilt Mathlib for the pinned revision. `lake build` compiles the 615 modules in dependency order, running independent modules in parallel, with warnings treated as errors. The direct test prints the statement of `ORRW.Theorem11.main` and its axioms, which are `propext`, `Classical.choice` and `Quot.sound`. The last command checks the sources against the verified manifest.

Lean 4.19.0 is pinned in [`../lean-toolchain`](../lean-toolchain), and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` in [`../lakefile.toml`](../lakefile.toml). [`../lake-manifest.json`](../lake-manifest.json) pins Mathlib's own dependencies at the revisions recorded by that Mathlib commit.
