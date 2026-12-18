# ORRW-Z-d

**Transience and diffusion for once-reinforced random walk on periodic lattices**  
Andrea Collevecchio and Pierre Tarrès

[Manuscript (PDF)](ORRW-Tra.pdf) · [LaTeX source](ORRW-Tra.tex) · [Lean proof](Theorem11/README.md) · [Verification record](verification/theorem-1.1/README.md)

For sufficiently weak reinforcement, once-reinforced random walk on $\mathbb{Z}^d$ with $d \ge 4$ is transient and satisfies a functional invariance principle. Theorem 1.1 also covers periodic lattices of rank at least four under a symmetry condition. The theorem is formalised and proved in Lean 4 as the single declaration [`ORRW.Theorem11.main`](Theorem11/lean/ManuscriptTheorem11.lean#L21-L60).

## Main result

**The walk.** Let $G$ be a connected undirected simple graph with at least two vertices and bounded degrees, and fix $a>0$. Every edge starts with weight one. At each jump the walk crosses an edge incident to its current vertex, chosen with probability proportional to its weight. The first time an edge is traversed, its weight becomes $1/a$. A finite set $H$ of edges may be reinforced at time zero, the *initial reinforced set*. $W_n$ is the vertex after $n$ jumps, and $\mathbb P_{a,H}^v$, $\mathbb E_{a,H}^v$ refer to the walk started at $v$.

**Periodic lattices.** Let $I$ be a finite nonempty set of types. The vertices are the pairs $(x,i)$ with $x\in\mathbb Z^d$ and $i\in I$, and the cell at $x$ is $C_x=\{(x,i):i\in I\}$. The graph is a *periodic lattice of rank $d$* if it is connected, has bounded degrees and is invariant under translations of the cells. Write $\pi(x,i)=x$, and use the Euclidean norm $|\cdot|$ on cell coordinates.

**Symmetry condition (sym).** $G$ has a finite family $\mathcal S$ of graph automorphisms $g(x,i)=(A_gx+b_{g,i},\varphi_g(i))$, where $A_g$ is an integer matrix of determinant $\pm1$, $b_{g,i}\in\mathbb Z^d$ and $\varphi_g$ is a permutation of $I$, such that

$$\{u\in\mathbb R^d : A_gu=u \text{ for every } g\in\mathcal S\}=\{0\}.$$

**Green function.** $\mathcal G_{a,H}(v,x)=\sum_{n\ge0}\mathbb P_{a,H}^v(\pi W_n=x)$ is the expected number of visits to the cell $C_x$, counting time zero.

> **Theorem 1.1.** Let $G$ be a periodic lattice of rank $d\ge4$ which satisfies (sym). There exist $a_G\in(0,1)$ and $C_G<\infty$ such that the following holds for $a_G\le a\le1$.
>
> **a)** For every starting vertex $v$, every $x\in\mathbb Z^d$ and every finite initial reinforced set $H$,
>
> $$\mathcal G_{a,H}(v,x)\le\frac{a^{-|H|}\,C_G}{(1+|x-\pi v|)^2}.$$
>
> In particular the walk is transient.
>
> **b)** Suppose that $H=\varnothing$, and let $Z^{(n)}$ be the linear interpolation of $Z^{(n)}_{k/n}=(\pi W_k-\pi v)/\sqrt n$, $k\ge0$. Then $Z^{(n)}\Rightarrow(\Sigma_{G,a}^{1/2}B_t)_{t\ge0}$ in distribution, in the topology of uniform convergence on compact time intervals. Here $B$ is a standard $d$-dimensional Brownian motion and $\Sigma_{G,a}$ is a positive definite matrix which does not depend on $v$.
>
> **c)** On the nearest-neighbour lattice $\mathbb Z^d$, $\Sigma_{G,a}=\sigma_{d,a}^2\,\mathrm{Id}$ with $0.9/d\le\sigma_{d,a}^2\le1.1/d$ and $\sigma_{d,1}^2=1/d$. Moreover, $\mathbb E_a^0[(W_n^{(1)})^2]=n\sigma_{d,a}^2+O_d(n^{0.56})$.

The statement is [Theorem 1.1 in the manuscript](ORRW-Tra.tex#L122-L145), with the definitions in [lines 90–119](ORRW-Tra.tex#L90-L119).

## Formalisation status

**Theorem 1.1 is fully formalised and proved.** [`ORRW.Theorem11.main`](Theorem11/lean/ManuscriptTheorem11.lean#L21-L60) proves parts a)–c) in one declaration. Its only outer hypotheses are `d : ℕ` and `4 ≤ d`. The graph, its symmetries, the reinforcement parameter, the start, the cell and the initial reinforced set are all quantified inside the statement, in the same order as in the theorem, so no step of the proof is assumed.

- Lean 4.19.0 and Mathlib `c44e0c8` check every module with warnings treated as errors.
- `#print axioms ORRW.Theorem11.main` reports only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Mathlib. None of the 13,630 declarations in the 615 modules uses any other axiom, so nothing is left as `sorry` and no axiom is added.
- Lean's kernel rechecks all 13,630 declarations when they are replayed from the compiled files.

| Part of Theorem 1.1 | In `ORRW.Theorem11.main` | Status |
| --- | --- | --- |
| Setting: periodic lattice of rank $d\ge4$ with (sym), and the law of the walk | Binders `d`, `4 ≤ d`, [`ManuscriptGraph d I`](Theorem11/lean/ManuscriptPeriodicGraph.lean) and [`SymmetryFamily G F`](Theorem11/lean/ManuscriptGeometry.lean). A conjunct proves that every finite path of the formal walk has the ORRW probability, with weights 1 and $1/a$ ([`edgeWeight`, `pathProbability`](Theorem11/lean/ManuscriptTransitionWeights.lean)) | ✅ Formalised |
| a) Green bound with the factor $a^{-\lvert H\rvert}$, and transience | First conjunct, for every start, cell and finite set $H$. Transience: almost surely every vertex is visited finitely often | ✅ Proved |
| b) Functional limit, $\Sigma_{G,a}$ positive definite and independent of $v$ | First conjunct, convergence in law on $C([0,\infty),\mathbb R^d)$ with the compact-open topology | ✅ Proved |
| c) $\mathbb Z^d$: $0.9/d\le\sigma^2_{d,a}\le1.1/d$, $\sigma^2_{d,1}=1/d$, second moment $n\sigma^2_{d,a}+O_d(n^{0.56})$ | Second conjunct | ✅ Proved |

In a few places the Lean statement is slightly stronger than the printed one. $H$ may contain non-edges, which count in $\lvert H\rvert$ but never move the walk. Transience is stated for every $H$. The second-moment bound holds for every coordinate, with one constant for all $a$.

## Formalisation status of the proof

The Lean proof follows the strategy of the manuscript: the proposal construction, the restart estimates, the multiscale induction and the time change from steps to jumps. It is organised in its own modules, and a few steps are carried out differently. The table lists each result used in the proof of Theorem 1.1 and the Lean theorems that establish it.

- **✅ Proved.** The Lean proof establishes this result or step, and `ORRW.Theorem11.main` depends on the theorems listed. Most are stated on the proposal clock of Section 3.1. Where the manuscript assumes inductive estimates such as $\mathsf S(j)$, the Lean theorem takes them as explicit premises, and the induction of Section 4.9 discharges them.
- **↪ Other route.** `main` does not use the manuscript's argument for this step. The Lean proof obtains what the step is used for in another way, as described.

The dependencies were checked by computing every declaration that the proof of `main` uses. The match between an intermediate Lean statement and the printed lemma was checked by reading, not by Lean. Only the final theorem's statement was audited binder by binder against the manuscript. Lean guarantees the final theorem whatever the form of the intermediate steps.

Lean paths below are relative to `Theorem11/`.

### Section 2. Percolation and change of measure

| Manuscript | Content | Lean | Status |
| --- | --- | --- | --- |
| [Formal construction](ORRW-Tra.tex#L207-L229) | ORRW as a walk on a bond-percolation cluster, using geometric thresholds and Poisson clocks | Not needed. The walk is built directly from proposals (Section 3.1). [`marked_path_law`](Theorem11/lean/ManuscriptPathLaw.lean#L98) identifies its law with ORRW | ↪ Other route |
| [Initial reinforced set](ORRW-Tra.tex#L231-L239) | $\mathbb E_{a,H}^v[\Phi(W)]\le a^{-\lvert H\rvert}\,\mathbb E_a^v[\Phi(W)]$ | The factor $a^{-\lvert H\rvert}$ in the Green bound is proved on the proposal stream: [`marked_stream_green`](Theorem11/lean/MarkedGenuineGreen.lean#L47), [`marked_jump_green_of_fresh_bounds`](Theorem11/lean/MarkedGenuineGreen.lean#L170) | ↪ Other route |
| [Change of measure at a restart](ORRW-Tra.tex#L241-L283) | Density of the walk with a reinforced past, relative entropy, and $P_H(A)\ge\exp\{-(\mathrm{Ent}+\log2)/p\}$ | Replaced by a direct cost on proposal rows. [`retryRowSafeMass`](Theorem11/prerequisites/MarkedRestart.lean#L226), [`retrySafeOnPath`](Theorem11/prerequisites/MarkedRestart.lean#L366) and [`retryOneAttempt`](Theorem11/prerequisites/MarkedRestart.lean#L665) give agreement probability at least $p\,e^{-2(1-a)CV/p}$ in terms of the Green potential $V$ of the past | ↪ Other route |

### Sections 3 and 4. The main lemmas and transience on periodic lattices

| Manuscript | Content | Lean | Status |
| --- | --- | --- | --- |
| [Lazy walk and proposals](ORRW-Tra.tex#L291-L306) | Proposals of uniform labels and uniform numbers; the jump chain has the law of $W$ | [`tick`, `localTick`](Theorem11/prerequisites/Theorem11.lean#L1136-L1160), [`tickLaw`](Theorem11/prerequisites/Theorem11.lean#L1284), [`PeriodicGraph.table`](Theorem11/prerequisites/PeriodicProposalRealization.lean#L65), [`marked_path_law`](Theorem11/lean/ManuscriptPathLaw.lean#L98) | ✅ Proved |
| [Coordinates](ORRW-Tra.tex#L309-L317) | $\Gamma$ positive definite, $n^{-1}\mathrm{Cov}(\pi X_n)=\Gamma+O(n^{-1/2})$ | [`unreinforcedPositiveCovariance`](Theorem11/prerequisites/PositiveCovariance.lean#L190) | ✅ Proved |
| [Synchronisation block](ORRW-Tra.tex#L323-L327) | An event of probability at least $c_G$ that brings every walk to the root type | [`forcingBlockMass`](Theorem11/prerequisites/Theorem11.lean#L1308), [`forcingUniformLower`](Theorem11/prerequisites/Theorem11.lean#L1977) | ✅ Proved |
| [Inductive estimates](ORRW-Tra.tex#L330-L383) | Restart estimate $\mathsf S(n)$, good-steps estimate $\mathsf D(b)$, local comparison at scale $R$ | $\mathsf S(n)$ is [`SpliceStage`](Theorem11/prerequisites/ControllerGreenStep.lean#L50). $\mathsf D(b)$ enters through the controller data of [`freshData_of_childData`](Theorem11/lean/PeriodicEntranceFromController.lean#L101). The local comparison stops are in [`radialControllerStop_min`](Theorem11/prerequisites/RadialRecord.lean#L439) | ✅ Defined and used |
| [Lemma 3.1](ORRW-Tra.tex#L389-L395) | Coupling of a fresh walk with Brownian motion $B^Q$, with error $m^{0.49}$ outside probability $m^{-15}$, and $0.9\,\mathrm{Id}\le Q\le1.1\,\mathrm{Id}$ | Proof steps: [`proposalPairMaximum`](Theorem11/prerequisites/Theorem11.lean#L4491), [`meanFromSymmetries`](Theorem11/prerequisites/Theorem11.lean#L4715), [`rootVarianceSplice`](Theorem11/prerequisites/Theorem11.lean#L4791), [`proposalPathMaximum`](Theorem11/prerequisites/Theorem11.lean#L4979). Coupling: [`proposalBrownianCoupling`](Theorem11/prerequisites/BrownianCoupling.lean#L300), [`coupledBrownianPath`](Theorem11/prerequisites/BrownianCoupling.lean#L504). Covariance: [`periodicHorizonSpectrum`](Theorem11/prerequisites/PeriodicCovariance.lean#L638) | ✅ Proved |
| [Lemma 3.2](ORRW-Tra.tex#L398-L404) | $G_n(x)\le C(1+\lvert x\rvert)^{-2}$ uniformly in $n$ and the starting type | [`proposalGreenUniform`](Theorem11/prerequisites/GreenTelescope.lean#L678), with [`stoppedAnnulusCrossing`](Theorem11/prerequisites/StoppedAnnulusComparison.lean#L655), [`proposalSigmaHitBound`](Theorem11/prerequisites/RadialRecord.lean#L678), [`proposalVisitCapBound`](Theorem11/prerequisites/VisitCap.lean#L494) and [`greenTelescope`](Theorem11/prerequisites/GreenTelescope.lean#L100) | ✅ Proved |
| [Lemma 3.3](ORRW-Tra.tex#L411-L413) | A continuation and a fresh walk stay within $m^{0.05}$ outside probability $m^{-450}$ | [`retryAllFail`](Theorem11/prerequisites/MarkedRestart.lean#L806), [`retryScheduleError`](Theorem11/prerequisites/MarkedRestart.lean#L1239), [`retrySynchronizedAtStop`](Theorem11/prerequisites/MarkedRestart.lean#L1317), [`retryTrialRateFromLog`](Theorem11/prerequisites/MarkedRestart.lean#L1416). The single stopped form [`retryStoppedError`](Theorem11/prerequisites/MarkedRestart.lean#L1255) is also proved but is not on the final route | ✅ Proved |
| [Lemma 3.4](ORRW-Tra.tex#L419-L421) | No cell is visited more than $h^{0.6}$ times, outside probability $h^{-A}$ | [`lemma34`](Theorem11/prerequisites/CellVisits.lean#L215), [`lemma34ForMarkedProposalsUniform`](Theorem11/prerequisites/MarkedReturnBound.lean#L500) | ✅ Proved |
| [Lemma 3.5](ORRW-Tra.tex#L425-L435) | Weighted occupation sum at most $C_{\log}\log R$, with at most $C_{\log}R^2\log R$ steps, outside probability $R^{-A}$ | [`lemma35`](Theorem11/prerequisites/OccupationEstimates.lean#L132) | ✅ Proved |
| [$\mathsf D(R)$ at the initial scales](ORRW-Tra.tex#L805-L806) | The good-steps estimate for $R_0\le R\le R_*$ | [`relaxed_of_log`](Theorem11/prerequisites/InitialControllerScales.lean#L255) | ✅ Proved |
| [Lemma 3.6](ORRW-Tra.tex#L444-L450) | Separated tangent points with Brownian escape weights of total at least $c\sqrt k$ | Geometry and weights: [`flux_of_tangentNet`](Theorem11/lean/EscapeSelection.lean#L197), producing the data [`Flux`](Theorem11/lean/CatalogueFlux.lean#L15). Brownian escape probabilities: [`reversed_escape`](Theorem11/lean/TangentReversal.lean#L167), [`aggregate_tangent_weights`](Theorem11/lean/TangentReversal.lean#L263), [`coarse_trigger_flux_at_rate`](Theorem11/lean/CoarseTriggerFlux.lean#L14) | ✅ Proved |
| [Lemma 3.7](ORRW-Tra.tex#L507-L514) | Exponential bound for the balls of a list to receive $L_l$ visits each | [`ObservedWeightedTrials.tail`](Theorem11/prerequisites/WeightedTrials.lean#L711). The proposal-clock form [`proposalWeightedTrialBound`](Theorem11/prerequisites/WeightedTrials.lean#L859) is also proved but is not on the final route | ✅ Proved |
| [Section 4.6](ORRW-Tra.tex#L866-L970), bad centres at two smaller scales | Few separated failed centres, accumulation, and the annulus properties (A1), (A2) | [`controller_step_of_candidate_trials`](Theorem11/lean/CatalogueController.lean#L23), which organises the centres and lists into finite catalogues | ✅ Proved |
| [Section 4.7](ORRW-Tra.tex#L972-L993), comparisons up to the first violation | Narrow and wide comparisons with Brownian motion, as needed for Lemma 3.5 | [`occupationComparisonScalesWeak`](Theorem11/lean/PolicyOuterWeakBudget.lean#L27) | ✅ Proved |
| [(T1) Entrance](ORRW-Tra.tex#L998-L1003) | A fresh tube event transferred to the walk that keeps its past | [`entranceAtScale_uniform_periodic`](Theorem11/lean/PeriodicEntranceFromController.lean#L157) | ✅ Proved |
| [(T2) Tangent ball](ORRW-Tra.tex#L1005-L1017) | Good steps inside the tangent ball | [`trace_ball_mass`](Theorem11/lean/TangentTraceBound.lean#L29) | ✅ Proved |
| [(T3) Escape](ORRW-Tra.tex#L1019-L1038) | Escape after an inner hit, at the coarse and fine scales | Coarse return: [`Family.coarse_in_selected_coordinates`](Theorem11/lean/CoarseFirstReturnReduction.lean#L16). Fine return: [`FirstReturnReduction.coarse_only`](Theorem11/fine77/FineCoarseOnlyReduction.lean#L39). Tube success: [`tube_success_first`](Theorem11/lean/ExcHoleFirst.lean#L77) | ✅ Proved |
| [Section 4.9](ORRW-Tra.tex#L1040-L1094), end of the induction | $\mathsf S(N)$, Lemma 3.2 and $\mathsf D(R)$ at every stage, with one threshold $a_G$ | [`normalized_splice_green_induction_from`](Theorem11/lean/SpliceGreenInduction.lean#L36), [`CoarseOnlyReduction.finish`](Theorem11/lean/ContinuationAssembly.lean#L17) | ✅ Proved |
| [Proof of a)](ORRW-Tra.tex#L1096) | Green bound for the jump chain, the factor $a^{-\lvert H\rvert}$, and transience | [`periodic_marked_green_transience_fclt`](Theorem11/lean/GenuineJumpConclusions.lean#L17), [`marked_jump_green_of_fresh_bounds`](Theorem11/lean/MarkedGenuineGreen.lean#L170) | ✅ Proved |

### Section 5. The invariance principle

| Manuscript | Content | Lean | Status |
| --- | --- | --- | --- |
| [Limit covariance](ORRW-Tra.tex#L1105-L1108) | $\lVert V_n-nQ_\infty\rVert\le Cn^{0.56}$ and $0.9\,\mathrm{Id}\le Q_\infty\le1.1\,\mathrm{Id}$ | [`dyadic_covariance_limit_explicit`](Theorem11/prerequisites/ProposalClockInvariance.lean#L128), [`tick_covariance_posdef`](Theorem11/prerequisites/ProposalClockInvariance.lean#L339) | ✅ Proved |
| [Lazy walk](ORRW-Tra.tex#L1109-L1113) | Convergence to Brownian motion with covariance $\Sigma^{\rm lazy}=\Gamma^{1/2}Q_\infty\Gamma^{1/2}$ | [`periodic_green_and_compact_limits_of_selected_child`](Theorem11/lean/SelectedPeriodicLimits.lean#L17), [`original_proposal_limit_of_coordinate_limit`](Theorem11/lean/OriginalProposalCoordinates.lean#L75) | ✅ Proved |
| [Clock splice](ORRW-Tra.tex#L1115-L1125) | $\lVert N_{i+j}^o-N_i^o-\widehat N_j^o\rVert_2\le C(i+j)^{0.06}$ | [`jumpCountSplice`](Theorem11/prerequisites/JumpCountSplice.lean#L384), [`proposalJumpCountSplice`](Theorem11/prerequisites/JumpCountSplice.lean#L479) | ✅ Proved |
| [Jump rate](ORRW-Tra.tex#L1126-L1132) | $\mathbb E N_n=n\theta+O(n^{0.06})$, $\mathrm{Var}\,N_n=O(n)$, $N_n/n\to\theta$ a.s., $\tau_{\lfloor nt\rfloor}/n\to t/\theta$ | [`mean_var_bounds`](Theorem11/prerequisites/JumpClockLimit.lean#L643), [`jump_clock_limit`](Theorem11/prerequisites/JumpClockLimit.lean#L1188), [`jump_clock_inverse_limit`](Theorem11/prerequisites/JumpClockLimit.lean#L1216) | ✅ Proved |
| [Time change](ORRW-Tra.tex#L1132-L1136), proof of b) | $\Sigma_{G,a}=\Sigma^{\rm lazy}/\theta$, positive definite | [`time_change_limit`](Theorem11/prerequisites/JumpClockTimeChange.lean#L402), [`jump_functional_limit`](Theorem11/prerequisites/JumpClockTimeChange.lean#L532), [`jump_covariance_posdef`](Theorem11/prerequisites/JumpClockTimeChange.lean#L575) | ✅ Proved |
| [Variance on $\mathbb Z^d$](ORRW-Tra.tex#L1138-L1139), proof of c) | Zero mean and scalar covariance from reflections and permutations, and $\sigma^2_{d,1}=1/d$ | [`mean_zero`](Theorem11/prerequisites/NearestNeighbourVariance.lean#L92), [`diag_eq`](Theorem11/prerequisites/NearestNeighbourVariance.lean#L110), [`srw_variance`](Theorem11/prerequisites/NearestNeighbourVariance.lean#L267), [`sigma_sq_of_exact`](Theorem11/prerequisites/NearestNeighbourVariance.lean#L287), [`nearest_variance_identifies_clock_covariance`](Theorem11/lean/NearestClockCovariance.lean#L55), [`nearest_marked_green_fclt_variance`](Theorem11/lean/GenuineJumpConclusions.lean#L47) | ✅ Proved |

The proof of `main` uses declarations from 539 of the 615 modules. The other 76 modules hold earlier or alternative routes. They are compiled and checked like the rest, but the final theorem does not depend on them.

## Verification

Theorem 1.1 was first verified in the original `ORRW` repository. That record links parts a)–c) of this paper to the checked Lean statement and distinguishes Lean's kernel checks from the AI-assisted mathematical review.

- [Verification record and reproduction instructions](verification/theorem-1.1/README.md)
- [Independent verification report (PDF)](verification/theorem-1.1/ORRW_Theorem11_Independent_Verification_79B.pdf)
- [Complete verification evidence (ZIP)](verification/theorem-1.1/ORRW_Theorem11_79B_Evidence.zip)

The sources in this repository are byte-for-byte the 615 modules of that verified build. Rebuilt with Lake, they reproduce the evidence in the ZIP exactly:
- the compiled objects;
- the printed statement of `ORRW.Theorem11.main`, including its fully elaborated form;
- the combined audit of 2,035 declarations;
- the project-wide axiom traversal;
- the kernel replay.

The [reproducibility notes](verification/theorem-1.1/README.md#reproducibility-notes) explain one difference in a compiled file's checksum in the original record.

## Building the Lean proof

The Lean sources are in [`Theorem11/`](Theorem11/README.md). With [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Theorem11/audit/theorem11_main.lean
lake env lean -DwarningAsError=true Theorem11/audit/axioms.lean
```

The first command downloads the prebuilt Mathlib. `lake build` compiles all 615 modules with warnings treated as errors; on a 2-core machine this takes about 50 minutes. The last two commands print the statement and axioms of `ORRW.Theorem11.main` and run the combined audit of 2,035 declarations. See [Theorem11/README.md](Theorem11/README.md) for the layout and the source check.
