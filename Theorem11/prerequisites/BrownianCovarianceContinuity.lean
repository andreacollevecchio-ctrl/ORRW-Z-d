import ProposalClockInvariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Continuity of the Brownian path law in its covariance

Consumers: `hcont` (continuity of `brownY` at `Q∞`) and `hA` (coordinate change `X = A Y`) of
`ProposalClockInvariance.proposal_path_limit` / `tick_functional_limit`; and `normalized_tendsto`.

## What is proved
* `rt_tendsto`: the positive semidefinite square root is continuous along sequences of bounded
  positive semidefinite matrices (`Q ≤ c I`; the spectrum `[0.9,1.1]` is the case `c = 1.1`).  The
  proof uses uniqueness of the positive square root (`eq_of_sq_eq_sq`). The entries of `Q^{1/2}` are bounded, a convergent subsequence of roots has a
  positive semidefinite limit with square `Q`, and uniqueness identifies it.
* `dist_pathMap_le`: `sup_t ‖(L - L')γ_t‖ ≤ ‖L - L'‖ · sup_t ‖γ_t‖`.
* `rootLaw_tendsto`: with `W` one fixed path process and `brownRoot Q` the law of `Q^{1/2} W`, weak
  convergence `brownRoot Q_n ⇒ brownRoot Q` on `C([0,T], E)` with the uniform norm, for `Q_n → Q`
  bounded positive semidefinite (dominated convergence from the pathwise estimate).
  `rootLaw_continuousWithinAt` upgrades this to `ContinuousWithinAt` on the bounded cone.
* `proposal_path_limit_on`: the application theorem for Task 38: continuity **within** a set `S`
  (e.g. the symmetric positive-definite cone) at `Q∞` plus `Q_n ∈ S` suffices (no ambient continuity).
* `horizon_tendsto`: `normalized_at_horizon`: `m_n⁻¹ • V_{m_n} → Q∞` for `m_n = ⌈nT⌉`, `T > 0`.
* `postcomp_pathMap`, `rootLaw_coordinate_change`: for a fixed linear map `A`, the pushforward of
  `brownRoot Q` under post-composition by `A` is the law of `(A Q^{1/2}) W`, and equals
  `brownRoot (A Q Aᵀ)` **given** `CovarianceDetermines` (below).  This is `hA` at `Q∞`.

## Inputs that remain hypotheses
* `CovarianceDetermines P W Lm`: if `R Rᵀ = R' R'ᵀ` then `R W` and `R' W` have the same law on path
  space. For Brownian motion this is the identification of the laws of two Gaussian path processes
  with equal covariance. It is an explicit input to the coordinate change; the continuity
  theorem itself holds for any fixed measurable random continuous path.
* `Lm`: the action of matrices on `E` (continuous, multiplicative, `Lm A = Acl`), e.g. `E = ℝ^d`.
* Borel structure on the path space; the quantitative coupling of the ORRW path stays a separate
  input of `proposal_path_limit`.
-/

open Filter Topology MeasureTheory Set Metric Matrix ORRW.JumpClockTimeChange

open scoped Classical

namespace ORRW.BrownianCovarianceContinuity

variable {d : ℕ}

local instance : FirstCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℝ))

/-! ## 1. The positive square root -/

/-- Positive semidefinite with `Q ≤ c I`. -/
def Bdd (c : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Q.PosSemidef ∧ ∀ v : Fin d → ℝ, dotProduct v (Q *ᵥ v) ≤ c * dotProduct v v

/-- The positive semidefinite square root (zero off the cone). -/
noncomputable def rt (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  if h : Q.PosSemidef then h.sqrt else 0

theorem rt_of_psd {Q : Matrix (Fin d) (Fin d) ℝ} (h : Q.PosSemidef) : rt Q = h.sqrt :=
  dif_pos h

theorem rt_entry_bound {c : ℝ} (hc : 0 ≤ c) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Bdd c Q)
    (i j : Fin d) : |rt Q i j| ≤ c + 1 := by
  have hP := hQ.1
  rw [rt_of_psd hP]
  have hS := hP.posSemidef_sqrt
  have hsym : ∀ a b, hP.sqrt a b = hP.sqrt b a := fun a b => by
    have h := hS.1.apply a b
    simpa using h.symm
  have hQii : Q i i ≤ c := by
    have h := hQ.2 (Pi.single i 1)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have hsum : Q i i = ∑ k, (hP.sqrt i k) ^ 2 := by
    have h := congrFun (congrFun hP.sqrt_mul_self i) i
    rw [Matrix.mul_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl (fun k _ => by rw [hsym k i]; ring)
  have h1 : (hP.sqrt i j) ^ 2 ≤ Q i i := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun k => (hP.sqrt i k) ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
  exact (Real.abs_le_sqrt (h1.trans hQii)).trans
    (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg c]⟩)

/-- **Continuity of the positive square root** along sequences of bounded positive semidefinite
matrices. -/
theorem rt_tendsto {c : ℝ} (hc : 0 ≤ c) {Qn : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hn : ∀ n, Bdd c (Qn n)) (hlim : Tendsto Qn atTop (𝓝 Q))
    (hQ : Q.PosSemidef) : Tendsto (fun n => rt (Qn n)) atTop (𝓝 (rt Q)) := by
  refine tendsto_of_subseq_tendsto (fun ns hns => ?_)
  let K : Set (Matrix (Fin d) (Fin d) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-(c + 1)) (c + 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ k, rt (Qn (ns k)) ∈ K := fun k i _ j _ => abs_le.1 (rt_entry_bound hc (hn _) i j)
  obtain ⟨S, -, φ, hφ, hS⟩ := hK.tendsto_subseq hmem
  refine ⟨φ, ?_⟩
  have hX : Tendsto (fun k => rt (Qn (ns (φ k)))) atTop (𝓝 S) := hS
  have hsq : S * S = Q := by
    have h1 : Tendsto (fun k => rt (Qn (ns (φ k))) * rt (Qn (ns (φ k)))) atTop (𝓝 (S * S)) :=
      hX.mul hX
    have h2 : Tendsto (fun k => Qn (ns (φ k))) atTop (𝓝 Q) :=
      hlim.comp (hns.comp hφ.tendsto_atTop)
    have h3 : (fun k => rt (Qn (ns (φ k))) * rt (Qn (ns (φ k)))) = fun k => Qn (ns (φ k)) := by
      funext k
      have hP := (hn (ns (φ k))).1
      rw [rt_of_psd hP]
      exact hP.sqrt_mul_self
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2
  have hH : S.IsHermitian := by
    have hcl : IsClosed {M : Matrix (Fin d) (Fin d) ℝ | Mᴴ = M} :=
      isClosed_eq continuous_id.matrix_conjTranspose continuous_id
    refine hcl.mem_of_tendsto hX (Eventually.of_forall fun k => ?_)
    have hP := (hn (ns (φ k))).1
    show (rt (Qn (ns (φ k))))ᴴ = rt (Qn (ns (φ k)))
    rw [rt_of_psd hP]
    exact hP.posSemidef_sqrt.1.eq
  have hSpsd : S.PosSemidef := by
    refine ⟨hH, fun x => ?_⟩
    have hf : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => dotProduct (star x) (M *ᵥ x) :=
      continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const)
    refine ge_of_tendsto (hf.continuousAt.tendsto.comp hX) (Eventually.of_forall fun k => ?_)
    have hP := (hn (ns (φ k))).1
    show 0 ≤ dotProduct (star x) (rt (Qn (ns (φ k))) *ᵥ x)
    rw [rt_of_psd hP]
    exact hP.posSemidef_sqrt.2 x
  have hSrt : S = rt Q := by
    rw [rt_of_psd hQ]
    exact hSpsd.eq_of_sq_eq_sq hQ.posSemidef_sqrt (by rw [pow_two, hsq, hQ.sq_sqrt])
  rw [← hSrt]
  exact hX

/-! ## 2. The pathwise estimate and weak convergence -/

section PathMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)

/-- Post-composition of a path with a continuous linear map. -/
def pathMap (L : E →L[ℝ] E) (γ : C(Icc (0 : ℝ) T, E)) : C(Icc (0 : ℝ) T, E) :=
  (⟨L, L.continuous⟩ : C(E, E)).comp γ

/-- `sup_t ‖(L - L') γ_t‖ ≤ ‖L - L'‖ · sup_t ‖γ_t‖`. -/
theorem dist_pathMap_le (L L' : E →L[ℝ] E) (γ : C(Icc (0 : ℝ) T, E)) :
    dist (pathMap T L γ) (pathMap T L' γ) ≤ ‖L - L'‖ * ‖γ‖ := by
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  simp only [pathMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [dist_eq_norm, ← ContinuousLinearMap.sub_apply]
  exact ((L - L').le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (γ.norm_coe_le_norm t) (norm_nonneg _))

/-- Post-composition by `Lm A` turns `Lm S` paths into `Lm (A S)` paths. -/
theorem postcomp_pathMap (Lm : Matrix (Fin d) (Fin d) ℝ → (E →L[ℝ] E))
    (hmul : ∀ S S', Lm (S * S') = (Lm S).comp (Lm S'))
    (A S : Matrix (Fin d) (Fin d) ℝ) (γ : C(Icc (0 : ℝ) T, E)) :
    pathMap T (Lm A) (pathMap T (Lm S) γ) = pathMap T (Lm (A * S)) γ := by
  ext t
  simp [pathMap, hmul]

end PathMap

section Laws

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
  [MeasurableSpace C(Icc (0 : ℝ) T, E)] [BorelSpace C(Icc (0 : ℝ) T, E)]

omit [MeasurableSpace Ω] in
theorem pathMap_measurable (L : E →L[ℝ] E) : Measurable (pathMap (E := E) T L) :=
  (ContinuousMap.continuous_postcomp (X := Icc (0 : ℝ) T) (⟨L, L.continuous⟩ : C(E, E))).measurable

variable (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → C(Icc (0 : ℝ) T, E))
  (Lm : Matrix (Fin d) (Fin d) ℝ → (E →L[ℝ] E))

/-- The path `Q^{1/2} W`. -/
noncomputable def rootPath (Q : Matrix (Fin d) (Fin d) ℝ) (ω : Ω) : C(Icc (0 : ℝ) T, E) :=
  pathMap T (Lm (rt Q)) (W ω)

theorem rootPath_measurable (hW : Measurable W) (Q : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (rootPath T W Lm Q) :=
  (pathMap_measurable T (Lm (rt Q))).comp hW

/-- The law of `Q^{1/2} W`. -/
noncomputable def brownRoot (hW : Measurable W) (Q : Matrix (Fin d) (Fin d) ℝ) :
    ProbabilityMeasure C(Icc (0 : ℝ) T, E) :=
  lawOf P (rootPath_measurable T W Lm hW Q)

/-- **Weak convergence of the root laws.**  `Q_n → Q`, all bounded positive semidefinite, `Lm`
continuous: `law (Q_n^{1/2} W) ⇒ law (Q^{1/2} W)` in the uniform norm. -/
theorem rootLaw_tendsto {c : ℝ} (hc : 0 ≤ c) (hLm : Continuous Lm) (hW : Measurable W)
    {Qn : ℕ → Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hn : ∀ n, Bdd c (Qn n)) (hlim : Tendsto Qn atTop (𝓝 Q)) (hQ : Q.PosSemidef) :
    Tendsto (fun n => brownRoot T P W Lm hW (Qn n)) atTop (𝓝 (brownRoot T P W Lm hW Q)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint : ∀ R : Matrix (Fin d) (Fin d) ℝ,
      ∫ γ, f γ ∂(brownRoot T P W Lm hW R : Measure C(Icc (0 : ℝ) T, E)) =
        ∫ ω, f (rootPath T W Lm R ω) ∂P := fun R => by
    show ∫ γ, f γ ∂(P.map (rootPath T W Lm R)) = _
    exact integral_map (rootPath_measurable T W Lm hW R).aemeasurable
      f.continuous.aestronglyMeasurable
  simp_rw [hint]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_) (integrable_const _)
    (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
  · exact (f.continuous.measurable.comp (rootPath_measurable T W Lm hW (Qn n))).aestronglyMeasurable
  · exact f.norm_coe_le_norm (rootPath T W Lm (Qn n) ω)
  · have hL : Tendsto (fun n => Lm (rt (Qn n))) atTop (𝓝 (Lm (rt Q))) :=
      (hLm.tendsto _).comp (rt_tendsto hc hn hlim hQ)
    have hd : Tendsto (fun n => dist (rootPath T W Lm (Qn n) ω) (rootPath T W Lm Q ω)) atTop
        (𝓝 0) := by
      refine squeeze_zero (fun n => dist_nonneg) (fun n => dist_pathMap_le T _ _ _) ?_
      have h0 : Tendsto (fun n => ‖Lm (rt (Qn n)) - Lm (rt Q)‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 hL
      simpa using h0.mul_const ‖W ω‖
    have hY : Tendsto (fun n => rootPath T W Lm (Qn n) ω) atTop (𝓝 (rootPath T W Lm Q ω)) :=
      tendsto_iff_dist_tendsto_zero.2 hd
    exact (f.continuous.tendsto _).comp hY

/-- `ContinuousWithinAt` of `Q ↦ law (Q^{1/2} W)` on the bounded positive semidefinite cone. -/
theorem rootLaw_continuousWithinAt {c : ℝ} (hc : 0 ≤ c) (hLm : Continuous Lm) (hW : Measurable W)
    {Q₀ : Matrix (Fin d) (Fin d) ℝ} (hQ₀ : Bdd c Q₀) :
    ContinuousWithinAt (brownRoot T P W Lm hW) {Q | Bdd c Q} Q₀ := by
  classical
  rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]
  intro x hx
  have hev : ∀ᶠ n in atTop, Bdd c (x n) := (tendsto_nhdsWithin_iff.1 hx).2
  have hxl : Tendsto x atTop (𝓝 Q₀) := (tendsto_nhdsWithin_iff.1 hx).1
  let x' : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n => if Bdd c (x n) then x n else Q₀
  have hx' : ∀ n, Bdd c (x' n) := fun n => by
    by_cases h : Bdd c (x n)
    · simp [x', h]
    · simp [x', h, hQ₀]
  have hee : x =ᶠ[atTop] x' := hev.mono fun n h => by simp [x', h]
  have hxl' : Tendsto x' atTop (𝓝 Q₀) := hxl.congr' hee
  have h := rootLaw_tendsto T P W Lm hc hLm hW hx' hxl' hQ₀.1
  exact h.congr' (hee.symm.fun_comp (brownRoot T P W Lm hW))

end Laws

/-! ## 3. Within-set continuity and the application theorem -/

section Application

variable {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] (T : ℝ)
  [MeasurableSpace C(Icc (0 : ℝ) T, E)] [BorelSpace C(Icc (0 : ℝ) T, E)]

/-- **Application theorem for `proposal_path_limit`.**  Continuity of `brownY` *within* a set `S`
(for instance the symmetric positive-definite cone) at `Q∞`, with `Q_n ∈ S`, replaces ambient
continuity `ContinuousAt brownY Qinf`. -/
theorem proposal_path_limit_on {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (brownY : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure C(Icc (0 : ℝ) T, E))
    (Qm : ℕ → Matrix (Fin d) (Fin d) ℝ) (Qinf : Matrix (Fin d) (Fin d) ℝ)
    (S : Set (Matrix (Fin d) (Fin d) ℝ)) (hmem : ∀ n, Qm n ∈ S)
    (hQ : Tendsto Qm atTop (𝓝 Qinf)) (hcont : ContinuousWithinAt brownY S Qinf)
    (Y Bm : ℕ → ι → Ω → C(Icc (0 : ℝ) T, E))
    (hY : ∀ n i, Measurable (Y n i)) (hB : ∀ n i, Measurable (Bm n i))
    (hlawB : ∀ n i, lawOf P (hB n i) = brownY (Qm n))
    (hcoup : ∀ i, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => P {ω | δ ≤ dist (Bm n i ω) (Y n i ω)}) atTop (𝓝 0)) (i : ι) :
    Tendsto (fun n => lawOf P (hY n i)) atTop (𝓝 (brownY Qinf)) := by
  have hQ' : Tendsto Qm atTop (𝓝[S] Qinf) :=
    tendsto_nhdsWithin_iff.2 ⟨hQ, Eventually.of_forall hmem⟩
  have hB' : Tendsto (fun n => lawOf P (hB n i)) atTop (𝓝 (brownY Qinf)) := by
    simp_rw [hlawB]
    exact hcont.tendsto.comp hQ'
  exact converging_together P (Bm · i) (Y · i) (hB · i) (hY · i) _ hB' (hcoup i)

end Application

/-- **`normalized_at_horizon`.**  With `m_n = ⌈nT⌉`, `T > 0`, `V_{m_n}/m_n → Q∞` as soon as
`V_m / m → Q∞` (`ProposalClockInvariance.normalized_tendsto`). -/
theorem ceil_tendsto {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => ⌈(n : ℝ) * T⌉₊) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop ⌈(b : ℝ) / T⌉₊] with n hn
  have h1 : (b : ℝ) / T ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : (b : ℝ) ≤ n * T := by rwa [div_le_iff₀ hT] at h1
  have h3 : (n : ℝ) * T ≤ ⌈(n : ℝ) * T⌉₊ := Nat.le_ceil _
  exact_mod_cast h2.trans h3

theorem horizon_tendsto {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] (V : ℕ → M) (Q : M)
    (C' : ℝ) (h : ∀ n : ℕ, 1 ≤ n → ‖V n - (n : ℝ) • Q‖ ≤ C' * (n : ℝ) ^ (0.56 : ℝ))
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => (((⌈(n : ℝ) * T⌉₊ : ℕ) : ℝ)⁻¹) • V ⌈(n : ℝ) * T⌉₊) atTop (𝓝 Q) :=
  (ORRW.ProposalClockInvariance.normalized_tendsto V Q C' h).comp (ceil_tendsto hT)

/-! ## 4. The coordinate change -/

section CoordinateChange

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
  [MeasurableSpace C(Icc (0 : ℝ) T, E)] [BorelSpace C(Icc (0 : ℝ) T, E)]
  (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → C(Icc (0 : ℝ) T, E))
  (Lm : Matrix (Fin d) (Fin d) ℝ → (E →L[ℝ] E))

/-- **The identification of laws.**  Two matrices with the same `R Rᵀ` give the same law of
`R W` (Gaussian processes with the same covariance; `A Q^{1/2}` need not be the positive root of
`A Q Aᵀ`).  This is the remaining probabilistic input of `hA`. -/
def CovarianceDetermines (hW : Measurable W) : Prop :=
  ∀ R R' : Matrix (Fin d) (Fin d) ℝ, R * Rᵀ = R' * R'ᵀ →
    lawOf P ((pathMap_measurable T (Lm R)).comp hW) =
      lawOf P ((pathMap_measurable T (Lm R')).comp hW)

/-- **`hA` at `Q`.**  For a positive semidefinite `Q` and a fixed matrix `A`, the pushforward of the
law of `Q^{1/2} W` by post-composition with `Lm A` is the law of `(A Q Aᵀ)^{1/2} W`, assuming
`CovarianceDetermines`. -/
theorem rootLaw_coordinate_change (hW : Measurable W)
    (hmul : ∀ S S', Lm (S * S') = (Lm S).comp (Lm S'))
    (hcov : CovarianceDetermines T P W Lm hW)
    (A Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef) :
    ProbabilityMeasure.map (brownRoot T P W Lm hW Q)
        (pathMap_measurable T (Lm A)).aemeasurable =
      brownRoot T P W Lm hW (A * Q * Aᵀ) := by
  have hPSD : (A * Q * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.mul_mul_conjTranspose_same A
  have hS := hQ.posSemidef_sqrt
  have hSt : (hQ.sqrt)ᵀ = hQ.sqrt := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1.eq
  have hRR : (A * hQ.sqrt) * (A * hQ.sqrt)ᵀ = rt (A * Q * Aᵀ) * (rt (A * Q * Aᵀ))ᵀ := by
    have h1 : (A * hQ.sqrt) * (A * hQ.sqrt)ᵀ = A * Q * Aᵀ := by
      rw [Matrix.transpose_mul, hSt, Matrix.mul_assoc A hQ.sqrt,
        ← Matrix.mul_assoc hQ.sqrt hQ.sqrt, hQ.sqrt_mul_self, ← Matrix.mul_assoc]
    have hS2 := hPSD.posSemidef_sqrt
    have hSt2 : (hPSD.sqrt)ᵀ = hPSD.sqrt := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS2.1.eq
    rw [rt_of_psd hPSD, hSt2, hPSD.sqrt_mul_self, h1]
  apply Subtype.ext
  have hc := pathMap_measurable T (Lm A)
  show (P.map (rootPath T W Lm Q)).map (pathMap T (Lm A)) = P.map (rootPath T W Lm (A * Q * Aᵀ))
  rw [Measure.map_map hc (rootPath_measurable T W Lm hW Q)]
  have e1 : (pathMap T (Lm A)) ∘ (rootPath T W Lm Q) = pathMap T (Lm (A * hQ.sqrt)) ∘ W := by
    funext ω
    simp only [Function.comp_apply, rootPath, rt_of_psd hQ]
    exact postcomp_pathMap T Lm hmul A hQ.sqrt (W ω)
  rw [e1]
  have h := congrArg (fun μ : ProbabilityMeasure C(Icc (0 : ℝ) T, E) => (μ : Measure C(Icc (0 : ℝ) T, E)))
    (hcov (A * hQ.sqrt) (rt (A * Q * Aᵀ)) hRR)
  exact h

end CoordinateChange

#print axioms ORRW.BrownianCovarianceContinuity.rt_tendsto
#print axioms ORRW.BrownianCovarianceContinuity.dist_pathMap_le
#print axioms ORRW.BrownianCovarianceContinuity.rootLaw_tendsto
#print axioms ORRW.BrownianCovarianceContinuity.proposal_path_limit_on
#print axioms ORRW.BrownianCovarianceContinuity.horizon_tendsto
#print axioms ORRW.BrownianCovarianceContinuity.rootLaw_coordinate_change

end ORRW.BrownianCovarianceContinuity
