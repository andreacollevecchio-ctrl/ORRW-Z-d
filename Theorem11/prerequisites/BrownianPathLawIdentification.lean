import BrownianCovarianceContinuity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-!
Task 55: a standard Brownian motion determines the path law from the covariance `R Rᵀ`.

## Forward direction (`covarianceDetermines_of_stdBM`)
`StdBM T hT P W`: `W` is a path process on `[0,T]` with `W 0 = 0`, independent increments over every
monotone partition, and centred Gaussian increments with variance `(t-s) ‖u‖²` in every direction `u`
(the convention of `OccupationBrownian`).  `MatAct Lm`: `Lm` is the action of matrices on `ℝ^d`
(multiplicative, adjoint = transpose, `⟪e_i, Lm A e_j⟫ = A i j`).

1. `incr_marginal`: `⟪Lm R Δ, u⟫ ~ N(0, (t-s) ⟪u, Lm (R Rᵀ) u⟫)`: the variance depends on `R Rᵀ` only.
2. `measure_ext_of_inner_marginals`: a finite measure on `ℝ^d` is determined by the laws of all its
   one-dimensional marginals (`Measure.ext_of_charFun`); so `Lm R Δ` and `Lm S Δ` have the same law.
3. `grid_law_eq`: independent increments (`iIndepFun_iff_map_fun_eq_pi_map`) give equal joint laws of the
   increments, and the values of `R W` on the uniform grid `kT/N` are the same measurable image
   (partial sums, `W 0 = 0`) of the increments: the finite-grid laws of `R W` and `S W` agree.
4. `ext_of_gridLaws`: laws on `C([0,T], ℝ^d)` with equal dyadic-grid laws are equal.  The dyadic
   cylinders form a π-system (`isPiSystem_Cyl`, grids are nested) generating the Borel σ-algebra
   (`borel_eq_Cyl`): closed balls are countable intersections of grid conditions (`dist_le_of_grid`,
   density of the dyadic points and continuity), open sets are countable unions of closed balls
   centred in a countable dense set (`C([0,T], ℝ^d)` is second countable).

## Converse (`covariance_of_law_eq`, `brownRoot_injOn`, `covariance_identification_psd`)
Equality of the laws of `Lm R ∘ W` and `Lm S ∘ W` forces `R Rᵀ = S Sᵀ`: evaluate at `t = T`, compare
the Gaussian marginals through `charFun` at `1` (variances agree), and polarize with `⟪e_i, Lm A e_j⟫ = A i j`.
`rt` is zero off the positive semidefinite cone, so injectivity of `Q ↦ brownRoot Q` holds on the cone only
(`brownRoot_injOn`); `covariance_identification_psd` is the version of `covariance_identification` for
admissible matrices.

## Remaining inputs
`StdBM` (the Brownian motion hypotheses) and `MatAct` (the matrix action on `ℝ^d`).  Nothing else.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology ORRW.JumpClockTimeChange
  ORRW.BrownianCovarianceContinuity
open scoped Matrix InnerProductSpace ENNReal NNReal

namespace ORRW.BrownianPathLaw

abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## 0. Evaluation, hypotheses -/

section Basic

variable {d : ℕ} {T : ℝ}

/-- Clamp a time into `[0,T]`. -/
def clampT (hT : 0 < T) (s : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min s T), le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

/-- Evaluation of a path at an arbitrary real time (clamped). -/
def evt (hT : 0 < T) (γ : C(Icc (0 : ℝ) T, Eu d)) (s : ℝ) : Eu d := γ (clampT hT s)

theorem coe_clampT (hT : 0 < T) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ T) :
    ((clampT hT s : Icc (0 : ℝ) T) : ℝ) = s := by
  simp only [clampT]
  rw [min_eq_left h1, max_eq_right h0]

theorem evt_pathMap (hT : 0 < T) (L : Eu d →L[ℝ] Eu d) (γ : C(Icc (0 : ℝ) T, Eu d)) (s : ℝ) :
    evt hT (pathMap T L γ) s = L (evt hT γ s) := rfl

variable [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] [BorelSpace C(Icc (0 : ℝ) T, Eu d)]

theorem measurable_evt (hT : 0 < T) (s : ℝ) :
    Measurable (fun γ : C(Icc (0 : ℝ) T, Eu d) => evt hT γ s) :=
  (continuous_eval_const (clampT hT s)).measurable

/-- The action of matrices on `ℝ^d`. -/
structure MatAct (Lm : Matrix (Fin d) (Fin d) ℝ → (Eu d →L[ℝ] Eu d)) : Prop where
  mul : ∀ S S', Lm (S * S') = (Lm S).comp (Lm S')
  adj : ∀ A (u v : Eu d), ⟪u, Lm A v⟫_ℝ = ⟪Lm (Aᵀ) u, v⟫_ℝ
  entry : ∀ A (i j : Fin d),
    ⟪EuclideanSpace.single i (1 : ℝ), Lm A (EuclideanSpace.single j (1 : ℝ))⟫_ℝ = A i j

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The increment of a path process. -/
noncomputable def incr (hT : 0 < T) (W : Ω → C(Icc (0 : ℝ) T, Eu d)) (s t : ℝ) (ω : Ω) : Eu d :=
  evt hT (W ω) t - evt hT (W ω) s

/-- A standard Brownian motion on `[0,T]`: `W 0 = 0`, independent increments over every monotone
partition, centred Gaussian increments with variance `(t-s) ‖u‖²` in each direction `u`. -/
structure StdBM (hT : 0 < T) (P : Measure Ω) (W : Ω → C(Icc (0 : ℝ) T, Eu d)) : Prop where
  meas : Measurable W
  zero : ∀ ω, evt hT (W ω) 0 = 0
  indep : ∀ (N : ℕ) (t : ℕ → ℝ), Monotone t → 0 ≤ t 0 → (∀ k, t k ≤ T) →
    iIndepFun (fun (j : Fin N) (ω : Ω) => incr hT W (t (j : ℕ)) (t ((j : ℕ) + 1)) ω) P
  gauss : ∀ (u : Eu d) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
    P.map (fun ω => ⟪u, incr hT W s t ω⟫_ℝ) = gaussianReal 0 (Real.toNNReal ((t - s) * ‖u‖ ^ 2))

end Basic

/-! ## 1. A measure on `ℝ^d` is determined by its one-dimensional marginals -/

section Marginals

variable {d : ℕ}

theorem measure_ext_of_inner_marginals {μ ν : Measure (Eu d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u : Eu d, μ.map (fun x => ⟪x, u⟫_ℝ) = ν.map (fun x => ⟪x, u⟫_ℝ)) : μ = ν := by
  refine Measure.ext_of_charFun (funext fun u => ?_)
  have hm : Measurable (fun x : Eu d => ⟪x, u⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  have hf : AEStronglyMeasurable (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I))
      (μ.map (fun x : Eu d => ⟪x, u⟫_ℝ)) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I))
      (ν.map (fun x : Eu d => ⟪x, u⟫_ℝ)) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
  have key1 : charFun μ u = ∫ r, Complex.exp ((r : ℂ) * Complex.I) ∂(μ.map (fun x : Eu d => ⟪x, u⟫_ℝ)) := by
    rw [charFun_apply, integral_map hm.aemeasurable hf]
  have key2 : charFun ν u = ∫ r, Complex.exp ((r : ℂ) * Complex.I) ∂(ν.map (fun x : Eu d => ⟪x, u⟫_ℝ)) := by
    rw [charFun_apply, integral_map hm.aemeasurable hg]
  rw [key1, key2, h u]

end Marginals

/-! ## 2. Gaussian increments of `R W` -/

section Increments

variable {d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type*} [MeasurableSpace Ω]
  [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] [BorelSpace C(Icc (0 : ℝ) T, Eu d)]
  {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → C(Icc (0 : ℝ) T, Eu d)}
  {Lm : Matrix (Fin d) (Fin d) ℝ → (Eu d →L[ℝ] Eu d)}

theorem norm_sq_adj (hL : MatAct Lm) (R : Matrix (Fin d) (Fin d) ℝ) (u : Eu d) :
    ‖Lm (Rᵀ) u‖ ^ 2 = ⟪u, Lm (R * Rᵀ) u⟫_ℝ := by
  have h1 : ⟪u, Lm R (Lm (Rᵀ) u)⟫_ℝ = ⟪Lm (Rᵀ) u, Lm (Rᵀ) u⟫_ℝ := hL.adj R u (Lm (Rᵀ) u)
  have h2 : Lm (R * Rᵀ) u = Lm R (Lm (Rᵀ) u) := by
    rw [hL.mul]
    rfl
  rw [h2, h1, real_inner_self_eq_norm_sq]

omit [IsProbabilityMeasure P] in
theorem measurable_incr (hB : StdBM hT P W) (s t : ℝ) : Measurable (incr hT W s t) :=
  ((measurable_evt hT t).comp hB.meas).sub ((measurable_evt hT s).comp hB.meas)

omit [BorelSpace C(Icc (0 : ℝ) T, Eu d)] [IsProbabilityMeasure P] in
theorem incr_marginal (hB : StdBM hT P W) (hL : MatAct Lm) (R : Matrix (Fin d) (Fin d) ℝ)
    (u : Eu d) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (hTt : t ≤ T) :
    P.map (fun ω => ⟪Lm R (incr hT W s t ω), u⟫_ℝ) =
      gaussianReal 0 (Real.toNNReal ((t - s) * ⟪u, Lm (R * Rᵀ) u⟫_ℝ)) := by
  have e : (fun ω => ⟪Lm R (incr hT W s t ω), u⟫_ℝ) = fun ω => ⟪Lm (Rᵀ) u, incr hT W s t ω⟫_ℝ := by
    funext ω
    rw [real_inner_comm u, hL.adj]
  rw [e, hB.gauss (Lm (Rᵀ) u) s t h0 hst hTt, norm_sq_adj hL]

theorem incr_law_eq (hB : StdBM hT P W) (hL : MatAct Lm) {R S : Matrix (Fin d) (Fin d) ℝ}
    (hRS : R * Rᵀ = S * Sᵀ) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (hTt : t ≤ T) :
    P.map (fun ω => Lm R (incr hT W s t ω)) = P.map (fun ω => Lm S (incr hT W s t ω)) := by
  have hmeas : ∀ A : Matrix (Fin d) (Fin d) ℝ, Measurable (fun ω => Lm A (incr hT W s t ω)) :=
    fun A => (Lm A).continuous.measurable.comp (measurable_incr hT hB s t)
  haveI : ∀ A : Matrix (Fin d) (Fin d) ℝ, IsProbabilityMeasure (P.map (fun ω => Lm A (incr hT W s t ω))) :=
    fun A => isProbabilityMeasure_map (hmeas A).aemeasurable
  refine measure_ext_of_inner_marginals (fun u => ?_)
  have hinner : Measurable (fun x : Eu d => ⟪x, u⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  have h1 : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      (P.map (fun ω => Lm A (incr hT W s t ω))).map (fun x => ⟪x, u⟫_ℝ) =
        P.map (fun ω => ⟪Lm A (incr hT W s t ω), u⟫_ℝ) :=
    fun A => Measure.map_map hinner (hmeas A)
  rw [h1 R, h1 S, incr_marginal hT hB hL R u h0 hst hTt, incr_marginal hT hB hL S u h0 hst hTt, hRS]

end Increments

/-! ## 3. Finite-grid laws -/

section Grid

variable {d : ℕ} {T : ℝ}

/-- The uniform partition `k ↦ min(k,N) T / N` (constant after `N`). -/
noncomputable def unifT (T : ℝ) (N : ℕ) (j : ℕ) : ℝ := ((min j N : ℕ) : ℝ) * T / N

theorem unifT_mono (hT : 0 < T) (N : ℕ) : Monotone (unifT T N) := by
  intro a b hab
  unfold unifT
  have h1 : ((min a N : ℕ) : ℝ) ≤ ((min b N : ℕ) : ℝ) := by
    exact_mod_cast min_le_min_right N hab
  have h2 : (0 : ℝ) ≤ T / N := div_nonneg hT.le (Nat.cast_nonneg N)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right h1 h2

theorem unifT_zero (N : ℕ) : unifT T N 0 = 0 := by
  simp [unifT]

theorem unifT_le (hT : 0 < T) (N : ℕ) (k : ℕ) : unifT T N k ≤ T := by
  by_cases hN : N = 0
  · subst hN
    simp [unifT, hT.le]
  · have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    unfold unifT
    rw [div_le_iff₀ hN']
    have : ((min k N : ℕ) : ℝ) ≤ N := by exact_mod_cast min_le_right k N
    nlinarith [mul_le_mul_of_nonneg_right this hT.le]

/-- The values of a path on the uniform grid `kT/N`, `0 ≤ k ≤ N`. -/
noncomputable def gridVec (hT : 0 < T) (N : ℕ) (γ : C(Icc (0 : ℝ) T, Eu d)) : Fin (N + 1) → Eu d :=
  fun k => evt hT γ (((k : ℕ) : ℝ) * T / N)

/-- Partial sums of increments. -/
noncomputable def partialSums (N : ℕ) (z : Fin N → Eu d) : Fin (N + 1) → Eu d :=
  fun k => ∑ j ∈ Finset.range k, if h : j < N then z ⟨j, h⟩ else 0

theorem measurable_partialSums (N : ℕ) : Measurable (partialSums (d := d) N) := by
  refine measurable_pi_iff.2 fun k => ?_
  refine Finset.measurable_sum _ (fun j _ => ?_)
  by_cases h : j < N
  · simp only [dif_pos h]
    exact measurable_pi_apply _
  · simp only [dif_neg h]
    exact measurable_const

variable (hT : 0 < T) {Ω : Type*} [MeasurableSpace Ω]
  [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] [BorelSpace C(Icc (0 : ℝ) T, Eu d)]
  {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → C(Icc (0 : ℝ) T, Eu d)}
  {Lm : Matrix (Fin d) (Fin d) ℝ → (Eu d →L[ℝ] Eu d)}

theorem measurable_gridVec (N : ℕ) :
    Measurable (gridVec hT N : C(Icc (0 : ℝ) T, Eu d) → (Fin (N + 1) → Eu d)) :=
  measurable_pi_iff.2 fun _ => measurable_evt hT _

omit [BorelSpace C(Icc (0 : ℝ) T, Eu d)] [IsProbabilityMeasure P] in
/-- The grid values of `A W` are the partial sums of the increments of `A W`. -/
theorem grid_eq_partialSums (hB : StdBM hT P W) (N : ℕ) (A : Matrix (Fin d) (Fin d) ℝ)
    (ω : Ω) :
    gridVec hT N (pathMap T (Lm A) (W ω)) =
      partialSums N (fun j : Fin N => Lm A (incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω)) := by
  funext k
  have hk : (k : ℕ) ≤ N := Nat.lt_succ_iff.1 k.2
  have hsum : partialSums N
      (fun j : Fin N => Lm A (incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω)) k =
      ∑ j ∈ Finset.range k, Lm A (incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω) := by
    unfold partialSums
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.1 hj) hk
    simp only [dif_pos hjN]
  rw [hsum, ← map_sum (Lm A)]
  have htele : ∑ j ∈ Finset.range k, incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω =
      evt hT (W ω) (unifT T N k) - evt hT (W ω) (unifT T N 0) := by
    unfold incr
    exact Finset.sum_range_sub (fun i => evt hT (W ω) (unifT T N i)) k
  rw [htele, unifT_zero, hB.zero ω, sub_zero]
  have hu : unifT T N k = ((k : ℕ) : ℝ) * T / N := by
    unfold unifT
    rw [Nat.min_eq_left hk]
  rw [hu]
  rfl

end Grid

section GridLaw

variable {d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type*} [MeasurableSpace Ω]
  [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] [BorelSpace C(Icc (0 : ℝ) T, Eu d)]
  {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → C(Icc (0 : ℝ) T, Eu d)}
  {Lm : Matrix (Fin d) (Fin d) ℝ → (Eu d →L[ℝ] Eu d)}

/-- **Equal finite-grid laws** for `R W` and `S W` when `R Rᵀ = S Sᵀ`. -/
theorem grid_law_eq (hB : StdBM hT P W) (hL : MatAct Lm) {R S : Matrix (Fin d) (Fin d) ℝ}
    (hRS : R * Rᵀ = S * Sᵀ) (N : ℕ) :
    P.map (fun ω => gridVec hT N (pathMap T (Lm R) (W ω))) =
      P.map (fun ω => gridVec hT N (pathMap T (Lm S) (W ω))) := by
  have hmono := unifT_mono hT N
  have h0 : 0 ≤ unifT T N 0 := by simp [unifT_zero]
  have hle := unifT_le hT N
  have hind : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      iIndepFun (fun (j : Fin N) (ω : Ω) =>
        Lm A (incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω)) P := fun A =>
    (hB.indep N (unifT T N) hmono h0 hle).comp (fun _ x => Lm A x)
      (fun _ => (Lm A).continuous.measurable)
  have hmeasI : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin N),
      Measurable (fun ω => Lm A (incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω)) :=
    fun A j => (Lm A).continuous.measurable.comp (measurable_incr hT hB _ _)
  have hpi : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      P.map (fun ω (j : Fin N) => Lm A (incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω)) =
        Measure.pi (fun j : Fin N =>
          P.map (fun ω => Lm A (incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω))) :=
    fun A => (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hmeasI A j).aemeasurable)).1 (hind A)
  have hz : P.map (fun ω (j : Fin N) => Lm R (incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω)) =
      P.map (fun ω (j : Fin N) => Lm S (incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω)) := by
    rw [hpi R, hpi S]
    congr 1
    funext j
    exact incr_law_eq hT hB hL hRS (h0.trans (hmono (Nat.zero_le _))) (hmono (Nat.le_succ _))
      (hle _)
  have hmz : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      Measurable (fun ω (j : Fin N) => Lm A (incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω)) :=
    fun A => measurable_pi_iff.2 fun j => hmeasI A j
  have hg : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      P.map (fun ω => gridVec hT N (pathMap T (Lm A) (W ω))) =
        (P.map (fun ω (j : Fin N) =>
          Lm A (incr hT W (unifT T N (j : ℕ)) (unifT T N ((j : ℕ) + 1)) ω))).map (partialSums N) := by
    intro A
    rw [Measure.map_map (measurable_partialSums N) (hmz A)]
    congr 1
    funext ω
    exact grid_eq_partialSums hT hB N A ω
  rw [hg R, hg S, hz]

end GridLaw

/-! ## 4. From dyadic grids to path laws -/

section Dyadic

variable {d : ℕ} {T : ℝ} (hT : 0 < T)
  [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] [BorelSpace C(Icc (0 : ℝ) T, Eu d)]

/-- Dyadic cylinders. -/
def Cyl : Set (Set C(Icc (0 : ℝ) T, Eu d)) :=
  {s | ∃ (n : ℕ) (B : Set (Fin (2 ^ n + 1) → Eu d)), MeasurableSet B ∧
    s = gridVec hT (2 ^ n) ⁻¹' B}

/-- The index of the grid `2^n` inside the grid `2^m`. -/
def liftIdx {n m : ℕ} (hnm : n ≤ m) (k : Fin (2 ^ n + 1)) : Fin (2 ^ m + 1) :=
  ⟨(k : ℕ) * 2 ^ (m - n), Nat.lt_succ_of_le (by
    calc (k : ℕ) * 2 ^ (m - n) ≤ 2 ^ n * 2 ^ (m - n) :=
          Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 k.2)
      _ = 2 ^ m := by
          rw [← pow_add]
          congr 1
          omega)⟩

omit [BorelSpace C(Icc (0 : ℝ) T, Eu d)] [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] in
theorem gridVec_lift {n m : ℕ} (hnm : n ≤ m) (γ : C(Icc (0 : ℝ) T, Eu d)) (k : Fin (2 ^ n + 1)) :
    gridVec hT (2 ^ n) γ k = gridVec hT (2 ^ m) γ (liftIdx hnm k) := by
  unfold gridVec
  have hpow : (2 : ℝ) ^ m = 2 ^ n * 2 ^ (m - n) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [liftIdx, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow]
  apply congrArg (evt hT γ)
  field_simp
  ring

theorem measurable_red {n m : ℕ} (hnm : n ≤ m) :
    Measurable (fun (v : Fin (2 ^ m + 1) → Eu d) (k : Fin (2 ^ n + 1)) => v (liftIdx hnm k)) :=
  measurable_pi_iff.2 fun k => measurable_pi_apply (liftIdx hnm k)

omit [BorelSpace C(Icc (0 : ℝ) T, Eu d)] [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] in
theorem isPiSystem_Cyl : IsPiSystem (Cyl hT : Set (Set C(Icc (0 : ℝ) T, Eu d))) := by
  rintro _ ⟨n, B, hB, rfl⟩ _ ⟨m, B', hB', rfl⟩ _
  rcases le_total n m with h | h
  · refine ⟨m, ((fun (v : Fin (2 ^ m + 1) → Eu d) (k : Fin (2 ^ n + 1)) => v (liftIdx h k)) ⁻¹' B) ∩ B',
      (measurable_red h hB).inter hB', ?_⟩
    ext γ
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    have hred : gridVec hT (2 ^ n) γ = fun k => gridVec hT (2 ^ m) γ (liftIdx h k) :=
      funext fun k => gridVec_lift hT h γ k
    rw [hred]
  · refine ⟨n, B ∩ ((fun (v : Fin (2 ^ n + 1) → Eu d) (k : Fin (2 ^ m + 1)) => v (liftIdx h k)) ⁻¹' B'),
      hB.inter (measurable_red h hB'), ?_⟩
    ext γ
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    have hred : gridVec hT (2 ^ m) γ = fun k => gridVec hT (2 ^ n) γ (liftIdx h k) :=
      funext fun k => gridVec_lift hT h γ k
    rw [hred]

omit [BorelSpace C(Icc (0 : ℝ) T, Eu d)] [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] in
/-- A path is within `r` of `γ0` if it is on every dyadic grid point. -/
theorem dist_le_of_grid {γ γ0 : C(Icc (0 : ℝ) T, Eu d)} {r : ℝ}
    (h : ∀ n (k : Fin (2 ^ n + 1)),
      dist (gridVec hT (2 ^ n) γ k) (gridVec hT (2 ^ n) γ0 k) ≤ r) (x : Icc (0 : ℝ) T) :
    dist (γ x) (γ0 x) ≤ r := by
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hxT : (x : ℝ) ≤ T := x.2.2
  have hpow : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  let kk : ℕ → ℕ := fun n => ⌊(x : ℝ) * 2 ^ n / T⌋₊
  have hkk1 : ∀ n, (kk n : ℝ) * T ≤ (x : ℝ) * 2 ^ n := by
    intro n
    have h1 : (kk n : ℝ) ≤ (x : ℝ) * 2 ^ n / T := Nat.floor_le (by positivity)
    rwa [le_div_iff₀ hT] at h1
  have hkk2 : ∀ n, (x : ℝ) * 2 ^ n < ((kk n : ℝ) + 1) * T := by
    intro n
    have h1 : (x : ℝ) * 2 ^ n / T < (kk n : ℝ) + 1 := Nat.lt_floor_add_one _
    rwa [div_lt_iff₀ hT] at h1
  have hkk : ∀ n, kk n ≤ 2 ^ n := by
    intro n
    have : (kk n : ℝ) ≤ 2 ^ n := by
      nlinarith [hkk1 n, mul_le_mul_of_nonneg_right hxT (hpow n).le, hT]
    exact_mod_cast this
  have hcast : ∀ n : ℕ, ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := fun n => by push_cast; ring
  have hlt : ∀ n, (kk n : ℝ) * T / ((2 ^ n : ℕ) : ℝ) ≤ x := by
    intro n
    rw [hcast, div_le_iff₀ (hpow n)]
    linarith [hkk1 n]
  have hle : ∀ n, (kk n : ℝ) * T / ((2 ^ n : ℕ) : ℝ) ≤ T := fun n => (hlt n).trans hxT
  have hnn : ∀ n, 0 ≤ (kk n : ℝ) * T / ((2 ^ n : ℕ) : ℝ) := fun n => by positivity
  let a : ℕ → Icc (0 : ℝ) T := fun n => clampT hT ((kk n : ℝ) * T / ((2 ^ n : ℕ) : ℝ))
  have hdist : ∀ n, dist (γ (a n)) (γ0 (a n)) ≤ r :=
    fun n => h n ⟨kk n, Nat.lt_succ_of_le (hkk n)⟩
  have hacoe : ∀ n, ((a n : Icc (0 : ℝ) T) : ℝ) = (kk n : ℝ) * T / ((2 ^ n : ℕ) : ℝ) :=
    fun n => coe_clampT hT (hnn n) (hle n)
  have hg : Tendsto (fun n : ℕ => T / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hlower : ∀ n, (x : ℝ) - T / 2 ^ n ≤ ((a n : Icc (0 : ℝ) T) : ℝ) := by
    intro n
    rw [hacoe, hcast]
    have h2 : (x : ℝ) * 2 ^ n - T ≤ (kk n : ℝ) * T := by linarith [hkk2 n]
    rw [le_div_iff₀ (hpow n), sub_mul, div_mul_cancel₀ _ (hpow n).ne']
    exact h2
  have hupper : ∀ n, ((a n : Icc (0 : ℝ) T) : ℝ) ≤ x := fun n => by rw [hacoe]; exact hlt n
  have hreal : Tendsto (fun n => ((a n : Icc (0 : ℝ) T) : ℝ)) atTop (𝓝 (x : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlower hupper
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (x : ℝ)) atTop (𝓝 (x : ℝ))).sub hg
  have ha : Tendsto a atTop (𝓝 x) := tendsto_subtype_rng.2 hreal
  have hlim : Tendsto (fun n => dist (γ (a n)) (γ0 (a n))) atTop (𝓝 (dist (γ x) (γ0 x))) :=
    ((γ.continuous.tendsto x).comp ha).dist ((γ0.continuous.tendsto x).comp ha)
  exact le_of_tendsto' hlim hdist

omit [BorelSpace C(Icc (0 : ℝ) T, Eu d)] [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] in
theorem closedBall_meas (γ0 : C(Icc (0 : ℝ) T, Eu d)) (r : ℝ) :
    MeasurableSet[MeasurableSpace.generateFrom (Cyl hT)] {γ : C(Icc (0 : ℝ) T, Eu d) | dist γ γ0 ≤ r} := by
  by_cases hr : 0 ≤ r
  · have e : {γ : C(Icc (0 : ℝ) T, Eu d) | dist γ γ0 ≤ r} =
        ⋂ n : ℕ, ⋂ k : Fin (2 ^ n + 1), gridVec hT (2 ^ n) ⁻¹'
          {v : Fin (2 ^ n + 1) → Eu d | dist (v k) (gridVec hT (2 ^ n) γ0 k) ≤ r} := by
      ext γ
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h n k
        exact (ContinuousMap.dist_apply_le_dist (clampT hT _)).trans h
      · intro h
        exact (ContinuousMap.dist_le hr).2 (dist_le_of_grid hT h)
    rw [e]
    refine MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun k => ?_))
    refine MeasurableSpace.measurableSet_generateFrom ⟨n, _, ?_, rfl⟩
    exact measurableSet_le ((measurable_pi_apply k).dist measurable_const) measurable_const
  · have e : {γ : C(Icc (0 : ℝ) T, Eu d) | dist γ γ0 ≤ r} = ∅ := by
      ext γ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.1 hr) dist_nonneg
    rw [e]
    exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom (Cyl hT))

omit [BorelSpace C(Icc (0 : ℝ) T, Eu d)] [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] in
theorem open_meas {U : Set C(Icc (0 : ℝ) T, Eu d)} (hU : IsOpen U) :
    MeasurableSet[MeasurableSpace.generateFrom (Cyl hT)] U := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense C(Icc (0 : ℝ) T, Eu d)
  haveI : Countable S := hSc.to_subtype
  have e : U = ⋃ p : S × ℕ, ⋃ (_ : Metric.closedBall (p.1 : C(Icc (0 : ℝ) T, Eu d)) (1 / ((p.2 : ℝ) + 1)) ⊆ U),
      Metric.closedBall (p.1 : C(Icc (0 : ℝ) T, Eu d)) (1 / ((p.2 : ℝ) + 1)) := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y hy
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨x, hxS, hxd⟩ := hSd.exists_dist_lt y (Nat.one_div_pos_of_nat (α := ℝ) (n := m))
      refine ⟨⟨⟨x, hxS⟩, m⟩, ?_, ?_⟩
      · intro z hz
        apply hball
        rw [Metric.mem_ball]
        have h1 : dist z x ≤ 1 / ((m : ℝ) + 1) := hz
        have h2 : dist x y < 1 / ((m : ℝ) + 1) := by rwa [dist_comm]
        calc dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
          _ < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_lt_add_of_le_of_lt h1 h2
          _ < ε := by linarith
      · rw [Metric.mem_closedBall]
        exact hxd.le
    · rintro ⟨p, hp, hyp⟩
      exact hp hyp
  rw [e]
  refine MeasurableSet.iUnion (fun p => MeasurableSet.iUnion (fun _ => ?_))
  exact closedBall_meas hT _ _

theorem borel_eq_Cyl :
    (inferInstance : MeasurableSpace C(Icc (0 : ℝ) T, Eu d)) = MeasurableSpace.generateFrom (Cyl hT) := by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α := C(Icc (0 : ℝ) T, Eu d))]
    unfold borel
    exact MeasurableSpace.generateFrom_le (fun U hU => open_meas hT hU)
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, B, hB, rfl⟩
    exact measurable_gridVec hT _ hB

/-- **Path laws are determined by the dyadic-grid laws.** -/
theorem ext_of_gridLaws {μ ν : Measure C(Icc (0 : ℝ) T, Eu d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ n : ℕ, μ.map (gridVec hT (2 ^ n)) = ν.map (gridVec hT (2 ^ n))) : μ = ν := by
  refine ext_of_generate_finite (Cyl hT) (borel_eq_Cyl hT) (isPiSystem_Cyl hT) ?_ (by simp)
  rintro _ ⟨n, B, hB, rfl⟩
  have h1 := congrArg (fun κ => κ B) (h n)
  simpa [Measure.map_apply (measurable_gridVec hT _) hB] using h1

end Dyadic

/-! ## 5. The forward export -/

section Forward

variable {d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type*} [MeasurableSpace Ω]
  [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] [BorelSpace C(Icc (0 : ℝ) T, Eu d)]
  {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → C(Icc (0 : ℝ) T, Eu d)}
  {Lm : Matrix (Fin d) (Fin d) ℝ → (Eu d →L[ℝ] Eu d)}

/-- **`RW` and `SW` have the same law when `R Rᵀ = S Sᵀ`**, in the exact form `CovarianceDetermines`. -/
theorem covarianceDetermines_of_stdBM (hB : StdBM hT P W) (hL : MatAct Lm) :
    CovarianceDetermines T P W Lm hB.meas := by
  intro R R' hRR
  apply Subtype.ext
  show P.map (pathMap T (Lm R) ∘ W) = P.map (pathMap T (Lm R') ∘ W)
  haveI : ∀ A : Matrix (Fin d) (Fin d) ℝ, IsProbabilityMeasure (P.map (pathMap T (Lm A) ∘ W)) :=
    fun A => isProbabilityMeasure_map ((pathMap_measurable T (Lm A)).comp hB.meas).aemeasurable
  refine ext_of_gridLaws hT (fun n => ?_)
  have e : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      (P.map (pathMap T (Lm A) ∘ W)).map (gridVec hT (2 ^ n)) =
        P.map (fun ω => gridVec hT (2 ^ n) (pathMap T (Lm A) (W ω))) :=
    fun A => Measure.map_map (measurable_gridVec hT _) ((pathMap_measurable T (Lm A)).comp hB.meas)
  rw [e R, e R']
  exact grid_law_eq hT hB hL hRR (2 ^ n)

/-- **The law with covariance `A Q Aᵀ`** (`hA`): `rootLaw_coordinate_change` with
`CovarianceDetermines` discharged. -/
theorem rootLaw_coordinate_change_of_stdBM (hB : StdBM hT P W) (hL : MatAct Lm)
    (A Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef) :
    ProbabilityMeasure.map (brownRoot T P W Lm hB.meas Q)
        (pathMap_measurable T (Lm A)).aemeasurable =
      brownRoot T P W Lm hB.meas (A * Q * Aᵀ) :=
  rootLaw_coordinate_change T P W Lm hB.meas (fun S S' => hL.mul S S')
    (covarianceDetermines_of_stdBM hT hB hL) A Q hQ

end Forward

/-! ## 6. The converse: the law determines the covariance -/

section Converse

variable {d : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Type*} [MeasurableSpace Ω]
  [MeasurableSpace C(Icc (0 : ℝ) T, Eu d)] [BorelSpace C(Icc (0 : ℝ) T, Eu d)]
  {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → C(Icc (0 : ℝ) T, Eu d)}
  {Lm : Matrix (Fin d) (Fin d) ℝ → (Eu d →L[ℝ] Eu d)}

theorem charFun_gaussian_one (x : ℝ≥0) :
    charFun (gaussianReal 0 x) 1 = ((Real.exp (-(x : ℝ) / 2) : ℝ) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem gaussian_var_eq {v w : ℝ≥0} (h : gaussianReal 0 v = gaussianReal 0 w) : v = w := by
  have h1 := congrArg (fun μ => charFun μ 1) h
  simp only [charFun_gaussian_one] at h1
  have h2 := Complex.ofReal_injective h1
  have h3 := Real.exp_injective h2
  have h4 : (v : ℝ) = w := by linarith
  exact NNReal.coe_injective h4

theorem inner_nonneg_RRt (hL : MatAct Lm) (R : Matrix (Fin d) (Fin d) ℝ) (u : Eu d) :
    0 ≤ ⟪u, Lm (R * Rᵀ) u⟫_ℝ := by
  rw [← norm_sq_adj hL]
  positivity

theorem qf_add (hL : MatAct Lm) (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ⟪EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ),
        Lm A (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      A i i + A i j + A j i + A j j := by
  simp only [map_add, inner_add_left, inner_add_right, hL.entry]
  ring

/-- Equality of the laws of `R W` and `S W` forces `R Rᵀ = S Sᵀ`. -/
theorem covariance_of_law_eq (hB : StdBM hT P W) (hL : MatAct Lm)
    {R S : Matrix (Fin d) (Fin d) ℝ}
    (h : lawOf P ((pathMap_measurable T (Lm R)).comp hB.meas) =
      lawOf P ((pathMap_measurable T (Lm S)).comp hB.meas)) :
    R * Rᵀ = S * Sᵀ := by
  have h' : P.map (pathMap T (Lm R) ∘ W) = P.map (pathMap T (Lm S) ∘ W) :=
    Subtype.ext_iff.mp h
  have hq : ∀ u : Eu d, ⟪u, Lm (R * Rᵀ) u⟫_ℝ = ⟪u, Lm (S * Sᵀ) u⟫_ℝ := by
    intro u
    have hmeas : Measurable (fun γ : C(Icc (0 : ℝ) T, Eu d) => ⟪evt hT γ T, u⟫_ℝ) :=
      ((continuous_id.inner continuous_const).measurable).comp (measurable_evt hT T)
    have h1 := congrArg (Measure.map (fun γ : C(Icc (0 : ℝ) T, Eu d) => ⟪evt hT γ T, u⟫_ℝ)) h'
    have hmm : ∀ A : Matrix (Fin d) (Fin d) ℝ,
        (P.map (pathMap T (Lm A) ∘ W)).map (fun γ : C(Icc (0 : ℝ) T, Eu d) => ⟪evt hT γ T, u⟫_ℝ) =
          P.map (fun ω => ⟪Lm A (incr hT W 0 T ω), u⟫_ℝ) := by
      intro A
      rw [Measure.map_map hmeas ((pathMap_measurable T (Lm A)).comp hB.meas)]
      congr 1
      funext ω
      simp only [Function.comp_apply, evt_pathMap, incr, hB.zero ω, sub_zero]
    rw [hmm R, hmm S, incr_marginal hT hB hL R u le_rfl hT.le le_rfl,
      incr_marginal hT hB hL S u le_rfl hT.le le_rfl] at h1
    have h2 := gaussian_var_eq h1
    rw [Real.toNNReal_eq_toNNReal_iff (mul_nonneg (by linarith) (inner_nonneg_RRt hL R u))
      (mul_nonneg (by linarith) (inner_nonneg_RRt hL S u))] at h2
    have h3 : T * ⟪u, Lm (R * Rᵀ) u⟫_ℝ = T * ⟪u, Lm (S * Sᵀ) u⟫_ℝ := by
      simpa only [sub_zero] using h2
    exact mul_left_cancel₀ hT.ne' h3
  have hsymm : ∀ A : Matrix (Fin d) (Fin d) ℝ, (A * Aᵀ)ᵀ = A * Aᵀ := fun A => by
    simp [Matrix.transpose_mul]
  ext i j
  have hA := qf_add hL (R * Rᵀ) i j
  have hB' := qf_add hL (S * Sᵀ) i j
  rw [hq] at hA
  have hi : ⟪EuclideanSpace.single i (1 : ℝ), Lm (R * Rᵀ) (EuclideanSpace.single i (1 : ℝ))⟫_ℝ =
      ⟪EuclideanSpace.single i (1 : ℝ), Lm (S * Sᵀ) (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := hq _
  have hj : ⟪EuclideanSpace.single j (1 : ℝ), Lm (R * Rᵀ) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      ⟪EuclideanSpace.single j (1 : ℝ), Lm (S * Sᵀ) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := hq _
  rw [hL.entry, hL.entry] at hi hj
  have hRs : (R * Rᵀ) j i = (R * Rᵀ) i j := by
    have h5 := congrFun (congrFun (hsymm R) i) j
    rwa [Matrix.transpose_apply] at h5
  have hSs : (S * Sᵀ) j i = (S * Sᵀ) i j := by
    have h5 := congrFun (congrFun (hsymm S) i) j
    rwa [Matrix.transpose_apply] at h5
  rw [hRs] at hA
  rw [hSs] at hB'
  linarith

/-- **Injectivity on the positive semidefinite cone**: `Q ↦ brownRoot Q` is injective on
`{Q | Q.PosSemidef}` (`rt` vanishes off the cone, so no injectivity holds on all matrices). -/
theorem brownRoot_injOn (hB : StdBM hT P W) (hL : MatAct Lm) :
    Set.InjOn (fun Q : Matrix (Fin d) (Fin d) ℝ => brownRoot T P W Lm hB.meas Q)
      {Q | Q.PosSemidef} := by
  intro Q hQ Q' hQ' h
  have hrr := covariance_of_law_eq hT hB hL (R := rt Q) (S := rt Q') h
  have key : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosSemidef → rt Q * (rt Q)ᵀ = Q := by
    intro Q hQ
    have hSt : (hQ.sqrt)ᵀ = hQ.sqrt := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.posSemidef_sqrt.1.eq
    rw [rt_of_psd hQ, hSt]
    exact hQ.sqrt_mul_self
  rw [key Q hQ, key Q' hQ'] at hrr
  exact hrr

/-- **`covariance_identification` for admissible matrices.** If a sequence of laws converges to the
Brownian laws with two positive semidefinite covariances, the covariances coincide. -/
theorem covariance_identification_psd (hB : StdBM hT P W) (hL : MatAct Lm)
    (ν : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, Eu d)) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hBm : B.PosSemidef)
    (hνA : Tendsto ν atTop (𝓝 (brownRoot T P W Lm hB.meas A)))
    (hνB : Tendsto ν atTop (𝓝 (brownRoot T P W Lm hB.meas B))) : A = B :=
  brownRoot_injOn hT hB hL hA hBm (tendsto_nhds_unique hνA hνB)

end Converse

#print axioms measure_ext_of_inner_marginals
#print axioms incr_law_eq
#print axioms grid_law_eq
#print axioms isPiSystem_Cyl
#print axioms borel_eq_Cyl
#print axioms ext_of_gridLaws
#print axioms covarianceDetermines_of_stdBM
#print axioms rootLaw_coordinate_change_of_stdBM
#print axioms covariance_of_law_eq
#print axioms brownRoot_injOn
#print axioms covariance_identification_psd

end ORRW.BrownianPathLaw
