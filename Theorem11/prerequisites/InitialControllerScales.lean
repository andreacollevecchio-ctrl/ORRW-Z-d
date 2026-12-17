import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Initial scales of the controller induction

Manuscript: `ORRW.tex`, paragraph "Initial controller scales" (lines 791-793 on
`lean/theorem-1-1-dependencies`, commit 9c8fefb) and the remark at line 625
("At finitely many initial scales one can instead bound mismatches by `m_j j²(1-a)` by
considering the first differing step").

## Part A. Coupling on the same proposal rows
* `row_bound`: the row of the type occupied at tick `t`, at tick `t+1`, exceeds `a` with
  probability at most `1-a`, because it is independent of the position at tick `t`.
* `first_disagreement`: if the reinforced walk (from any initial marks) and the ordinary walk
  (`a = 1`) use the same rows, then a step with row-uniform `≤ a` cannot create a disagreement
  (`hdyn`), so `P(disagreement by tick m) ≤ m (1-a)`, uniformly over the initial marks.
* `mismatch_budget`: for `1-a ≤ c R^{-16}`, `c ≤ 2^{-15}`, `1 ≤ m ≤ 4R²`: `m(1-a) ≤ m^{-6}/2`.
* `comparison_near_one`: the ordinary-walk comparison (`m^{-15}`, error
  `m^{.49}`) plus the mismatch gives the comparison with failure `≤ m^{-6}` and error `m^{.492}`
  required by Lemma `log`.

## Part B. The initial-scale `D(R)` from the no-hole logarithmic estimate
`relaxed_of_log`: if the logarithmic occupation estimate holds without holes (explicit input
`hlog`, the conclusion of Lemma `log` with `t = 1.2`, `ξ = .05`, no centres), every tick `j < T` with
`|Y_j| ≤ 1.01 R` is relaxed at scale `R` for `K ≥ (D²r²+1) C_log`, because
`(1+s)^{-2} ≤ (D²r²+1)/(D²r²+s²)` and the distinct cells of the trace are at most the ticks.
`initial_D`: both window tests of `D(R)` then hold, the fast test with an empty list of
exceptional balls.  `initial_D_prob`: failure probability at most that of the log estimate.

## Inputs that remain hypotheses
`hlog` (Lemma `log` without holes), the Brownian comparison for the ordinary walk (Lemma `bm` at
`a = 1`, probability `m^{-15}`, error `m^{.49}`), uniformity/independence of the proposal rows
(`huni`, `hindep`), the same-row dynamics (`hdyn`), the scale conditions `J h_R ≤ .01 R`,
`p_R ≤ 1`, and `K ≥ (D² r² + 1) C_log`.
-/

open MeasureTheory Finset
open scoped ENNReal Classical

namespace ORRW.InitialControllerScales

/-! ## Part A. Coupling the reinforced and ordinary walks on the same rows -/

section Coupling

variable {Ω X M : Type*} [MeasurableSpace Ω] [Countable X]

/-- At tick `t+1` the uniform number in the row of the type of the walk's position at tick `t`
exceeds `a` with probability at most `1 - a`.  `V s ω x` is the uniform number in the row of the
type of `x` at tick `s`; the row at tick `t+1` is independent of the position `Y₀ t`
(`hindep`), and uniform (`huni`). -/
theorem row_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) (V : ℕ → Ω → X → ℝ)
    (Y0 : ℕ → Ω → X) (hY0 : ∀ t x, MeasurableSet {ω | Y0 t ω = x})
    (huni : ∀ s x, μ {ω | a < V s ω x} ≤ ENNReal.ofReal (1 - a))
    (hindep : ∀ t x, μ ({ω | Y0 t ω = x} ∩ {ω | a < V (t + 1) ω x}) =
      μ {ω | Y0 t ω = x} * μ {ω | a < V (t + 1) ω x}) (t : ℕ) :
    μ {ω | a < V (t + 1) ω (Y0 t ω)} ≤ ENNReal.ofReal (1 - a) := by
  have hsub : {ω | a < V (t + 1) ω (Y0 t ω)} ⊆
      ⋃ x, ({ω | Y0 t ω = x} ∩ {ω | a < V (t + 1) ω x}) := by
    intro ω hω
    exact Set.mem_iUnion.2 ⟨Y0 t ω, rfl, hω⟩
  have hsum : ∑' x, μ {ω | Y0 t ω = x} = 1 := by
    have hdisj : Pairwise (Function.onFun Disjoint fun x => {ω | Y0 t ω = x}) := by
      intro x y hxy
      refine Set.disjoint_left.2 fun ω hx hy => hxy ?_
      exact hx.symm.trans hy
    rw [← measure_iUnion hdisj (fun x => hY0 t x)]
    have : (⋃ x, {ω | Y0 t ω = x}) = Set.univ :=
      Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨Y0 t ω, rfl⟩
    rw [this, measure_univ]
  calc μ {ω | a < V (t + 1) ω (Y0 t ω)}
      ≤ μ (⋃ x, ({ω | Y0 t ω = x} ∩ {ω | a < V (t + 1) ω x})) := measure_mono hsub
    _ ≤ ∑' x, μ ({ω | Y0 t ω = x} ∩ {ω | a < V (t + 1) ω x}) := measure_iUnion_le _
    _ = ∑' x, μ {ω | Y0 t ω = x} * μ {ω | a < V (t + 1) ω x} := by
        simp_rw [hindep t]
    _ ≤ ∑' x, μ {ω | Y0 t ω = x} * ENNReal.ofReal (1 - a) :=
        ENNReal.tsum_le_tsum fun x => mul_le_mul_left' (huni _ x) _
    _ = ENNReal.ofReal (1 - a) := by rw [ENNReal.tsum_mul_right, hsum, one_mul]

/-- **First disagreement.**  `Y1 mk` is the reinforced walk from the initial marks `mk` and
`Y0` the ordinary (`a = 1`) walk, driven by the same rows.  A step whose row-uniform is `≤ a`
gives the same displacement for both (`hdyn`), whatever the marks.  Hence the probability that
they disagree at some tick `≤ m` is at most `m (1 - a)`, uniformly over the initial marks. -/
theorem first_disagreement (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) (V : ℕ → Ω → X → ℝ)
    (Y0 : ℕ → Ω → X) (Y1 : M → ℕ → Ω → X) (hY0 : ∀ t x, MeasurableSet {ω | Y0 t ω = x})
    (huni : ∀ s x, μ {ω | a < V s ω x} ≤ ENNReal.ofReal (1 - a))
    (hindep : ∀ t x, μ ({ω | Y0 t ω = x} ∩ {ω | a < V (t + 1) ω x}) =
      μ {ω | Y0 t ω = x} * μ {ω | a < V (t + 1) ω x})
    (hstart : ∀ mk ω, Y1 mk 0 ω = Y0 0 ω)
    (hdyn : ∀ mk t ω, Y1 mk t ω = Y0 t ω → V (t + 1) ω (Y0 t ω) ≤ a →
      Y1 mk (t + 1) ω = Y0 (t + 1) ω)
    (mk : M) (m : ℕ) :
    μ {ω | ∃ s ≤ m, Y1 mk s ω ≠ Y0 s ω} ≤ (m : ℝ≥0∞) * ENNReal.ofReal (1 - a) := by
  have hsub : {ω | ∃ s ≤ m, Y1 mk s ω ≠ Y0 s ω} ⊆
      ⋃ t ∈ range m, {ω | a < V (t + 1) ω (Y0 t ω)} := by
    rintro ω ⟨s, hs, hne⟩
    by_contra hcon
    simp only [Set.mem_iUnion, mem_range, Set.mem_setOf_eq, not_exists, not_lt] at hcon
    have hagree : ∀ t ≤ m, Y1 mk t ω = Y0 t ω := by
      intro t
      induction t with
      | zero => intro _; exact hstart mk ω
      | succ t ih =>
        intro ht
        exact hdyn mk t ω (ih (by omega)) (hcon t (by omega))
    exact hne (hagree s hs)
  calc μ {ω | ∃ s ≤ m, Y1 mk s ω ≠ Y0 s ω}
      ≤ μ (⋃ t ∈ range m, {ω | a < V (t + 1) ω (Y0 t ω)}) := measure_mono hsub
    _ ≤ ∑ t ∈ range m, μ {ω | a < V (t + 1) ω (Y0 t ω)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _t ∈ range m, ENNReal.ofReal (1 - a) :=
        Finset.sum_le_sum fun t _ => row_bound μ a V Y0 hY0 huni hindep t
    _ = (m : ℝ≥0∞) * ENNReal.ofReal (1 - a) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul]

end Coupling

/-! ## Comparison error budget -/

/-- For `0 ≤ 1 - a ≤ c R^{-16}` with `c ≤ 2^{-15}`, `1 ≤ R`, `1 ≤ m ≤ 4R²`:
`m (1 - a) ≤ m^{-6} / 2`. -/
theorem mismatch_budget {a c R m : ℝ} (hc : c ≤ 1 / 32768) (hc0 : 0 ≤ c) (hR : 1 ≤ R)
    (hm1 : 1 ≤ m) (hm : m ≤ 4 * R ^ 2) (ha : 1 - a ≤ c * (R ^ 16)⁻¹) :
    m * (1 - a) ≤ (m ^ 6)⁻¹ / 2 := by
  have hR0 : 0 < R := by linarith
  have hR16 : 0 < R ^ 16 := by positivity
  have hm0 : 0 < m := by linarith
  have hm7 : m ^ 7 ≤ 4 ^ 7 * R ^ 14 := by
    calc m ^ 7 ≤ (4 * R ^ 2) ^ 7 := pow_le_pow_left₀ hm0.le hm 7
      _ = 4 ^ 7 * R ^ 14 := by ring
  have hR14 : R ^ 14 ≤ R ^ 16 := pow_le_pow_right₀ hR (by norm_num)
  have h1 : m * (1 - a) ≤ m * (c * (R ^ 16)⁻¹) := mul_le_mul_of_nonneg_left ha hm0.le
  have h2 : 2 * c * m ^ 7 ≤ R ^ 16 := by
    have : 2 * c * m ^ 7 ≤ 2 * c * (4 ^ 7 * R ^ 14) :=
      mul_le_mul_of_nonneg_left hm7 (by positivity)
    nlinarith [pow_pos hR0 14, hR14]
  have h3 : m * (c * (R ^ 16)⁻¹) ≤ (m ^ 6)⁻¹ / 2 := by
    have e1 : m * (c * (R ^ 16)⁻¹) = (c * m) / R ^ 16 := by ring
    have e2 : (m ^ 6)⁻¹ / 2 = 1 / (2 * m ^ 6) := by ring
    rw [e1, e2, div_le_div_iff₀ hR16 (by positivity)]
    have e3 : c * m * (2 * m ^ 6) = 2 * c * m ^ 7 := by ring
    rw [e3]
    linarith
  exact h1.trans h3

/-- With `m ≥ 2`: `m^{-15} + m^{-6}/2 ≤ m^{-6}`, and `m^{.49} ≤ m^{.492}`. -/
theorem comparison_budget {m : ℝ} (hm : 2 ≤ m) :
    (m ^ 15)⁻¹ + (m ^ 6)⁻¹ / 2 ≤ (m ^ 6)⁻¹ ∧ m ^ (0.49 : ℝ) ≤ m ^ (0.492 : ℝ) := by
  have hm0 : 0 < m := by linarith
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)⟩
  have h9 : (2 : ℝ) ≤ m ^ 9 := by
    calc (2 : ℝ) ≤ 2 ^ 9 := by norm_num
      _ ≤ m ^ 9 := pow_le_pow_left₀ (by norm_num) hm 9
  have e : (m ^ 15)⁻¹ = (m ^ 6)⁻¹ * (m ^ 9)⁻¹ := by
    rw [← mul_inv]
    congr 1
    ring
  rw [e]
  have h6 : 0 < (m ^ 6)⁻¹ := by positivity
  have h9' : (m ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h9
  linarith [mul_le_mul_of_nonneg_left h9' h6.le]

/-- **Comparison transfer.**  If the walks agree through tick `m`, the comparison failure events
(`∃ t ≤ m, ε < dist (Y t) (Bq t)`) coincide, so
`P(Fail Y₁) ≤ P(Fail Y₀) + P(disagreement by `m`)`. -/
theorem comparison_transfer {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) (Y0 Y1 : ℕ → Ω → E) (Bq : ℕ → Ω → E) (ε : ℝ) (m : ℕ) :
    μ {ω | ∃ t ≤ m, ε < dist (Y1 t ω) (Bq t ω)} ≤
      μ {ω | ∃ t ≤ m, ε < dist (Y0 t ω) (Bq t ω)} + μ {ω | ∃ s ≤ m, Y1 s ω ≠ Y0 s ω} := by
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  rintro ω ⟨t, ht, hfail⟩
  by_cases hag : ∃ s ≤ m, Y1 s ω ≠ Y0 s ω
  · exact Or.inr hag
  · push_neg at hag
    exact Or.inl ⟨t, ht, by rwa [← hag t ht]⟩

/-- Transfer an ordinary-walk comparison to the reinforced walk using
the first-disagreement bound. The two errors are added on the same
coupling, without an independence condition on those error events. -/
theorem comparison_near_one {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) (Y0 Y1 Bq : ℕ → Ω → E) (m : ℕ) {a c R : ℝ}
    (hR : 1 ≤ R) (hm : 2 ≤ m) (horizon : (m : ℝ) ≤ 4 * R ^ 2)
    (c0 : 0 ≤ c) (hc : c ≤ 1 / 32768) (ha : 1 - a ≤ c * (R ^ 16)⁻¹)
    (ordinary : μ {ω | ∃ t ≤ m, (m : ℝ) ^ (0.49 : ℝ) < dist (Y0 t ω) (Bq t ω)} ≤
      ENNReal.ofReal (((m : ℝ) ^ 15)⁻¹))
    (disagreement : μ {ω | ∃ t ≤ m, Y1 t ω ≠ Y0 t ω} ≤
      (m : ℝ≥0∞) * ENNReal.ofReal (1 - a)) :
    μ {ω | ∃ t ≤ m, (m : ℝ) ^ (0.492 : ℝ) < dist (Y1 t ω) (Bq t ω)} ≤
      ENNReal.ofReal (((m : ℝ) ^ 6)⁻¹) := by
  have hmReal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨budget, error⟩ := comparison_budget hmReal
  have mismatch := mismatch_budget hc c0 hR (by linarith) horizon ha
  have dm : μ {ω | ∃ t ≤ m, Y1 t ω ≠ Y0 t ω} ≤ ENNReal.ofReal (((m : ℝ) ^ 6)⁻¹ / 2) := by
    refine disagreement.trans ?_
    rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    exact ENNReal.ofReal_le_ofReal mismatch
  have inc : {ω | ∃ t ≤ m, (m : ℝ) ^ (0.492 : ℝ) < dist (Y1 t ω) (Bq t ω)} ⊆
      {ω | ∃ t ≤ m, (m : ℝ) ^ (0.49 : ℝ) < dist (Y1 t ω) (Bq t ω)} := by
    rintro ω ⟨t, ht, hω⟩
    exact ⟨t, ht, error.trans_lt hω⟩
  refine (measure_mono inc).trans ((comparison_transfer μ Y0 Y1 Bq _ m).trans ?_)
  refine (add_le_add ordinary dm).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal budget

/-! ## Part B. The initial-scale `D(R)` from the no-hole logarithmic estimate -/

section InitialD

variable {d : ℕ}

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The potential `V(A,x) = ∑_{y∈A} (1+|y-x|)^{-2}`. -/
noncomputable def Vpot (A : Finset (Ed d)) (x : Ed d) : ℝ :=
  ∑ y ∈ A, ((1 + dist y x) ^ 2)⁻¹

/-- The trace through tick `j`: the distinct cells recorded. -/
noncomputable def trace (Y : ℕ → Ed d) (j : ℕ) : Finset (Ed d) := (range (j + 1)).image Y

/-- Tick `j` is relaxed at scale `b`: `V(A_j ∩ B(Y_j, ρ b), Y_j) ≤ K log b`. -/
def Relaxed (Y : ℕ → Ed d) (ρ b K : ℝ) (j : ℕ) : Prop :=
  Vpot ((trace Y j).filter (fun y => dist y (Y j) ≤ ρ * b)) (Y j) ≤ K * Real.log b

theorem jump_dist (Y : ℕ → Ed d) (J : ℝ) (hJ : ∀ j, dist (Y (j + 1)) (Y j) ≤ J) {s j : ℕ}
    (h : s ≤ j) : dist (Y j) (Y s) ≤ J * ((j - s : ℕ) : ℝ) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    calc dist (Y (n + 1)) (Y s) ≤ dist (Y (n + 1)) (Y n) + dist (Y n) (Y s) := dist_triangle _ _ _
      _ ≤ J + J * ((n - s : ℕ) : ℝ) := add_le_add (hJ n) ih
      _ = J * ((n + 1 - s : ℕ) : ℝ) := by
          have : n + 1 - s = (n - s) + 1 := by omega
          rw [this]; push_cast; ring

/-- The elementary comparison `(1+s)^{-2} ≤ (q+1)/(q+s²)` for `s ≥ 0`, `q > 0`. -/
theorem inv_square_le {s q : ℝ} (hs : 0 ≤ s) (hq : 0 < q) :
    ((1 + s) ^ 2)⁻¹ ≤ (q + 1) * (1 / (q + s ^ 2)) := by
  have h1 : 0 < (1 + s) ^ 2 := by positivity
  have h3 : 0 < q + s ^ 2 := by positivity
  rw [mul_one_div, inv_eq_one_div, div_le_div_iff₀ h1 h3]
  nlinarith [sq_nonneg s, mul_nonneg hq.le hs, mul_nonneg hq.le (sq_nonneg s)]

/-- **From the no-hole logarithmic estimate to relaxed ticks.**  Suppose `hlog` holds (conclusion
of Lemma `log` with `t = 1.2`, `ξ = .05`, no centres): for every `z` with `|z| ≤ 1.175 R`,
`∑_{i ≤ T, |Y_i| ≤ 1.2 R} 1/(D²r²+|Y_i - z|²) ≤ C_log log R`.  Then each tick `j < T` with
`|Y_j| ≤ 1.02 R` is relaxed at scale `R` as soon as `K ≥ (D²r²+1) C_log`. -/
theorem relaxed_of_log (Y : ℕ → Ed d) (R ρ K D r Clog : ℝ) (Tn : ℕ) (hR : 1 ≤ R)
    (hD : 0 < D) (hr : 0 < r) (hρ : ρ ≤ 1 / 100)
    (hK : (D ^ 2 * r ^ 2 + 1) * Clog ≤ K)
    (hlog : ∀ z : Ed d, ‖z‖ ≤ 1.175 * R →
      ∑ i ∈ (range (Tn + 1)).filter (fun i => ‖Y i‖ ≤ 1.2 * R),
        1 / (D ^ 2 * r ^ 2 + dist (Y i) z ^ 2) ≤ Clog * Real.log R)
    {j : ℕ} (hjT : j < Tn) (hj : ‖Y j‖ ≤ 1.02 * R) : Relaxed Y ρ R K j := by
  have hR0 : 0 < R := by linarith
  have hq : 0 < D ^ 2 * r ^ 2 := by positivity
  unfold Relaxed Vpot trace
  -- distinct cells are bounded by ticks
  rw [Finset.filter_image]
  refine le_trans (Finset.sum_image_le_of_nonneg (fun i _ => by positivity)) ?_
  -- termwise comparison
  have hterm : ∀ i ∈ (range (j + 1)).filter (fun i => dist (Y i) (Y j) ≤ ρ * R),
      ((1 + dist (Y i) (Y j)) ^ 2)⁻¹ ≤
        (D ^ 2 * r ^ 2 + 1) * (1 / (D ^ 2 * r ^ 2 + dist (Y i) (Y j) ^ 2)) :=
    fun i _ => inv_square_le dist_nonneg hq
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  have hsub : (range (j + 1)).filter (fun i => dist (Y i) (Y j) ≤ ρ * R) ⊆
      (range (Tn + 1)).filter (fun i => ‖Y i‖ ≤ 1.2 * R) := by
    intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    refine ⟨by omega, ?_⟩
    have h1 := norm_sub_norm_le (Y i) (Y j)
    rw [← dist_eq_norm] at h1
    nlinarith [hi.2, mul_nonneg (sub_nonneg.2 hρ) hR0.le]
  have hz : ‖Y j‖ ≤ 1.175 * R := by linarith
  have hsum : ∑ i ∈ (range (j + 1)).filter (fun i => dist (Y i) (Y j) ≤ ρ * R),
      1 / (D ^ 2 * r ^ 2 + dist (Y i) (Y j) ^ 2) ≤ Clog * Real.log R :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity))
      (hlog (Y j) hz)
  calc (D ^ 2 * r ^ 2 + 1) * ∑ i ∈ (range (j + 1)).filter (fun i => dist (Y i) (Y j) ≤ ρ * R),
        1 / (D ^ 2 * r ^ 2 + dist (Y i) (Y j) ^ 2)
      ≤ (D ^ 2 * r ^ 2 + 1) * (Clog * Real.log R) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((D ^ 2 * r ^ 2 + 1) * Clog) * Real.log R := by ring
    _ ≤ K * Real.log R := mul_le_mul_of_nonneg_right hK (Real.log_nonneg hR)

/-- The assertion `D(R)` (centre `0`; the general centre is a translation): the ordinary test on
every window of length `h` starting in `B_R` and ending strictly before the cap `T`, and the fast
test outside at most `k₁` exceptional balls of radius `rFast ^ d`.
A window `[s,s+h)` may end just before the terminal tick `T`. -/
def DR (Y : ℕ → Ed d) (ρ R K p : ℝ) (h hr T k1 rFast : ℕ) : Prop :=
  (∀ s, ‖Y s‖ ≤ R → s + h ≤ T →
      p * h ≤ (((Ico s (s + h)).filter (Relaxed Y ρ R K)).card : ℝ)) ∧
  ∃ Ex : Finset (Ed d), Ex.card ≤ k1 ∧ ∀ s, ‖Y s‖ ≤ R → s + hr ≤ T →
      (∀ centre ∈ Ex, (rFast : ℝ) ^ d ≤ dist (Y s) centre) →
      p * hr ≤ (((Ico s (s + hr)).filter (Relaxed Y ρ R K)).card : ℝ)

/-- A window all of whose ticks are relaxed contains the fraction `p ≤ 1`. -/
theorem frac_of_all (Y : ℕ → Ed d) (ρ R K p : ℝ) (hp : p ≤ 1) (s len : ℕ)
    (H : ∀ j ∈ Ico s (s + len), Relaxed Y ρ R K j) :
    p * len ≤ (((Ico s (s + len)).filter (Relaxed Y ρ R K)).card : ℝ) := by
  rw [Finset.filter_true_of_mem H, Nat.card_Ico]
  have : s + len - s = len := by omega
  rw [this]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hp

/-- **Initial-scale `D(R)` without exceptional balls.**  Every tick of every tested window
(length `len ∈ {h, hr}`, start in `B_R`, end before the cap) lies in `B_{1.01R}`, hence in
`B_{1.02R}`, and is relaxed by `relaxed_of_log`. -/
theorem initial_D (Y : ℕ → Ed d) (R ρ K D r Clog p J : ℝ) (Tn h hr k1 rFast : ℕ) (hR : 1 ≤ R)
    (hD : 0 < D) (hr0 : 0 < r) (hρ : ρ ≤ 1 / 100) (hK : (D ^ 2 * r ^ 2 + 1) * Clog ≤ K) (hp : p ≤ 1) (hJ0 : 0 ≤ J)
    (hJ : ∀ j, dist (Y (j + 1)) (Y j) ≤ J) (hJh : J * h ≤ R / 100) (hJhr : J * hr ≤ R / 100)
    (hlog : ∀ z : Ed d, ‖z‖ ≤ 1.175 * R →
      ∑ i ∈ (range (Tn + 1)).filter (fun i => ‖Y i‖ ≤ 1.2 * R),
        1 / (D ^ 2 * r ^ 2 + dist (Y i) z ^ 2) ≤ Clog * Real.log R) :
    DR Y ρ R K p h hr Tn k1 rFast := by
  have key : ∀ (len s : ℕ), ‖Y s‖ ≤ R → s + len ≤ Tn → J * len ≤ R / 100 →
      ∀ j ∈ Ico s (s + len), Relaxed Y ρ R K j := by
    intro len s hs hend hJl j hj
    rw [mem_Ico] at hj
    have h1 := jump_dist Y J hJ hj.1
    have h2 : ((j - s : ℕ) : ℝ) ≤ len := by exact_mod_cast (by omega : j - s ≤ len)
    have h3 : dist (Y j) (Y s) ≤ R / 100 :=
      h1.trans ((mul_le_mul_of_nonneg_left h2 hJ0).trans hJl)
    have h4 := norm_sub_norm_le (Y j) (Y s)
    rw [← dist_eq_norm] at h4
    exact relaxed_of_log Y R ρ K D r Clog Tn hR hD hr0 hρ hK hlog (by omega)
      (by linarith)
  refine ⟨fun s hs hend => frac_of_all Y ρ R K p hp s h (key h s hs hend hJh),
    ⟨∅, by simp, fun s hs hend _ => frac_of_all Y ρ R K p hp s hr (key hr s hs hend hJhr)⟩⟩

/-- **Failure probability of `D(R)` at the initial scale.**  `Elog` is the event on which the
logarithmic estimate holds (probability at least `1 - R^{-A}`, `A = P_* + 2`); off the failure of
that estimate `D(R)` holds with an empty list of exceptional balls. -/
theorem initial_D_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℕ → Ed d)
    (Tn : Ω → ℕ) (Elog : Set Ω) (ε : ℝ≥0∞) (hε : μ Elogᶜ ≤ ε)
    (R ρ K D r Clog p J : ℝ) (h hr k1 rFast : ℕ) (hR : 1 ≤ R) (hD : 0 < D) (hr0 : 0 < r)
    (hρ : ρ ≤ 1 / 100)
    (hK : (D ^ 2 * r ^ 2 + 1) * Clog ≤ K) (hp : p ≤ 1) (hJ0 : 0 ≤ J)
    (hJ : ∀ ω j, dist (Y ω (j + 1)) (Y ω j) ≤ J) (hJh : J * h ≤ R / 100)
    (hJhr : J * hr ≤ R / 100)
    (hlog : ∀ ω ∈ Elog, ∀ z : Ed d, ‖z‖ ≤ 1.175 * R →
      ∑ i ∈ (range (Tn ω + 1)).filter (fun i => ‖Y ω i‖ ≤ 1.2 * R),
        1 / (D ^ 2 * r ^ 2 + dist (Y ω i) z ^ 2) ≤ Clog * Real.log R) :
    μ {ω | ¬ DR (Y ω) ρ R K p h hr (Tn ω) k1 rFast} ≤ ε := by
  refine le_trans (measure_mono ?_) hε
  intro ω hω hmem
  exact hω (initial_D (Y ω) R ρ K D r Clog p J (Tn ω) h hr k1 rFast hR hD hr0 hρ hK hp hJ0
    (hJ ω) hJh hJhr (hlog ω hmem))

end InitialD

end ORRW.InitialControllerScales

open ORRW.InitialControllerScales in
#print axioms first_disagreement
open ORRW.InitialControllerScales in
#print axioms mismatch_budget
open ORRW.InitialControllerScales in
#print axioms comparison_near_one
open ORRW.InitialControllerScales in
#print axioms initial_D
open ORRW.InitialControllerScales in
#print axioms initial_D_prob
