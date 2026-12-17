import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic

/-!
# The recorded comparison `C(j)`

Manuscript: `ORRW.tex`, "Order of the induction" and "Using the coupling at stage `N`":
after proving `D(j)` at `N = 100 j²`, take `m = j²` and the confinement ball of radius `j/2` about a
start in `B(u, j/4)`.  Sum the joint estimate over the at most `m_j` starts before the reduced cap
and add the single probability `j^{-P_*}` of failure of the window estimate.  The tracking error is
`j^.10 < j^.13`, the failure probability `j^{-400} + m_j j^{-200}`.

## What is proved
* `average_over_atoms`: **conditioning at observed starts.**  If the start event is a countable
  disjoint union of observed-history atoms `A i` and the failure event `B` has `μ(A i ∩ B) ≤ ε μ(A i)`
  on each atom, then `μ(⋃ A i ∩ B) ≤ ε μ(⋃ A i)`.  `start_failure_of_atoms` turns this into
  `μ.real (Fail k ∩ Good) ≤ ε`: the retry probability is conditional at the observed start, and the
  restriction to the good window event `Good` is made after conditioning (it is part of `B`).
* `comparison_failure`: summing over `m` starts, `μ(⋃_{k<m} Fail k) ≤ ε₁ + m ε₂` with `ε₁` the single
  failure probability of `D(j)` (`Goodᶜ`) charged once.
* `error_scale_le`: the retry error `(j²)^.05 = j^.10 ≤ j^.13`.
* `start_rate_le`: with `m = j²`, the retry and fresh-window failures `m^{-450} + m^{-1000} ≤ j^{-200}`.
* `comparison_C`: the export: with `ε₁ = j^{-400}` and `ε₂ = j^{-200}`, failure probability
  `≤ j^{-400} + m_j j^{-200}`.
* Stage lemmas for passing the earlier-scale controller (below).

## The earlier-scale input `D(⌊j/20⌋)` and `hCstep`
The retry lemma at horizon `m = j²` uses the controller `D(⌊√m/20⌋)`, and `⌊√(j²)/20⌋ = ⌊j/20⌋`
(`sqrt_sq_div`).  It enters (a) the fresh-walk windows (`FreshRetryWindows`: `m^{-1000}`) and (b) the
continuation's windows (`hCont` of `ProposalSpliceStep.splice_probability`).  It is **not** an
argument of `hCstep` in `ControllerInductionOrder.lean`
(`hCstep : ∀ R, R0 ≤ R → jStar ≤ R → D R → Bm (R^2) → C R`).  To pass it:
The lemmas below prove the index inequalities under `20 * R0 ≤ jStar`.
The induction interface must pass the earlier controller estimate to the comparison step.

The conditional estimate on each observed marked history is an input to
`comparison_C_of_observed_starts`. To apply a deterministic-cut splice estimate
here one must identify the conditional law and the retry events at that history.
The common good-window exception is charged once over all starts.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace ORRW.RecordedScaleComparison

/-! ## 1. Averaging over observed starts -/

theorem average_over_atoms {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (μ : Measure Ω)
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Function.onFun Disjoint A))
    (B : Set Ω) (hB : MeasurableSet B) (ε : ℝ≥0∞)
    (hatom : ∀ i, μ (A i ∩ B) ≤ ε * μ (A i)) :
    μ ((⋃ i, A i) ∩ B) ≤ ε * μ (⋃ i, A i) := by
  have hdisj' : Pairwise (Function.onFun Disjoint fun i => A i ∩ B) := fun i j hij =>
    Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hdisj hij) hx.1 hx'.1
  have e : (⋃ i, A i) ∩ B = ⋃ i, A i ∩ B := Set.iUnion_inter B A
  rw [e, measure_iUnion hdisj' (fun i => (hA i).inter hB), measure_iUnion hdisj hA]
  calc ∑' i, μ (A i ∩ B) ≤ ∑' i, ε * μ (A i) := ENNReal.tsum_le_tsum hatom
    _ = ε * ∑' i, μ (A i) := ENNReal.tsum_mul_left

/-- The failure of start `k`, restricted to the good window event, has probability at most `ε`
if on every observed-history atom of the start the conditional-style bound holds. -/
theorem start_failure_of_atoms {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (Fail Good : Set Ω)
    (hB : MeasurableSet (Fail ∩ Good)) (hsub : Fail ∩ Good ⊆ ⋃ i, A i) (ε : ℝ) (hε : 0 ≤ ε)
    (hatom : ∀ i, μ.real (A i ∩ (Fail ∩ Good)) ≤ ε * μ.real (A i)) :
    μ.real (Fail ∩ Good) ≤ ε := by
  have h1 : ∀ i, μ (A i ∩ (Fail ∩ Good)) ≤ ENNReal.ofReal ε * μ (A i) := fun i => by
    have h := hatom i
    calc μ (A i ∩ (Fail ∩ Good)) = ENNReal.ofReal (μ.real (A i ∩ (Fail ∩ Good))) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (ε * μ.real (A i)) := ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal ε * μ (A i) := by
          rw [ENNReal.ofReal_mul hε, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h2 := average_over_atoms μ A hA hdisj (Fail ∩ Good) hB (ENNReal.ofReal ε) h1
  have h3 : μ (Fail ∩ Good) ≤ ENNReal.ofReal ε * μ (⋃ i, A i) := by
    refine le_trans (measure_mono ?_) h2
    intro x hx
    exact ⟨hsub hx, hx⟩
  have h4 : μ (Fail ∩ Good) ≤ ENNReal.ofReal ε :=
    h3.trans (by
      calc ENNReal.ofReal ε * μ (⋃ i, A i) ≤ ENNReal.ofReal ε * 1 :=
            mul_le_mul_left' prob_le_one _
        _ = ENNReal.ofReal ε := mul_one _)
  simp only [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hε h4

/-! ## 2. Summing over the starts -/

theorem real_mono''' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S T : Set Ω} (h : S ⊆ T) : μ.real S ≤ μ.real T := by
  simp only [measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

theorem real_union_le''' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S T : Set Ω) : μ.real (S ∪ T) ≤ μ.real S + μ.real T := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (measure_union_le S T)

theorem real_biUnion_le' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : ℕ) (W : ℕ → Set Ω) (ε : ℝ) (h : ∀ k < M, μ.real (W k) ≤ ε) :
    μ.real (⋃ k ∈ Finset.range M, W k) ≤ (M : ℝ) * ε := by
  have h1 : μ (⋃ k ∈ Finset.range M, W k) ≤ ∑ k ∈ Finset.range M, μ (W k) :=
    measure_biUnion_finset_le _ _
  calc μ.real (⋃ k ∈ Finset.range M, W k) ≤ ∑ k ∈ Finset.range M, μ.real (W k) := by
        simp only [measureReal_def]
        rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top μ _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun k _ => measure_ne_top μ _) h1
    _ ≤ ∑ k ∈ Finset.range M, ε := Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.1 hk))
    _ = (M : ℝ) * ε := by simp

/-- **Sum over the starts.**  At most `m` starts; the failure of the window estimate (`Goodᶜ`) is
charged once, the per-start joint failures `Fail k ∩ Good` each cost `ε₂`. -/
theorem comparison_failure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (m : ℕ) (Fail : ℕ → Set Ω) (Good : Set Ω) (ε₁ ε₂ : ℝ)
    (hGood : μ.real Goodᶜ ≤ ε₁) (hstart : ∀ k < m, μ.real (Fail k ∩ Good) ≤ ε₂) :
    μ.real (⋃ k ∈ Finset.range m, Fail k) ≤ ε₁ + (m : ℝ) * ε₂ := by
  have hsub : (⋃ k ∈ Finset.range m, Fail k) ⊆
      Goodᶜ ∪ ⋃ k ∈ Finset.range m, (Fail k ∩ Good) := by
    intro x hx
    by_cases hg : x ∈ Good
    · refine Set.mem_union_right _ ?_
      simp only [Set.mem_iUnion] at hx ⊢
      obtain ⟨k, hk, hxk⟩ := hx
      exact ⟨k, hk, hxk, hg⟩
    · exact Set.mem_union_left _ hg
  have h1 := (real_mono''' μ hsub).trans (real_union_le''' μ _ _)
  have h2 := real_biUnion_le' μ m (fun k => Fail k ∩ Good) ε₂ hstart
  linarith

/-! ## 3. Exponent arithmetic at `m = j²` -/

theorem sq_rpow {j : ℝ} (hj : 0 ≤ j) (a : ℝ) : (j ^ 2) ^ a = j ^ (2 * a) := by
  rw [Real.rpow_mul hj, Real.rpow_two]

/-- The retry error `(j²)^.05 = j^.10` is below the tracking error `j^.13`. -/
theorem error_scale_le {j : ℕ} (hj : 1 ≤ j) :
    (((j ^ 2 : ℕ) : ℝ)) ^ (0.05 : ℝ) ≤ (j : ℝ) ^ (0.13 : ℝ) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := by linarith
  rw [Nat.cast_pow, sq_rpow hj0]
  apply Real.rpow_le_rpow_of_exponent_le hj1
  norm_num

/-- Events exceeding the tracking error `j^.13` also exceed the retry error `(j²)^.05`. -/
theorem exceeds_subset {Ω E : Type*} [Norm E] {j : ℕ} (hj : 1 ≤ j) (X : Ω → E) :
    {ω | (j : ℝ) ^ (0.13 : ℝ) < ‖X ω‖} ⊆ {ω | (((j ^ 2 : ℕ) : ℝ)) ^ (0.05 : ℝ) < ‖X ω‖} :=
  fun _ h => lt_of_le_of_lt (error_scale_le hj) h

theorem sqrt_sq_div (j : ℕ) : Nat.sqrt (j ^ 2) / 20 = j / 20 := by
  rw [Nat.sqrt_eq']

/-- With `m = j²`: the retry bound `m^{-450}` plus the fresh-window bound `m^{-1000}` is at most
`j^{-200}`. -/
theorem start_rate_le {j : ℕ} (hj : 2 ≤ j) :
    (((j ^ 2 : ℕ) : ℝ)) ^ (-450 : ℝ) + (((j ^ 2 : ℕ) : ℝ)) ^ (-1000 : ℝ) ≤ (j : ℝ) ^ (-200 : ℝ) := by
  have hx : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hx0 : (0 : ℝ) ≤ j := by linarith
  have hx1 : (1 : ℝ) ≤ j := by linarith
  have conv : ∀ k : ℕ, (j : ℝ) ^ (-(k : ℝ)) = 1 / (j : ℝ) ^ k := fun k => by
    rw [Real.rpow_neg hx0, Real.rpow_natCast, one_div]
  rw [Nat.cast_pow, sq_rpow hx0, sq_rpow hx0]
  have e900 : (j : ℝ) ^ (2 * (-450 : ℝ)) = 1 / (j : ℝ) ^ 900 := by
    rw [show (2 : ℝ) * (-450) = -((900 : ℕ) : ℝ) by norm_num, conv 900]
  have e2000 : (j : ℝ) ^ (2 * (-1000 : ℝ)) = 1 / (j : ℝ) ^ 2000 := by
    rw [show (2 : ℝ) * (-1000) = -((2000 : ℕ) : ℝ) by norm_num, conv 2000]
  have e200 : (j : ℝ) ^ (-200 : ℝ) = 1 / (j : ℝ) ^ 200 := by
    rw [show (-200 : ℝ) = -((200 : ℕ) : ℝ) by norm_num, conv 200]
  rw [e900, e2000, e200]
  have pos300 : (0 : ℝ) < (j : ℝ) ^ 300 := pow_pos (by linarith) 300
  have h900 : 1 / (j : ℝ) ^ 900 ≤ 1 / (j : ℝ) ^ 300 :=
    one_div_le_one_div_of_le pos300 (pow_le_pow_right₀ hx1 (by norm_num))
  have h2000 : 1 / (j : ℝ) ^ 2000 ≤ 1 / (j : ℝ) ^ 300 :=
    one_div_le_one_div_of_le pos300 (pow_le_pow_right₀ hx1 (by norm_num))
  have hsplit : 1 / (j : ℝ) ^ 300 = 1 / (j : ℝ) ^ 200 * (1 / (j : ℝ) ^ 100) := by ring
  have h3 : (3 : ℝ) ≤ (j : ℝ) ^ 100 := by
    have : (2 : ℝ) ^ 100 ≤ (j : ℝ) ^ 100 := pow_le_pow_left₀ (by norm_num) hx 100
    have h2 : (3 : ℝ) ≤ 2 ^ 100 := by norm_num
    linarith
  have hsmall : 1 / (j : ℝ) ^ 100 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
  have hpos : 0 ≤ 1 / (j : ℝ) ^ 200 := div_nonneg zero_le_one (pow_nonneg hx0 _)
  rw [hsplit] at h900 h2000
  nlinarith [mul_le_mul_of_nonneg_left hsmall hpos]

/-! ## 4. The export -/

/-- **The recorded comparison.**  For `j ≥ 2` and at most `m_j` starts: if the window estimate `D(j)`
fails with probability at most `j^{-400}` (`Goodᶜ`) and each start's joint retry failure (tracking
error above `j^.13`, within `j/2` of the start, before the reduced cap, restricted to `Good`) has
probability at most `j^{-200}`, then some comparison fails with probability at most
`j^{-400} + m_j j^{-200}`. -/
theorem comparison_C {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (j m : ℕ) (Fail : ℕ → Set Ω) (Good : Set Ω)
    (hGood : μ.real Goodᶜ ≤ (j : ℝ) ^ (-400 : ℝ))
    (hstart : ∀ k < m, μ.real (Fail k ∩ Good) ≤ (j : ℝ) ^ (-200 : ℝ)) :
    μ.real (⋃ k ∈ Finset.range m, Fail k) ≤
      (j : ℝ) ^ (-400 : ℝ) + (m : ℝ) * (j : ℝ) ^ (-200 : ℝ) :=
  comparison_failure μ m Fail Good _ _ hGood hstart

/-- Combine the estimates on the observed histories while charging the common
window exception only once. Index sets are allowed to vary with the start. -/
theorem comparison_C_of_observed_starts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (j m : ℕ) (Fail : ℕ → Set Ω) (Good : Set Ω)
    (ι : ℕ → Type*) [∀ k, Countable (ι k)] (A : ∀ k, ι k → Set Ω)
    (hm : ∀ k < m, ∀ i, MeasurableSet (A k i))
    (hd : ∀ k < m, Pairwise (Function.onFun Disjoint (A k)))
    (hB : ∀ k < m, MeasurableSet (Fail k ∩ Good))
    (hcover : ∀ k < m, Fail k ∩ Good ⊆ ⋃ i, A k i)
    (hGood : μ.real Goodᶜ ≤ (j : ℝ) ^ (-400 : ℝ))
    (hatom : ∀ k < m, ∀ i, μ.real (A k i ∩ (Fail k ∩ Good)) ≤
      (j : ℝ) ^ (-200 : ℝ) * μ.real (A k i)) :
    μ.real (⋃ k ∈ Finset.range m, Fail k) ≤
      (j : ℝ) ^ (-400 : ℝ) + (m : ℝ) * (j : ℝ) ^ (-200 : ℝ) := by
  apply comparison_C μ j m Fail Good hGood
  intro k hk
  exact start_failure_of_atoms μ (A k) (hm k hk) (hd k hk) (Fail k) Good
    (hB k hk) (hcover k hk) _ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hatom k hk)

/-! ## 5. Stage lemmas for `hCstep` -/

/-- `R₀ ≤ ⌊R/20⌋` once `R ≥ 20 R₀`. -/
theorem scale_ge {R0 jStar R : ℕ} (h : 20 * R0 ≤ jStar) (hR : jStar ≤ R) : R0 ≤ R / 20 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

/-- The earlier controller lives at an earlier stage: `100 ⌊R/20⌋² < 100 R²`. -/
theorem stage_lt {R : ℕ} (hR : 1 ≤ R) : 100 * (R / 20) ^ 2 < 100 * R ^ 2 := by
  have h : R / 20 < R := Nat.div_lt_self hR (by norm_num)
  have := Nat.pow_lt_pow_left h (by norm_num : (2 : ℕ) ≠ 0)
  omega

/-! ## 6. Observed-history atoms of the start (Task 54) -/

/-- Conditioning at a positive-mass atom `A`: a conditional bound on `S` is the joint bound
`μ(A ∩ S) ≤ ε μ(A)`.  Zero-mass atoms satisfy it trivially. -/
theorem atom_joint_of_conditional {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A S : Set Ω) (hA : MeasurableSet A) (ε : ℝ)
    (h : μ A ≠ 0 → (ProbabilityTheory.cond μ A).real S ≤ ε) :
    μ.real (A ∩ S) ≤ ε * μ.real A := by
  by_cases hz : μ A = 0
  · have hn : μ (A ∩ S) = 0 := measure_mono_null Set.inter_subset_left hz
    simp [measureReal_def, hn, hz]
  · have key := h hz
    have hA0 : 0 < μ.real A := ENNReal.toReal_pos hz (measure_ne_top _ _)
    have eq : (ProbabilityTheory.cond μ A).real S = μ.real (A ∩ S) / μ.real A := by
      rw [measureReal_def, ProbabilityTheory.cond_apply hA, ENNReal.toReal_mul,
        ENNReal.toReal_inv, measureReal_def, measureReal_def, inv_mul_eq_div]
    rw [eq, div_le_iff₀ hA0] at key
    exact key

/-- **The atom estimate.**  At an observed start-history atom `A`, if the continuation failure
`premise ∩ error` (the retry bound `m^{-450}`, applied to the measure conditioned on `A`) and the
fresh-window failure `Fresh` (`m^{-1000}`, by `fresh_event_conditional`) cover `Fail ∩ Good` inside
`A`, then `μ(A ∩ Fail ∩ Good) ≤ ε μ(A)`.  `Good` stays inside the event: no conditioning on `Good`
is used. -/
theorem atom_bound_of_retry {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (Fail Good premise error Fresh : Set Ω)
    (hsub : A ∩ (Fail ∩ Good) ⊆ A ∩ ((premise ∩ error) ∪ Fresh)) (ε₁ ε₂ ε : ℝ)
    (hret : μ A ≠ 0 → (ProbabilityTheory.cond μ A).real (premise ∩ error) ≤ ε₁)
    (hfresh : μ A ≠ 0 → (ProbabilityTheory.cond μ A).real Fresh ≤ ε₂) (hε : ε₁ + ε₂ ≤ ε) :
    μ.real (A ∩ (Fail ∩ Good)) ≤ ε * μ.real A := by
  have step := atom_joint_of_conditional μ A ((premise ∩ error) ∪ Fresh) hA (ε₁ + ε₂) (by
    intro hz
    letI : IsProbabilityMeasure (ProbabilityTheory.cond μ A) :=
      ProbabilityTheory.cond_isProbabilityMeasure hz
    exact (real_union_le''' _ _ _).trans (add_le_add (hret hz) (hfresh hz)))
  have hμ : 0 ≤ μ.real A := ENNReal.toReal_nonneg
  calc μ.real (A ∩ (Fail ∩ Good)) ≤ μ.real (A ∩ ((premise ∩ error) ∪ Fresh)) :=
        real_mono''' μ hsub
    _ ≤ (ε₁ + ε₂) * μ.real A := step
    _ ≤ ε * μ.real A := mul_le_mul_of_nonneg_right hε hμ

/-- The earlier controller used by the retry at horizon `m = j²`: `⌊√m/20⌋ = ⌊j/20⌋`, it lies above
`R₀`, and it is established at a stage strictly before `100 j²`. -/
theorem earlier_scale_stage {R0 jStar j : ℕ} (h20 : 20 * R0 ≤ jStar) (hj : jStar ≤ j)
    (hj1 : 1 ≤ j) :
    Nat.sqrt (j ^ 2) / 20 = j / 20 ∧ R0 ≤ j / 20 ∧ 100 * (j / 20) ^ 2 < 100 * j ^ 2 :=
  ⟨sqrt_sq_div j, scale_ge h20 hj, stage_lt hj1⟩

/-- **The recorded comparison from retry atoms.**  Feeds `atom_bound_of_retry` (with the exponent
arithmetic `start_rate_le` at `m = j²`) into `comparison_C_of_observed_starts`: at each observed
start-history atom `A k i`, the retry bound `(j²)^{-450}` for `premise ∩ error` and the fresh-window
bound `(j²)^{-1000}` for `Fresh` cover `Fail k ∩ Good`; `Good` stays inside the event and
`P(Goodᶜ)` is charged once. -/
theorem comparison_C_of_retry_atoms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (j m : ℕ) (hj : 2 ≤ j) (Fail premise error Fresh : ℕ → Set Ω)
    (Good : Set Ω) (ι : ℕ → Type*) [∀ k, Countable (ι k)] (A : ∀ k, ι k → Set Ω)
    (hm : ∀ k < m, ∀ i, MeasurableSet (A k i))
    (hd : ∀ k < m, Pairwise (Function.onFun Disjoint (A k)))
    (hB : ∀ k < m, MeasurableSet (Fail k ∩ Good))
    (hcover : ∀ k < m, Fail k ∩ Good ⊆ ⋃ i, A k i)
    (hGood : μ.real Goodᶜ ≤ (j : ℝ) ^ (-400 : ℝ))
    (hsub : ∀ k < m, ∀ i, A k i ∩ (Fail k ∩ Good) ⊆
      A k i ∩ ((premise k ∩ error k) ∪ Fresh k))
    (hret : ∀ k < m, ∀ i, μ (A k i) ≠ 0 →
      (ProbabilityTheory.cond μ (A k i)).real (premise k ∩ error k) ≤
        (((j ^ 2 : ℕ) : ℝ)) ^ (-450 : ℝ))
    (hfresh : ∀ k < m, ∀ i, μ (A k i) ≠ 0 →
      (ProbabilityTheory.cond μ (A k i)).real (Fresh k) ≤ (((j ^ 2 : ℕ) : ℝ)) ^ (-1000 : ℝ)) :
    μ.real (⋃ k ∈ Finset.range m, Fail k) ≤
      (j : ℝ) ^ (-400 : ℝ) + (m : ℝ) * (j : ℝ) ^ (-200 : ℝ) :=
  comparison_C_of_observed_starts μ j m Fail Good ι A hm hd hB hcover hGood
    fun k hk i => atom_bound_of_retry μ (A k i) (hm k hk i) (Fail k) Good (premise k) (error k)
      (Fresh k) (hsub k hk i) _ _ _ (hret k hk i) (hfresh k hk i) (start_rate_le hj)

#print axioms ORRW.RecordedScaleComparison.average_over_atoms
#print axioms ORRW.RecordedScaleComparison.start_failure_of_atoms
#print axioms ORRW.RecordedScaleComparison.comparison_failure
#print axioms ORRW.RecordedScaleComparison.error_scale_le
#print axioms ORRW.RecordedScaleComparison.start_rate_le
#print axioms ORRW.RecordedScaleComparison.comparison_C
#print axioms ORRW.RecordedScaleComparison.scale_ge
#print axioms ORRW.RecordedScaleComparison.comparison_C_of_observed_starts
#print axioms ORRW.RecordedScaleComparison.stage_lt
#print axioms ORRW.RecordedScaleComparison.atom_joint_of_conditional
#print axioms ORRW.RecordedScaleComparison.atom_bound_of_retry
#print axioms ORRW.RecordedScaleComparison.earlier_scale_stage
#print axioms ORRW.RecordedScaleComparison.comparison_C_of_retry_atoms

end ORRW.RecordedScaleComparison
