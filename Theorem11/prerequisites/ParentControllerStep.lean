import ParentFastRelaxation
import ParentWindowTiling
import Mathlib.Tactic

/-!
# The large-scale step: both tests of `D(R)` on one parent record

Manuscript: `ORRW.tex`, "Closing the periodic-lattice induction" (the fast test, then "For ordinary
windows use Lemma `site` at each of the first `M_R` visits to `B_R`").

## What is proved
* `ordinary_window`: **deterministic combination on one realisation.**  `ParentFastRelaxation.
  hguar_export` (eligible `h_r`-windows inside an `h_R`-window have the fraction `p_r` of parent
  relaxed ticks) is fed to `ParentWindowTiling.manuscript_tiling_recovery` (tile the `h_R`-window
  with `h_r`-windows, discarding the incomplete piece and the windows starting in exceptional
  cells).  The discarded length fits in the margin `p_r - p_R ≥ 1/log R` by
  `manuscript_tiling_recovery`, so an `h_R`-window with at most `h_R^.6` visits to every cell has the
  fraction `p_R = relaxedFraction R` of parent-relaxed ticks.  The fast and the ordinary assertions
  are both statements about the *same* record `I.Y`, `I.trace`.
* `real_biUnion_le`: union bound over the first `M_R` visits.
* `window_budget`: `M_R · h_R^{-A} ≤ R^{-(P+5)}` with `A = 25 (P+9)` and `M_R = ⌈C₀ R² log R⌉`,
  for `R ≥ max 2 (C₀+2)`.
* `failure_budget`: trigger failure `3 R^{-(P+5)}` + window failures `M_R · ε ≤ R^{-(P+5)}` give
  total `4 R^{-(P+5)} ≤ R^{-P}` for `R ≥ 2`.
* `parent_step`: the **finite-horizon step in the form used by Task 40 and `hDstep`**: for
  `R ≥ max 2 (C₀+2)`, the event that the two tests of `D(R)` do not both hold (windows ending
  strictly before the terminal tick) has probability at most `R^{-P}`, provided it is contained in
  `Trig ∪ ⋃_{k<M_R} W k`.  Since the bound is uniform in the finite horizon, increasing the horizon
  (permanence of failure) gives `D(R)` on records with infinite cap.

## Inputs that remain hypotheses
* `hTrig`: the checked trigger bound `μ(Trig) ≤ 3 R^{-(P+5)}` (`ControllerTriggers.
  controllerTriggers`; it in turn depends on Task 13 `InnerHitContinuation` and Task 15 through the
  trial reports and conditional moments listed in that file).  `Trig` is the event "a coarse trigger
  occurs, or no valid annulus has no fine trigger".
* `hW`: Lemma `site` at the `k`-th visit to `B_R`: the event `W k` that the cell-visit maximum in the
  `k`-th `h_R`-window exceeds `h_R^.6` (or the window estimate fails) has probability at most
  `h_R^{-A}`.
* `hFail`: on `(Trig ∪ ⋃ W k)ᶜ` both tests hold.  `ordinary_window` is the deterministic content of
  this inclusion; assembling the realisation into `ParentInputs` (annulus, flags, `S`, `Ex`) is the
  valid-annulus construction.
-/

open Finset MeasureTheory
open scoped Classical

namespace ORRW.ParentControllerStep

open ORRW.ParentFastRelaxation ORRW.ParentWindowTiling

/-! ## 1. The deterministic combination -/

/-- On a realisation described by `ParentInputs`, an `h_R`-window completed before the terminal tick,
starting in `B_{1.01R}`, in which no cell is visited more than `h_R^.6` times, has at least the
fraction `p_R = relaxedFraction R` of parent-relaxed ticks.  Here `p = p_r = relaxedFraction r`, the
exceptional set `Ex` has at most `C k₁ (r^d+1)^d` cells and contains every cell in an excluded ball
`B(q, r^d)`, `q ∈ S`. -/
theorem ordinary_window {d : ℕ} (hd : 1 ≤ d) (C k1 : ℝ) (hC : 0 ≤ C) (hk : 0 ≤ k1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ (I : ParentInputs d), R₀ ≤ I.R →
      I.hr = hScale (rScale d I.R : ℝ) → I.p = relaxedFraction (rScale d I.R : ℝ) →
      ∀ (Ex : Finset (Ed d)) (s : ℕ),
        (∀ t, s ≤ t → t ≤ s + hScale I.R →
          (∃ q ∈ I.S, dist (I.Y t) q < (I.r : ℝ) ^ d) → I.Y t ∈ Ex) →
        (Ex.card : ℝ) ≤ C * k1 * ((rScale d I.R : ℝ) ^ d + 1) ^ d →
        (∀ c, (((Ico s (s + hScale I.R)).filter (fun j => I.Y j = c)).card : ℝ) ≤
            (hScale I.R : ℝ) ^ (0.6 : ℝ)) →
        s + hScale I.R < I.T →
        (∀ t, s ≤ t → t ≤ s + hScale I.R → ‖I.Y t‖ ≤ 1.01 * I.R) →
        relaxedFraction I.R * (hScale I.R : ℝ) ≤
          (((Ico s (s + hScale I.R)).filter
            (RelaxedAt I.trace I.Y I.ρ I.R I.K)).card : ℝ) := by
  obtain ⟨R₀, h2, h⟩ := manuscript_tiling_recovery (ι := Ed d) hd C k1 hC hk
  refine ⟨R₀, h2, ?_⟩
  intro I hR hhr hp Ex s hEx hcard hV hsT hB
  have hguar := hguar_export I Ex s (hScale I.R) hsT hEx hB
  rw [hhr, hp] at hguar
  exact h I.R hR I.Y (RelaxedAt I.trace I.Y I.ρ I.R I.K) Ex s hcard hV hguar

/-! ## 2. Real-valued union bounds -/

theorem real_biUnion_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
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

theorem real_mono'' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S T : Set Ω} (h : S ⊆ T) : μ.real S ≤ μ.real T := by
  simp only [measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

theorem real_union_le'' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S T : Set Ω) : μ.real (S ∪ T) ≤ μ.real S + μ.real T := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (measure_union_le S T)

/-! ## 3. The budget -/

/-- `M_R h_R^{-A} ≤ R^{-(P+5)}` for `M_R = ⌈C₀ R² log R⌉`, `A = 25 (P+9)`, `R ≥ max 2 (C₀+2)`. -/
theorem window_budget {C0 P : ℝ} (hC0 : 0 ≤ C0) (hP : 0 ≤ P) {R : ℝ}
    (hR : max 2 (C0 + 2) ≤ R) :
    (⌈C0 * R ^ 2 * Real.log R⌉₊ : ℝ) * (hScale R : ℝ) ^ (-(25 * (P + 9))) ≤
      R ^ (-(P + 5)) := by
  have h2R : (2 : ℝ) ≤ R := (le_max_left _ _).trans hR
  have hRC : C0 + 2 ≤ R := (le_max_right _ _).trans hR
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hlog : Real.log R ≤ R := by
    have := Real.log_le_sub_one_of_pos hR0
    linarith
  have hlog0 : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hM : (⌈C0 * R ^ 2 * Real.log R⌉₊ : ℝ) ≤ R ^ 4 := by
    have hnn : 0 ≤ C0 * R ^ 2 * Real.log R := mul_nonneg (mul_nonneg hC0 (sq_nonneg R)) hlog0
    have h1 := (Nat.ceil_lt_add_one hnn).le
    have h2 : C0 * R ^ 2 * Real.log R ≤ C0 * R ^ 3 := by
      have h : R ^ 2 * Real.log R ≤ R ^ 2 * R :=
        mul_le_mul_of_nonneg_left hlog (sq_nonneg R)
      nlinarith [mul_le_mul_of_nonneg_left h hC0]
    have h3 : (C0 + 1) * R ^ 3 ≤ R ^ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.2 (show C0 + 1 ≤ R by linarith)) (pow_nonneg hR0.le 3)]
    have h4 : 1 ≤ R ^ 3 := one_le_pow₀ hR1
    linarith
  have hh : R ^ (0.04 : ℝ) ≤ (hScale R : ℝ) := hScale_ge R
  have hx : 0 < R ^ (0.04 : ℝ) := Real.rpow_pos_of_pos hR0 _
  have hA : (0 : ℝ) < 25 * (P + 9) := by linarith
  have hneg : (hScale R : ℝ) ^ (-(25 * (P + 9))) ≤ R ^ (-(P + 9)) := by
    have hpos : 0 < (hScale R : ℝ) := lt_of_lt_of_le hx hh
    have e1 : (R ^ (0.04 : ℝ)) ^ (25 * (P + 9)) = R ^ (P + 9) := by
      rw [← Real.rpow_mul hR0.le]
      congr 1
      have : (0.04 : ℝ) = 1 / 25 := by norm_num
      rw [this]
      ring
    have h1 : (R ^ (0.04 : ℝ)) ^ (25 * (P + 9)) ≤ (hScale R : ℝ) ^ (25 * (P + 9)) :=
      Real.rpow_le_rpow hx.le hh hA.le
    rw [Real.rpow_neg hpos.le, Real.rpow_neg hR0.le]
    rw [e1] at h1
    exact inv_anti₀ (Real.rpow_pos_of_pos hR0 _) h1
  have hprod := mul_le_mul hM hneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have e : R ^ 4 * R ^ (-(P + 9)) = R ^ (-(P + 5)) := by
    rw [← Real.rpow_natCast R 4, ← Real.rpow_add hR0]
    congr 1
    push_cast
    ring
  exact hprod.trans e.le

/-- The total failure: the trigger event `3 R^{-(P+5)}` plus the `M_R` window events of total mass
`≤ R^{-(P+5)}` is at most `R^{-P}` (`R ≥ 2`). -/
theorem failure_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P R : ℝ) (hR : 2 ≤ R) (M : ℕ) (ε : ℝ) (Trig : Set Ω) (W : ℕ → Set Ω) (Fail : Set Ω)
    (hTrig : μ.real Trig ≤ 3 * R ^ (-(P + 5)))
    (hW : ∀ k < M, μ.real (W k) ≤ ε) (hMε : (M : ℝ) * ε ≤ R ^ (-(P + 5)))
    (hFail : Fail ⊆ Trig ∪ ⋃ k ∈ Finset.range M, W k) :
    μ.real Fail ≤ R ^ (-P) := by
  have hR0 : 0 < R := by linarith
  have hU := real_biUnion_le μ M W ε hW
  have hle : μ.real Fail ≤ μ.real Trig + μ.real (⋃ k ∈ Finset.range M, W k) :=
    (real_mono'' μ hFail).trans (real_union_le'' μ _ _)
  have e : R ^ (-(P + 5)) = R ^ (-P) * R ^ (-(5 : ℝ)) := by
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  have hz : R ^ (-(5 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hR0.le]
    have h5 : (2 : ℝ) ^ (5 : ℝ) = 32 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have h1 : (2 : ℝ) ^ (5 : ℝ) ≤ R ^ (5 : ℝ) := Real.rpow_le_rpow (by norm_num) hR (by norm_num)
    have h4 : (4 : ℝ) ≤ R ^ (5 : ℝ) := by linarith
    calc (R ^ (5 : ℝ))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
      _ = 1 / 4 := by norm_num
  have hy : 0 ≤ R ^ (-P) := Real.rpow_nonneg hR0.le _
  rw [e] at hTrig hMε
  nlinarith [mul_nonneg hy (sub_nonneg.2 hz)]

/-! ## 4. The finite-horizon step -/

/-- **The large-scale step.**  Let `μ` be the law of the controlled record up to a finite horizon.
For `R ≥ max 2 (C₀+2)` (`M_R = ⌈C₀ R² log R⌉`, `A = 25 (P+9)`): if the trigger event has probability
at most `3 R^{-(P+5)}` (`hTrig`, `ControllerTriggers.controllerTriggers`), the window event `W k` at
the `k`-th visit to `B_R` (Lemma `site`) has probability at most `h_R^{-A}` (`hW`), and the failure
of the two tests of `D(R)` is contained in `Trig ∪ ⋃_{k<M_R} W k` (`hFail`; its deterministic content
is `ordinary_window` and `ParentFastRelaxation.hguar_export`), then the failure has probability at
most `R^{-P}`. -/
theorem parent_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C0 P : ℝ} (hC0 : 0 ≤ C0) (hP : 0 ≤ P) {R : ℝ} (hR : max 2 (C0 + 2) ≤ R)
    (Trig : Set Ω) (W : ℕ → Set Ω) (Fail : Set Ω)
    (hTrig : μ.real Trig ≤ 3 * R ^ (-(P + 5)))
    (hW : ∀ k < ⌈C0 * R ^ 2 * Real.log R⌉₊,
      μ.real (W k) ≤ (hScale R : ℝ) ^ (-(25 * (P + 9))))
    (hFail : Fail ⊆ Trig ∪ ⋃ k ∈ Finset.range ⌈C0 * R ^ 2 * Real.log R⌉₊, W k) :
    μ.real Fail ≤ R ^ (-P) :=
  failure_budget μ P R ((le_max_left _ _).trans hR) _ _ Trig W Fail hTrig hW
    (window_budget hC0 hP hR) hFail

#print axioms ORRW.ParentControllerStep.ordinary_window
#print axioms ORRW.ParentControllerStep.real_biUnion_le
#print axioms ORRW.ParentControllerStep.window_budget
#print axioms ORRW.ParentControllerStep.failure_budget
#print axioms ORRW.ParentControllerStep.parent_step

end ORRW.ParentControllerStep
