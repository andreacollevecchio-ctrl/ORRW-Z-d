import ProposalSpliceStep

/-! # Retry estimates for a longer search window

The deterministic schedule permits any window length satisfying the displayed budget.
For the concrete length ⌈m^0.04⌉ the schedule fits even below half the discrepancy threshold.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

universe u

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

theorem retryErrorBudgetLongHalf (J : ℝ) (J0 : 0≤J) (h : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      2*J*((⌈(m:ℝ)^(0.04:ℝ)⌉₊:ℝ)+h+1)*(1+(⌈(m:ℝ)^(0.003:ℝ)⌉₊:ℝ))<
          (m:ℝ)^(0.05:ℝ) / 2 := by
  have big := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.007)).comp tendsto_natCast_atTop_atTop
  filter_upwards [big.eventually_gt_atTop (12*J*((h:ℝ)+3)),eventually_ge_atTop 1] with m large hm
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have m1 : (1:ℝ)≤m := by exact_mod_cast hm
  let x := (m:ℝ)^(0.04:ℝ)
  let y := (m:ℝ)^(0.003:ℝ)
  have x1 : 1≤x := Real.one_le_rpow m1 (by norm_num)
  have y1 : 1≤y := Real.one_le_rpow m1 (by norm_num)
  have ceilx := (Nat.ceil_lt_add_one (show 0≤x by linarith)).le
  have ceily := (Nat.ceil_lt_add_one (show 0≤y by linarith)).le
  have xBound : ((⌈x⌉₊:ℕ):ℝ)+h+1≤((h:ℝ)+3)*x := by
    nlinarith only [ceilx,x1,mul_nonneg (Nat.cast_nonneg h) (sub_nonneg.mpr x1)]
  have yBound : 1+((⌈y⌉₊:ℕ):ℝ)≤3*y := by linarith only [ceily,y1]
  have pow : 12*J*((h:ℝ)+3)<(m:ℝ)^(0.007:ℝ) := large
  calc
    _ ≤ (2*J*(((h:ℝ)+3)*x))*(3*y) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left xBound (by positivity)
      · exact yBound
      · positivity
      · positivity
    _ = (6*J*((h:ℝ)+3))*(x*y) := by ring
    _ < ((m:ℝ)^(0.007:ℝ)/2)*(x*y) :=
      mul_lt_mul_of_pos_right (by linarith only [pow]) (mul_pos (zero_lt_one.trans_le x1) (zero_lt_one.trans_le y1))
    _ = ((m:ℝ)^(0.007:ℝ)*(x*y))/2 := by ring
    _ = _ := by dsimp [x,y]; rw [← Real.rpow_add mp,← Real.rpow_add mp]; norm_num

theorem retryErrorBudgetLong (J : ℝ) (J0 : 0≤J) (h : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      2*J*((⌈(m:ℝ)^(0.04:ℝ)⌉₊:ℝ)+h+1)*(1+(⌈(m:ℝ)^(0.003:ℝ)⌉₊:ℝ))<
          (m:ℝ)^(0.05:ℝ) := by
  filter_upwards [retryErrorBudgetLongHalf J J0 h] with m hm
  exact lt_of_lt_of_le hm (by have := Real.rpow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (0.05 : ℝ); linarith)

set_option maxHeartbeats 1000000 in
/-- `retry_uniform` for windows of length `S`: the threshold depends only on `J`, `L₀`; the budget on `S`
is a hypothesis. -/
theorem retry_uniform_long_threshold (J : ℝ) (J0 : 0 ≤ J) (L₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      ∀ (d : ℕ) (A : Type u) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        (M : ℕ) (μ : Measure (Fin M → A)) [IsProbabilityMeasure μ]
        (Z : (Fin M → A) → ℕ → Cell d)
        (ready : (Fin M → A) → ℕ → Prop) (failure : (Fin M → A) → ℕ → ℕ → Prop)
        (kill : (Fin M → A) → ℕ) (_kStop : ProposalStoppingRule kill)
        (_killBound : ∀ w, kill w ≤ M)
        (_readyKnown : ∀ t w v, (∀ i : Fin M, i.val < t → w i = v i) → (ready w t ↔ ready v t))
        (_failKnown : ∀ s t w v, (∀ i : Fin M, i.val < t → w i = v i) →
          (failure w s t ↔ failure v s t))
        (premise : Set (Fin M → A))
        (_same : ∀ w, Z w 0 = 0)
        (_step : ∀ w t, t < kill w → ‖Z w (t + 1) - Z w t‖ ≤ 2 * J)
        (_report : ∀ w a t, a + L₀ < t → Z w t ≠ Z w (a + L₀) → failure w a t)
        (S : ℕ) (threshold : ℝ),
      2 * J * ((S : ℝ) + L₀ + 1) * (1 + (⌈(m : ℝ) ^ (0.003 : ℝ)⌉₊ : ℝ)) < threshold →
      let n := ⌈(m : ℝ) ^ (0.003 : ℝ)⌉₊
      let q := 1 - (m : ℝ) ^ (-0.001 : ℝ)
      (∀ w ∈ premise, ∀ begin, begin + S ≤ kill w → ∃ t, begin ≤ t ∧ t < begin + S ∧ ready w t) →
      (∀ j < n, ∀ w,
        let τ := fun v => retryStartTick (ready v) (failure v) (kill v) j
        let H' := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}
        τ w < kill w → μ H' ≠ 0 →
        (ProbabilityTheory.cond μ H')
          {v | retryFailureTick (failure v) (kill v) (τ v) < kill v} ≤ ENNReal.ofReal q) →
      μ.real (premise ∩ {w | ∃ t ≤ kill w, threshold < ‖Z w t‖}) ≤ (m : ℝ) ^ (-450 : ℝ) := by
  filter_upwards [retryPolynomialFailure, eventually_ge_atTop 1] with m tail hm
  intro d A _ _ _ M μ _ Z ready failure kill kStop killBound readyKnown failKnown premise same step
    report S threshold budget n q windows trial
  let error := {w | ∃ t ≤ kill w, threshold < ‖Z w t‖}
  have sub : premise ∩ error ⊆ {v | retryFailureTick (failure v) (kill v)
      (retryStartTick (ready v) (failure v) (kill v) (n - 1)) < kill v} := by
    intro w hw
    by_contra absent
    have no : kill w ≤ retryFailureTick (failure w) (kill w)
        (retryStartTick (ready w) (failure w) (kill w) (n - 1)) := le_of_not_gt absent
    have few := le_antisymm (retryFailure_bounded (failure w) (kill w) _) no
    obtain ⟨t, ht, h⟩ := hw.2
    have err := retryScheduleError (Z w) (ready w) (failure w) (kill w) S L₀ (n - 1) J J0
      (windows w hw.1) (step w) (report w) few t ht
    rw [same w, sub_zero] at err
    have cast : ((n - 1 : ℕ) : ℝ) + 1 ≤ 1 + (n : ℝ) := by
      have l : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      linarith
    have er := err.trans (mul_le_mul_of_nonneg_left cast (by positivity :
      0 ≤ 2 * J * ((S : ℝ) + L₀ + 1)))
    exact not_le_of_gt h (er.trans budget.le)
  exact (retryJointWindowFailure μ ready failure kill kStop killBound readyKnown failKnown
    m hm premise error trial sub).trans tail

theorem retry_uniform_long (J : ℝ) (J0 : 0 ≤ J) (L₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      ∀ (d : ℕ) (A : Type u) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        (M : ℕ) (μ : Measure (Fin M → A)) [IsProbabilityMeasure μ]
        (Z : (Fin M → A) → ℕ → Cell d)
        (ready : (Fin M → A) → ℕ → Prop) (failure : (Fin M → A) → ℕ → ℕ → Prop)
        (kill : (Fin M → A) → ℕ) (_kStop : ProposalStoppingRule kill)
        (_killBound : ∀ w, kill w ≤ M)
        (_readyKnown : ∀ t w v, (∀ i : Fin M, i.val < t → w i = v i) → (ready w t ↔ ready v t))
        (_failKnown : ∀ s t w v, (∀ i : Fin M, i.val < t → w i = v i) →
          (failure w s t ↔ failure v s t))
        (premise : Set (Fin M → A))
        (_same : ∀ w, Z w 0 = 0)
        (_step : ∀ w t, t < kill w → ‖Z w (t + 1) - Z w t‖ ≤ 2 * J)
        (_report : ∀ w a t, a + L₀ < t → Z w t ≠ Z w (a + L₀) → failure w a t)
        (S : ℕ),
      2 * J * ((S : ℝ) + L₀ + 1) * (1 + (⌈(m : ℝ) ^ (0.003 : ℝ)⌉₊ : ℝ)) < (m : ℝ) ^ (0.05 : ℝ) →
      let n := ⌈(m : ℝ) ^ (0.003 : ℝ)⌉₊
      let q := 1 - (m : ℝ) ^ (-0.001 : ℝ)
      (∀ w ∈ premise, ∀ begin, begin + S ≤ kill w → ∃ t, begin ≤ t ∧ t < begin + S ∧ ready w t) →
      (∀ j < n, ∀ w,
        let τ := fun v => retryStartTick (ready v) (failure v) (kill v) j
        let H' := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}
        τ w < kill w → μ H' ≠ 0 →
        (ProbabilityTheory.cond μ H')
          {v | retryFailureTick (failure v) (kill v) (τ v) < kill v} ≤ ENNReal.ofReal q) →
      μ.real (premise ∩ {w | ∃ t ≤ kill w, (m : ℝ) ^ (0.05 : ℝ) < ‖Z w t‖}) ≤ (m : ℝ) ^ (-450 : ℝ) := by
  filter_upwards [retry_uniform_long_threshold.{u} J J0 L₀] with m result
  intro d A _ _ _ M μ _ Z ready failure kill ks kb rk fk premise same step report S
  exact result d A M μ Z ready failure kill ks kb rk fk premise same step report S _

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms retryErrorBudgetLong
#print axioms retry_uniform_long
end ORRW.Theorem11.Coupling
