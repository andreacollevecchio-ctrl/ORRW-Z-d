import RecordedScaleComparison
import FreshRetryWindows
import ProposalSpliceStep

/-! Apply the retry estimate and the fresh-window estimate on the unread suffix of a
positive-mass history atom. The cutoff is uniform over the start, marks and horizon. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology
namespace ORRW.RecordedScaleComparison
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays
open ORRW.Theorem11.PathMaximum

universe u
theorem observed_retry_atom_uniform {A : Type u} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} (d : ℕ)
    (J C P : ℝ) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hP : 2*(1000+(d:ℝ)) < P) (L₀ : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ (ν : Measure A) [IsProbabilityMeasure ν],
      let m := j^2
      ∀ (N : ℕ) (τ : (Fin N → A) → ℕ), ProposalStoppingRule τ →
      ∀ (v : Fin N → A) (fit : τ v + m ≤ N),
      let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ v}
      let read := proposalSuffix (A := A) (τ v) m fit
      let μ := iid ν m
      ∀ (Z : (Fin m → A) → ℕ → Cell d) (ready : (Fin m → A) → ℕ → Prop)
        (failure : (Fin m → A) → ℕ → ℕ → Prop) (kill : (Fin m → A) → ℕ),
      ProposalStoppingRule kill → (∀ w, kill w ≤ m) →
      (∀ t w v, (∀ i : Fin m, i.val < t → w i = v i) → (ready w t ↔ ready v t)) →
      (∀ s t w v, (∀ i : Fin m, i.val < t → w i = v i) → (failure w s t ↔ failure v s t)) →
      ∀ (premise : Set (Fin m → A)), (∀ w, Z w 0 = 0) →
      (∀ w t, t < kill w → ‖Z w (t+1) - Z w t‖ ≤ 2*J) →
      (∀ w a t, a+L₀<t → Z w t ≠ Z w (a+L₀) → failure w a t) →
      (∀ w ∈ premise, ∀ b, b + ⌈(m:ℝ)^(0.035:ℝ)⌉₊ ≤ kill w →
        ∃ t, b ≤ t ∧ t < b + ⌈(m:ℝ)^(0.035:ℝ)⌉₊ ∧ ready w t) →
      (∀ k < ⌈(m:ℝ)^(0.003:ℝ)⌉₊, ∀ w,
        let start := fun u => retryStartTick (ready u) (failure u) (kill u) k
        let H := stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}
        start w < kill w → μ H ≠ 0 → (cond μ H)
          {u | retryFailureTick (failure u) (kill u) (start u) < kill u} ≤
          ENNReal.ofReal (1 - (m:ℝ)^(-0.001:ℝ))) →
      ∀ (U : Finset ι) (Bad : ι → Set (Fin m → A)),
      (U.card:ℝ) ≤ C*((m:ℝ)+1)^d →
      (∀ u ∈ U, μ.real (Bad u) ≤ (freshB m:ℝ)^(-P)) →
      ∀ Fail Good : Set (Fin N → A),
      let err := {w | ∃ t ≤ kill w, (m:ℝ)^(0.05:ℝ) < ‖Z w t‖}
      S ∩ (Fail ∩ Good) ⊆ read ⁻¹' ((premise ∩ err) ∪ ⋃ u ∈ U, Bad u) →
      (iid ν N).real (S ∩ (Fail ∩ Good)) ≤ (j:ℝ)^(-200:ℝ) * (iid ν N).real S := by
  have sq : Tendsto (fun j : ℕ => j^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [sq.eventually (retry_uniform.{u} J hJ L₀),
    sq.eventually (fresh_union_cost d C P hC hP),
    eventually_ge_atTop 2] with j retry fresh hj
  intro ν _ m N τ stop v fit S read μ Z ready failure kill ks kb rk fk premise same step report win trial
    U Bad card bad Fail Good err incl
  have r := retry d A m μ Z ready failure kill ks kb rk fk premise same step report win trial
  have f := (fresh_window_failure μ U Bad _ bad).trans
    ((mul_le_mul_of_nonneg_right card (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans fresh)
  apply atom_joint_of_conditional _ _ _ (Set.to_countable S).measurableSet
  intro hS
  let Q := ProbabilityTheory.cond (iid ν N) S
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hS
  let E := (premise ∩ err) ∪ ⋃ u ∈ U, Bad u
  have hle : Q.real (Fail ∩ Good) ≤ Q.real (read ⁻¹' E) := by
    have e := cond_inter_self (Set.to_countable S).measurableSet (Fail ∩ Good) (iid ν N)
    change (Q (Fail ∩ Good)).toReal ≤ _
    rw [← e]
    exact measureReal_mono incl
  have law := fresh_event_conditional ν τ stop v fit hS E (Set.to_countable E).measurableSet
  have hr : Q.real (read ⁻¹' E) = μ.real E := congrArg ENNReal.toReal law
  exact hle.trans (hr.le.trans ((real_union_le''' μ _ _).trans
    ((add_le_add r f).trans (start_rate_le hj))))

theorem observed_retry_atom {A : Type u} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} (ν : Measure A) [IsProbabilityMeasure ν] (d : ℕ)
    (J C P : ℝ) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hP : 2*(1000+(d:ℝ)) < P) (L₀ : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      let m := j^2
      ∀ (N : ℕ) (τ : (Fin N → A) → ℕ), ProposalStoppingRule τ →
      ∀ (v : Fin N → A) (fit : τ v + m ≤ N),
      let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ v}
      let read := proposalSuffix (A := A) (τ v) m fit
      let μ := iid ν m
      ∀ (Z : (Fin m → A) → ℕ → Cell d) (ready : (Fin m → A) → ℕ → Prop)
        (failure : (Fin m → A) → ℕ → ℕ → Prop) (kill : (Fin m → A) → ℕ),
      ProposalStoppingRule kill → (∀ w, kill w ≤ m) →
      (∀ t w v, (∀ i : Fin m, i.val < t → w i = v i) → (ready w t ↔ ready v t)) →
      (∀ s t w v, (∀ i : Fin m, i.val < t → w i = v i) → (failure w s t ↔ failure v s t)) →
      ∀ (premise : Set (Fin m → A)), (∀ w, Z w 0 = 0) →
      (∀ w t, t < kill w → ‖Z w (t+1) - Z w t‖ ≤ 2*J) →
      (∀ w a t, a+L₀<t → Z w t ≠ Z w (a+L₀) → failure w a t) →
      (∀ w ∈ premise, ∀ b, b + ⌈(m:ℝ)^(0.035:ℝ)⌉₊ ≤ kill w →
        ∃ t, b ≤ t ∧ t < b + ⌈(m:ℝ)^(0.035:ℝ)⌉₊ ∧ ready w t) →
      (∀ k < ⌈(m:ℝ)^(0.003:ℝ)⌉₊, ∀ w,
        let start := fun u => retryStartTick (ready u) (failure u) (kill u) k
        let H := stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}
        start w < kill w → μ H ≠ 0 → (cond μ H)
          {u | retryFailureTick (failure u) (kill u) (start u) < kill u} ≤
          ENNReal.ofReal (1 - (m:ℝ)^(-0.001:ℝ))) →
      ∀ (U : Finset ι) (Bad : ι → Set (Fin m → A)),
      (U.card:ℝ) ≤ C*((m:ℝ)+1)^d →
      (∀ u ∈ U, μ.real (Bad u) ≤ (freshB m:ℝ)^(-P)) →
      ∀ Fail Good : Set (Fin N → A),
      let err := {w | ∃ t ≤ kill w, (m:ℝ)^(0.05:ℝ) < ‖Z w t‖}
      S ∩ (Fail ∩ Good) ⊆ read ⁻¹' ((premise ∩ err) ∪ ⋃ u ∈ U, Bad u) →
      (iid ν N).real (S ∩ (Fail ∩ Good)) ≤ (j:ℝ)^(-200:ℝ) * (iid ν N).real S := by
  filter_upwards [observed_retry_atom_uniform (A := A) (ι := ι) d J C P hJ hC hP L₀] with j hj
  exact hj ν

#print axioms observed_retry_atom
end ORRW.RecordedScaleComparison
