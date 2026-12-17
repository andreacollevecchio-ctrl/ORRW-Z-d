import CanonicalDriftHyp
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowTiling
namespace OuterEntrance
variable {d : ℕ} {Ω H Ξ : Type*} {I L : Type*}
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

namespace Family

set_option maxHeartbeats 1500000 in
/-- Uniform over the catalogue, the time horizon, the policy and its word law.
No estimate on the path outside the step-controlled ball is used. -/
theorem canonical_block_input (hd : 4 ≤ d) (f : Family d) (u : DriftChoice f.g)
    (fit : f.DriftFit u.a) (smooth : 1 ≤ f.D) {T : Table (Cell d) I L}
    (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J) :
    ∀ᶠ R : ℕ in atTop, ∀ (i : I) (N : ℕ) (x : Cell d)
      (P : CoverPolicy T i R N x (f.tests R x))
      (μ : Measure (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L)) [IsProbabilityMeasure μ]
      (U : Finset (Cell d)) (cfg : FineData d), cfg ∈ f.catalogue R x U →
        f.BlockInput P μ cfg u.a u.κ u.ε := by
  have hd1 : 1 ≤ d := by omega
  have large : Tendsto (fun R : ℕ => (rScale d R : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun R : ℕ => Nat.le_ceil ((R:ℝ)^eta d))
    exact (tendsto_rpow_atTop (eta_pos hd1)).comp tendsto_natCast_atTop_atTop
  have inc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.016)).comp large
  filter_upwards [large.eventually_ge_atTop 1,large.eventually_ge_atTop J,
    large.eventually_ge_atTop (1/u.ε), inc.eventually_ge_atTop (200/u.a),
    ring_radius_eventually hd1 f.D 1 f.smooth.le one_pos,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop J] with R one jr big grow upper jr'
  rw [one_mul] at upper
  intro i N x P μ prob U cfg mem
  obtain ⟨tag,S,size,rfl⟩ := f.member mem
  intro Ξ _ B cmp m0 par q poles test
  have hyp := calibrated_block_hyp f u fit smooth (x:=x) hj tag S size one jr big grow upper m0 par q
  have stepIn := policyPath_stepIn P (f.candidate R x tag S) (ρJ:=2*R) hj step
    (by linarith only [show J ≤ (R:ℝ) from jr'])
  refine chronological_of_drift hd (policyWord_measurableSet _) μ
    (fun s w => policyHist R w s) B (f.candidate R x tag S) _ _ u.a (histData P _) hyp
    stepIn cmp ?_ poles test
  change 0 ≤ f.g.theta tag - f.g.ξ/2
  linarith [(f.g.range tag).1,f.g.xi_le,f.g.delta_le]

/-- Only the weighted trigger lists remain in this policy interface. -/
def WeightedInputs (f : Family d) (T : Table (Cell d) I L)
    (ν : Measure (Rows I L)) (R Jp den : ℕ) (Cp : ℝ) : Prop :=
  ∀ n, 100*R^2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
    let N := M+R^2
    let μ := iid ν (N+1+(hScale (R:ℝ)+1))
    ∀ P : CoverPolicy T i R N x (f.tests R x), ∀ U : Finset (Cell d),
    f.Enumerates R x U →
    Nonempty (f.TrialInputs P U μ Jp den Cp (Pstar d+1))

theorem policyTrials_of_weighted (hd : 4 ≤ d) (f : Family d) (u : DriftChoice f.g)
    (fit : f.DriftFit u.a) (smooth : 1 ≤ f.D) {T : Table (Cell d) I L}
    (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J) :
    ∀ᶠ R : ℕ in atTop, ∀ (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
      (Jp den : ℕ) (Cp : ℝ), f.WeightedInputs T ν R Jp den Cp →
        f.PolicyTrials T ν R Jp den Cp u.a u.κ u.ε := by
  filter_upwards [f.canonical_block_input hd u fit smooth J hj step] with R blocks
  intro ν _ Jp den Cp weights n hn i x M hm N μ P U enum
  exact ⟨weights n hn i x M hm P U enum,blocks i N x P μ U⟩

end Family
end OuterEntrance
end ORRW.Theorem11.Coupling
