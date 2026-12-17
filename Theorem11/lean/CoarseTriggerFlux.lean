import CoarseTriggerEscape
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
namespace OuterEntrance.Family
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
variable {I L : Type*}
/-- The greedily selected coarse flags have weights at most one and
sum at least b times the square root of the coarse threshold. -/
theorem coarse_trigger_flux_at_rate (hd : 4 ≤ d) :
    ∃ (K : ℕ) (b : ℝ), 1 ≤ K ∧ 0 < b ∧
      ∀ f : Family d, 0 < f.Cv → K ≤ f.g.k₀ →
      ∀ᶠ R : ℕ in atTop,
        ∀ q, RealizedRate q →
        ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
          (P : CoverPolicy T i R N c C) (U : Finset (Cell d))
          (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
          let D := f.test P U none
          let F := D.finalFlags (fun j : U => j.val) w
          D.hit (fun j : U => j.val) w →
          ∀ par : FineEscapeParams,
          Nonempty (Flux F D.ell b D.threshold (f.escapeSupportAt q R c par none F)) := by
  obtain ⟨K,mass,cap,hK,hm,hc,H⟩ := coarse_trigger_tangentNet_at_rate (I:=I) (L:=L) hd
  have pos : 0 < cap := lt_of_lt_of_le one_pos hc
  refine ⟨K,netEscape d mass cap,hK,by unfold netEscape; positivity,?_⟩
  intro f cv large
  filter_upwards [H f cv large] with R good
  intro q realQ T i N c C P U w D F hit par
  have lp : 0 < D.ell := by
    change 0 < ((R/f.g.Q:ℕ):ℝ)
    exact_mod_cast good.1
  obtain ⟨net⟩ := good.2 q realQ T i N c C P U w hit par
  exact flux_of_tangentNet hd lp hc hm.le (hK.trans large)
    (fun j z _ _ h => f.escapeSupportAt_mono q R c par none F j z h) net
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
