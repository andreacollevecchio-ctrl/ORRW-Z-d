import TangentActiveSupply
import TangentCrossingChoice
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

open ORRW.ControllerTriggers ORRW.InnerHitContinuation
namespace Family
variable {d : ℕ} {I L F : Type*} [MeasurableSpace L] (f : Family d)


/-- One comparison realization, the active labelled gate coupling, and
both complete radial estimates at every local scale. -/
structure CrossingSupply (q : Cell d → ℝ≥0) (T : Table (Cell d) I L)
    (ν : Measure (Rows I L)) (R : ℕ) (J A : ℝ) (b : f.WeightConstants)
    {Ξ : Type} [MeasurableSpace Ξ] (β : OccupationBrownian d Ξ) : Prop where
  active : f.ActiveGateSupply q T ν R J A β
  exit : ∀ tag, GateExit β (f.scale R tag) A b.C
  inward : ∀ tag, GateInward β (f.scale R tag) A b.c

/-- Any remaining proof for this law need only address the inner hit. -/
theorem lists_of_crossing {q : Cell d → ℝ≥0} {T : Table (Cell d) I L}
    {ν : Measure (Rows I L)} {R : ℕ} {J A : ℝ} {b : f.WeightConstants}
    {par : FineEscapeParams} {Ξ : Type} [MeasurableSpace Ξ] {β : OccupationBrownian d Ξ}
    (supply : f.CrossingSupply q T ν R J A b β)
    (leg : f.ContinuationAt q T ν R b A par β) : f.ListsAt q T ν R b A par :=
  f.lists_of_gate_supply β supply.active.1 ⟨supply.exit,supply.inward,leg⟩

variable [Fintype I] [Fintype L] [Nonempty L] [Fintype F] [MeasurableSingletonClass L]

set_option maxHeartbeats 1800000 in
/-- Uniform in the reinforcement interval and both tags. The prior input
is exactly the earlier-scale policy bound used by the controller. -/
theorem marked_tangent_crossing (hd : 4 ≤ d) {T : Table (Cell d) I L}
    (G : Geometry F T) (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (lat : TableInLattice T f.e) (b : f.WeightConstants)
    (A₀ : ℝ) (prices : CrossingBudget d A₀ b.C b.c) (fit : A₀ ≤ 4*(f.g.Q:ℝ)^2)
    (R0 : ℕ) (Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ (a₁ : ℝ≥0∞) (Rmin : ℕ), 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧ R0 ≤ Rmin ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
    ∀ R ≥ Rmin, let ν := tickLaw I L a ha
    let q := horizonForm T ν G.root (4*R^2)
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    (∀ j ≥ R0, j < R → ChildPolicyBounds T a ha (Pstar d) j (f.tests j)) →
    RealizedRate q →
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
      f.CrossingSupply q T ν R G.step A₀ b β := by
  obtain ⟨a₁,M,half,lt,lo,go⟩ := f.marked_active_gate_comparison (by omega) G noLoop
    holdHalf step lat b.cv A₀ (zero_lt_one.trans_le prices.1) fit R0 Cg hCg
  obtain ⟨N,est⟩ := eventually_atTop.mp (f.crossing_for_all_tags hd prices)
  refine ⟨a₁,max M N,half,lt,lo.trans (le_max_left ..),?_⟩
  intro a ha weak R big ν q prior earlier rate
  obtain ⟨Ξ,ms,β,active⟩ := go a ha weak R ((le_max_left ..).trans big) prior earlier rate
  have pair (t) := est R ((le_max_right ..).trans big) t Ξ ms β
  exact ⟨Ξ,ms,β,active,fun t => (pair t).1,fun t => (pair t).2⟩

end Family
end OuterEntrance
end ORRW.Theorem11.Coupling
