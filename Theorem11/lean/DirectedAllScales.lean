import DirectedTagSizes
import DirectedAlignment
import DirectedParent
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}
local notation "Row" => Rows I L

namespace Family
variable (f : Family d)

/-- Uniform estimates at the two local radii of a single parent. -/
structure EntranceInputs [MeasurableSpace L] (T : Table (Cell d) I L)
    (ν : Measure Row) (R : ℕ) (J : ℝ) : Prop where
  hj : 0 ≤ J
  step : ∀ row z, dist (tick T row z).1 z.1 ≤ J
  smaller : ∀ tag, f.scale R tag ≤ R
  inside : ∀ tag, (f.scale R tag:ℝ) ≤ 0.2*R
  sizes : ∀ tag, SearchFit (f.scale R tag) f.Cv J
  flight : ∀ tag, FlightLaw f T ν R (f.scale R tag)

variable [Fintype I] [Fintype L] [Nonempty L] [Fintype F] [MeasurableSpace L]
    [MeasurableSingletonClass L]

theorem entrance_inputs (hd : 1 ≤ d) (cv : 0 < f.Cv)
    {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (hold : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ G.step)
    (Cg : ℝ) (cg : 0 ≤ Cg) :
    ∃ a₀ : ℝ, 1/2 ≤ a₀ ∧ a₀ < 1 ∧ ∀ᶠ R : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a.toReal →
    let ν := tickLaw I L a ha
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤ (horizonForm T ν G.root (4*R^2) u : ℝ) ∧
      (horizonForm T ν G.root (4*R^2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
    f.EntranceInputs T ν R G.step := by
  obtain ⟨a₀,half,lt,flight⟩ := uniform_flight hd f G noLoop hold step Cg cg
  obtain ⟨m,ok⟩ := eventually_atTop.mp (flight.and (search_fit d f.Cv G.step cv G.step_nonneg))
  refine ⟨a₀,half,lt,?_⟩
  filter_upwards [f.entrance_tags hd m] with R big
  intro a ha low ν stages spec
  exact ⟨G.step_nonneg,step,fun tag => (big tag).2.1,fun tag => (big tag).2.2,
    fun tag => (ok _ (big tag).1).2,fun tag =>
      (ok _ (big tag).1).1 R (big tag).2.1 a ha low stages spec⟩
end Family
end OuterEntrance
end ORRW.Theorem11.Coupling
