import FineActualTransfer
import FirstReturnReduction
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

namespace Family
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (f : Family d)

omit [Nonempty L] in
theorem fine_at_paired {T : Table (Cell d) I L} {ν : Measure (Rows I L)}
    {R : ℕ} {rateQ : Cell d → ℝ≥0} {Ξ : Type} [MeasurableSpace Ξ]
    {β : OccupationBrownian d Ξ} (hd : 4 ≤ d) (b : f.WeightConstants)
    (A₀ : ℝ) (par : FineEscapeParams) (fit : ReturnFit f.g par R (rScale d R))
    (reward : b.c₀ ≤ 1/50) (factor : ∀ t, b.factor (some t) = returnFactor d f.g.δ)
    (rate : β.rate = rateQ) (motion : f.PairedMotion T ν R β) :
    f.FineFirstAt rateQ T ν R b A₀ par β := by
  intro n point _ m _ i x M _ N P U _ supports l fine ok tm
  obtain ⟨tag,eq⟩ := Option.ne_none_iff_exists'.mp fine
  exact f.fine_actual_transfer P point l A₀ b tm ν β par tag hd eq fit reward
    (factor tag) rate motion ok

set_option maxHeartbeats 1700000 in
/-- The exact fine obligation in FirstReturnReduction. The quantitative
clearance threshold precedes the choice of the flux parameters. -/
theorem fine_first_continuation (hd : 4 ≤ d) :
    ∃ Dmin : ℝ, 500 ≤ Dmin ∧ ∀ par : FineEscapeParams, Dmin ≤ par.D₁ → 1 ≤ par.T₁ →
    ∀ {T : Table (Cell d) I L} (G : Geometry F T),
    (∀ i l, T i l ≠ some (0,i)) →
    (∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none}) →
    (∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step) →
    TableInLattice T f.e → 0 < f.Cv →
    ∀ (R0 : ℕ) (b : f.WeightConstants) (A₀ : ℝ),
    b.c₀ ≤ 1/50 → (∀ t, b.factor (some t) = returnFactor d f.g.δ) →
      f.FineFirstContinuation T G.root R0 b A₀ G.step par := by
  obtain ⟨D,lo,fit⟩ := return_fit hd f.g
  refine ⟨D,lo,?_⟩
  intro par far wait T G nl half step lat cv R0 b A₀ reward factor C cp
  obtain ⟨v,lt,pair⟩ := f.paired_motion (by omega) G nl half step lat cv R0 C cp.le
  obtain ⟨M,go⟩ := eventually_atTop.mp ((fit par far wait).and pair)
  refine ⟨v,M,lt,?_⟩
  intro a ha _ near ν R big q prior earlier _ _ Ξ ms β supply
  obtain ⟨data,run⟩ := go R big
  exact f.fine_at_paired hd b A₀ par data reward factor supply.1
    (run a ha near prior earlier Ξ ms β supply.2.1)

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
