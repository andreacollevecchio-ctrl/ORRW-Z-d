import ManuscriptCoarseOnlyReduction
import CoarseManuscriptReduction
import CoarseHitProbability

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance JumpClock
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Fix the coarse factor to one half on the same family on which the
fine continuation is proved. The fine clearance is chosen only after
the mesh and visit budget, at the returned threshold. -/
theorem CoarseOnlyReduction.finish {T : Table (Cell d) I L}
    (G : Geometry F T) (hd : 4 ≤ d) (lat : LatticeTable T)
    (rate : PositiveRateTable T) {P : Prop}
    (red : CoarseOnlyReduction G (Family.crossingScalars d hd) P) : P := by
  obtain ⟨_,_,W,inv,_,_,_,_,choose⟩ := red
  obtain ⟨g,_,_,_,_,_,selectFam⟩ := choose (1/2) (by norm_num) 2
  obtain ⟨f,_,coord,_,_,_,b,c₀,_,_,_,_,price,R0,_,D,_,params⟩ :=
    selectFam (max 153600 (Family.spendFloor g)) 1 le_rfl
  obtain ⟨par,_,_,_,result⟩ := params D 1 le_rfl
  exact result (Family.coarse_in_selected_coordinates G hd lat rate W inv f coord R0 b c₀ price par)

/-- The child estimates, including their dependence on the Green constant,
are now available in the coordinates selected by the controller. -/
theorem selected_child [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (lat : LatticeTable T) (connected : LatticeConnected T)
    (rv : PeriodicReversal T) (rate : PositiveRateTable T) : SelectedChild T G.root :=
  CoarseOnlyReduction.finish G hd lat rate
    (reduce_to_coarse_only G hd lat connected rv rate id)

end ORRW.Theorem11.Coupling
