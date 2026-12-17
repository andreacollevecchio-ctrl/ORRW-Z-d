import CatalogueListClock
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)}
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
namespace Family
variable (f : Family d) (P : CoverPolicy T i R N c C)

theorem list_observed {Pt : Type*} {Jp M : ℕ} (U : Finset (Cell d))
    (point : U → Pt → Cell d) (l : f.ListId U Pt Jp M) :
    ProposalStoppingRule (fun w => listStop (fun j : U => j.val) point (f.test P U l.1) l
      (f.extra P l w) w) := by
  apply (f.observed P U l.1).listStop_rule
  intro t u v h
  unfold extra
  cases l.1 with
  | none => exact Iff.rfl
  | some a =>
    let F := f.candidate R c a (slotSet U l.2.1)
    have rule := stoppingRule P F
    change clock P F u ≤ t ↔ clock P F v ≤ t
    constructor
    · intro le
      rw [rule u v (fun j hj => h j (hj.trans_le le))]
      exact le
    · intro le
      rw [rule v u (fun j hj => (h j (hj.trans_le le)).symm)]
      exact le

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

