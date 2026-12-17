import OuterRingScales
import SelectedControllerStep
import ControllerNestedRecord

open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowTiling
open private policyAt_next_entry from ControllerNestedRecord
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C)
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "Y" => policyPath T i R N c C P

/-- Exterior excursions may have unbounded displacement. Only their last step
is needed to prevent a deep re-entry into a concentric ball. -/
theorem policy_inward (J b : ℝ) (hj : 0 ≤ J) (hb : b ≤ 4*(R:ℝ))
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (w : Word) (n : ℕ) (outside : b < ‖Y w n‖) : b-J < ‖Y w (n+1)‖ := by
  have tickBound (z : St (Cell d) I) (row : Rows I L) (h : b < ‖z.1-c‖) :
      b-J < ‖(tick T row z).1-c‖ := by
    have a := dist_triangle z.1 (tick T row z).1 c
    rw [dist_comm z.1 (tick T row z).1,dist_eq_norm z.1 c,dist_eq_norm (tick T row z).1 c] at a
    linarith only [a,h,step row z]
  let D := Metric.closedBall c (4*(R:ℝ))
  have ext {z y : St (Cell d) I} (h : Relation.ReflTransGen (Ext (freshSetup T D)) z y)
      (hz : b-J < ‖z.1-c‖) : b-J < ‖y.1-c‖ := by
    induction h with
    | refl => exact hz
    | @tail z _ _ link _ =>
      cases link with
      | @tickIn row out _ =>
        apply tickBound
        change z.1 ∉ Metric.closedBall c (4*(R:ℝ)) at out
        rw [Metric.mem_closedBall,dist_eq_norm] at out
        exact hb.trans_lt (lt_of_not_ge out)
      | ctrl _ _ _ h => exact (h (Set.mem_univ _)).elim
      | exitCtrl _ _ h => exact (h (Set.mem_univ _)).elim
  let l := List.ofFn w
  by_cases hn : n < l.length
  · let p := l.take n
    let row := l[n]
    have en := policyAt_next_entry P p row
    have he : l.take (n+1) = p ++ [row] := List.take_succ_eq_append_getElem hn
    change b-J < ‖(policyAt P (l.take (n+1))).1.1-c‖
    rw [he]
    have h := tickBound (policyAt P p).1 row outside
    rcases en with eq | ⟨_,_,_,_,_,path⟩
    · rw [eq]
      exact h
    · exact ext path h
  · have he : Y w (n+1) = Y w n := by
      unfold policyPath
      rw [List.take_of_length_le (show (List.ofFn w).length ≤ n+1 from by change l.length ≤ n+1; omega),
        List.take_of_length_le (show (List.ofFn w).length ≤ n from le_of_not_gt hn)]
    rw [he]
    linarith

/-- Every subsequent real entrance has norm strictly greater than tR−J.
This remains true when the policy omits intermediate exterior ticks. -/
theorem later_entrance_boundary (F : FineData d) (J : ℝ) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (hr : 0 < (R:ℝ)) (hx : 0 < F.sc.ξ) (ht : F.sc.t ≤ 2)
    (small : J ≤ F.sc.ξ*R)
    (rings : ∀ u ∈ F.centres, ‖u‖+F.sc.L*F.sc.r ≤ (F.sc.t-F.sc.ξ)*R)
    (w : Word) (k : ℕ) :
    let reg := excEntry F.centres F.sc.t F.sc.L F.sc.r R
    let rad := (F.sc.t+F.sc.ξ/2)*R
    let s := excStart reg rad Y (clock P F) (k+1) w
    s < clock P F w → F.sc.t*R-J < ‖Y w s‖ := by
  intro reg rad s live
  let e := excEnd reg rad Y (clock P F) k w
  have es : e ≤ s := excEnd_le_start_succ reg rad Y (clock P F) k w
  have out : F.sc.t*R < ‖Y w e‖ := by
    have he : exitQ rad Y (clock P F) w e := excEnd_exit reg rad Y (clock P F) k w
    rcases he with h|h
    · omega
    · unfold rad at h
      linarith only [h,mul_pos hx hr]
  have before (j : ℕ) (ej : e ≤ j) (js : j < s) : Y w j ∉ reg := by
    intro h
    have le : s ≤ j := firstAfter_le (a:=excEnd reg rad Y (clock P F) k)
      (Q:=entryQ reg Y (clock P F)) (w:=w) ej (Or.inl ⟨js.trans live,h⟩)
    omega
  have b4 : F.sc.t*R ≤ 4*(R:ℝ) := by nlinarith
  have aux (j : ℕ) (ej : e ≤ j) (js : j ≤ s) : F.sc.t*R-J < ‖Y w j‖ := by
    induction j,ej using Nat.le_induction with
    | base => linarith
    | succ j ej ih =>
      refine policy_inward P J _ hj b4 step w j ?_
      by_contra! h
      apply before j ej js
      refine ⟨by rwa [Metric.mem_closedBall, dist_zero_right], ?_⟩
      intro u hu
      have d1 := dist_triangle (Y w j) u 0
      rw [dist_zero_right,dist_zero_right] at d1
      linarith only [rings u hu,d1,ih (by omega),small]
  exact aux s es le_rfl

end OuterEntrance
end ORRW.Theorem11.Coupling
