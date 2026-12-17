import TangentSchedule
import CatalogueWeightBudget
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace Family
open Tangent
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ} {x : Cell d}
    (f : Family d) (P : CoverPolicy T i R N x (f.tests R x))
    {U : Finset (Cell d)} {n : ℕ} (point : Cell d → Fin n → Cell d)
    (l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2))
local notation "W" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "D" => f.test P U (Prod.fst l)
local notation "E" => f.scale R (Prod.fst l)
local notation "valU" => (fun j : U => (Subtype.val j))
local notation "ptU" => (fun j : U => point (Subtype.val j))

noncomputable def listKill (w : W) :=
  listStop valU ptU (D) l (f.extra P l w) w
theorem kill_before (w : W) :
    f.listKill P point l w ≤ (D).deadline w ∧ (D).deadline w ≤ endpoint P w := by
  have a : f.listKill P point l w ≤ (D).stop valU w := (firstRecordTick_spec ..).1
  exact ⟨a.trans (triggerTick_spec ..).1,(firstRecordTick_spec ..).1⟩

theorem kill_bound (w : W) : f.listKill P point l w ≤ N+1 := by
  obtain ⟨h,g⟩ := f.kill_before P point l w
  exact (h.trans g).trans (policyDepth_le P _)

def pays (w : W) (s : ℕ) : Prop := absoluteCell P w s ∈ Metric.ball x R

theorem pays_count (w : W) (t : ℕ) :
    ((Finset.range (t+1)).filter (f.pays P w)).card =
      ((through P w t).filter (fun z => z.1 ∈ Metric.ball x R)).length := by
  unfold through stoppedRec
  rw [length_filter_map_range _ (fun z : St (Cell d) I => z.1 ∈ Metric.ball x R)]
  apply congrArg Finset.card
  ext j
  rw [Finset.mem_filter,Finset.mem_filter]
  apply and_congr_right
  intro hj
  rw [List.take_take,min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rfl

theorem parent_cap (w : W) :
    ((Finset.range (f.listKill P point l w)).filter (f.pays P w)).card ≤ visitCap f.Cv R := by
  cases h : f.listKill P point l w with
  | zero => simp
  | succ s =>
    rw [pays_count]
    have le := (f.kill_before P point l w).1
    rw [h] at le
    have miss := (firstRecordTick_spec
      (fun t => f.priorBad R x (f.tests R x) l.1 (through P w t)) (endpoint P w)).2.1 s le
    exact le_of_lt (lt_of_not_ge (fun cap => miss (Or.inl cap)))

noncomputable def visitLabel (w : W) (s : ℕ) : Option (Terms l) :=
  if h : ∃ j : Terms l, ((D).record w).visits s (termCentre l j) then some h.choose else none

def listReady (b : f.WeightConstants)
    (supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop) : Prop :=
  Ready valU ptU (f.test P U) supports b.escape l

variable {b : f.WeightConstants} {supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop}

theorem same_visits (ready : f.listReady P point l b supports) (ep : 0 < (E:ℝ))
    (w : W) (s : ℕ) (j : Terms l) :
    f.visitLabel P l w s = some j ↔ ((D).record w).visits s (termCentre l j) := by
  obtain ⟨_,_,F,_,_,_,g,_⟩ := ready
  unfold visitLabel
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · intro e; rw [← e]; exact h.choose_spec
    · intro hj
      exact weightedShort_sameBall (fun a : Terms l => (termCentre l a).val) _ ep g.apart
        (x:=absoluteCell P w s) (y:=absoluteCell P w s)
        (Metric.mem_ball.mp h.choose_spec).le (Metric.mem_ball.mp hj).le
        (by rw [dist_self]; positivity)
  · rename_i h
    exact iff_of_false (by simp) (fun a => h ⟨j,a⟩)

theorem label_known (s : ℕ) (u v : W) (h : sameProposalPrefix u v s) :
    f.visitLabel P l u s = f.visitLabel P l v s := by
  unfold visitLabel
  simp only [test,monitor,absoluteCell,proposalReadPrefix_eq s u v h]

theorem spent_count (ready : f.listReady P point l b supports) (ep : 0 < (E:ℝ))
    (w : W) (t : ℕ) (j : Terms l) :
    weightedBallVisits (f.visitLabel P l w) j (t+1) =
      ((D).record w).visitsThrough t (termCentre l j) := by
  unfold weightedBallVisits ORRW.ControllerTriggers.Record.visitsThrough
  apply congrArg Finset.card
  ext s
  simp only [Finset.mem_filter,f.same_visits P point l ready ep]
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

