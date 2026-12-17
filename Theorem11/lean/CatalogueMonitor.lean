import CatalogueValidBand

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

local notation "H" => N+1+(hScale (R:ℝ)+1)
local notation "State" => St (Cell d) I

/-- Every prefix of a filtered list comes from a prefix of the original list. -/
theorem filtered_cut {X : Type*} (p : X → Bool) (l : List X) (k : ℕ)
    (le : k ≤ (l.filter p).length) :
    ∃ n ≤ l.length, (l.take n).filter p = (l.filter p).take k := by
  induction l generalizing k with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨0,Nat.zero_le _,by simp⟩
    | succ k =>
      by_cases h : p x
      · simp [h] at le
        obtain ⟨n,hn,eq⟩ := ih k le
        exact ⟨n+1,by simp [hn],by simp [h,eq]⟩
      · simp [h] at le
        obtain ⟨n,hn,eq⟩ := ih (k+1) le
        exact ⟨n+1,by simp [hn],by simp [h,eq]⟩

noncomputable def monitor (U : Finset (Cell d)) (ell : ℕ) (w : Word) :
    ORRW.ControllerTriggers.Record U where
  failedNow := fun t j =>
    let V := f.tests ell j.val
    let past := childTrace (Metric.closedBall j.val (4*(ell:ℝ))) (through P w t)
    BeforeCapFail (flConc V) (cpConc V) past
  visits := fun t j => absoluteCell P w t ∈ Metric.ball j.val ell

theorem monitor_visits (U : Finset (Cell d)) (ell : ℕ) (w : Word) (t : ℕ) (j : U) :
    (f.monitor P U ell w).visitsThrough t j =
      ((childTrace (Metric.closedBall j.val (4*(ell:ℝ))) (through P w t)).filter
        (fun z => z.1 ∈ Metric.ball j.val ell)).length := by
  have eq : (childTrace (Metric.closedBall j.val (4*(ell:ℝ))) (through P w t)).filter
      (fun z => z.1 ∈ Metric.ball j.val ell) =
      (through P w t).filter (fun z => z.1 ∈ Metric.ball j.val ell) := by
    unfold childTrace
    rw [List.filter_filter]
    apply congrArg (fun q => List.filter q (through P w t))
    funext z
    by_cases h : z.1 ∈ Metric.ball j.val ell
    · have near : z.1 ∈ Metric.closedBall j.val (4*(ell:ℝ)) := by
        rw [Metric.mem_ball] at h
        rw [Metric.mem_closedBall]
        linarith [Nat.cast_nonneg (α:=ℝ) ell]
      simp [h,near]
    · simp [h]
  rw [eq]
  unfold through stoppedRec
  rw [length_filter_map_range _ (fun z : State => z.1 ∈ Metric.ball j.val ell)]
  apply congrArg Finset.card
  ext n
  rw [Finset.mem_filter,Finset.mem_filter]
  apply and_congr_right
  intro hn
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  rw [List.take_take,min_eq_left le]
  rfl

theorem monitor_flag (U : Finset (Cell d)) (ell : ℕ) (w : Word) (j : U) (h : f.Flag P ell w j.val) :
    (f.monitor P U ell w).flagged (visitCap f.Cv ell / 2) (endpoint P w) j := by
  rcases h with fail|spent
  · exact Or.inl ⟨_,le_rfl,fail⟩
  · right
    rw [monitor_visits]
    exact spent

theorem paid_failure (U : Finset (Cell d)) (ell k : ℕ) (w : Word) (t : ℕ) (le : t ≤ endpoint P w)
    (fail : FailureTuple (fun j : U => j.val) ell k (f.monitor P U ell w) t) :
    w ∈ parentSeparatedFailures T P ell (f.tests ell) U (H) k := by
  obtain ⟨u,inj,apart,all⟩ := fail
  refine ⟨u,inj,apart,?_⟩
  intro j
  obtain ⟨b,hb,q,hq,bad,cap⟩ := all j
  let D := Metric.closedBall (u j).val (4*(ell:ℝ))
  let recd := through P w b
  obtain ⟨n,hn,eq⟩ := filtered_cut (fun z : State => decide (z.1 ∈ D)) recd q hq
  have eb : endpoint P w ≤ N+1 := policyDepth_le P _
  change n ≤ (through P w b).length at hn
  rw [through_length] at hn
  have bound : n ≤ (H) := by omega
  refine ⟨n,bound,?_⟩
  have key : (policyAt P ((List.ofFn w).take n)).2 = recd.take n := by
    rw [policyAt_snd_eq (freshSetup T _) _ _ P]
    simp only [List.nil_append,List.length_take,List.length_ofFn,min_eq_left bound]
    unfold recd through stoppedRec
    rw [← List.map_take,List.take_range,min_eq_left hn]
    apply List.map_congr_left
    intro z hz
    have h := List.mem_range.mp hz
    rw [List.take_take,List.take_take,min_eq_left (by omega : z ≤ n),min_eq_left (by omega : z ≤ b)]
  change flConc (f.tests ell (u j).val) (childTrace D (policyAt P ((List.ofFn w).take n)).2) ∧
    ¬cpConc (f.tests ell (u j).val) (childTrace D (policyAt P ((List.ofFn w).take n)).2)
  rw [key]
  change childTrace D (recd.take n) = (childTrace D recd).take q at eq
  rw [eq]
  exact ⟨bad,cap q le_rfl⟩

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

