import ControllerInductionSupply

/-! Restrict the observed parent policy itself to nested closed child balls. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowTiling
open ORRW.ControllerTriggers

private theorem policyAt_next_entry {A S : Type*} {test : ChildTest A S} {n : ℕ} {z : S}
    (P : ChildPolicy test n z) (p : List A) (r : A) :
    test.enter (test.depart (policyAt P p) r) (policyAt P (p++[r])) := by
  induction P generalizing p with
  | finish entry => simp only [policyAt,List.foldl_append,List.foldl_cons,List.foldl_nil]; exact test.enter_refl _
  | depart entry live next ih =>
    cases p with
    | nil => simpa [policyAt] using policyAt_nil_enter (next r)
    | cons a l => simpa [policyAt] using ih a l

variable {d : ℕ} {I L U : Type*}
local notation "Row" => Rows I L
local notation "State" => St (Cell d) I
local notation "Rec" => CRec (Cell d) I

private abbrev Travels (T : Table (Cell d) I L) (D : Set (Cell d)) :=
  Relation.ReflTransGen (Ext (freshSetup T D))

private theorem travels_eq_inside {T : Table (Cell d) I L} {D : Set (Cell d)} {x y : State}
    (path : Travels T D x y) (hx : x.1 ∈ D) : x = y := by
  rcases path.cases_head with eq | ⟨z,step,_⟩
  · exact eq
  · cases step with
    | tickIn h _ => exact (h hx).elim
    | ctrl _ _ h _ => exact (h hx).elim
    | exitCtrl _ _ h => exact (h (Set.mem_univ _)).elim

private theorem parent_entry_travels {T : Table (Cell d) I L} {D B : Set (Cell d)}
    (sub : D ⊆ B) {fl cp : Rec → Prop} {x y : Rec}
    (h : (childTest (freshSetup T B) fl cp).enter x y) : Travels T D x.1 y.1 := by
  rcases h with rfl | ⟨_,_,_,_,_,path⟩
  · rfl
  · refine Relation.ReflTransGen.mono (fun a b step => ?_) path
    cases step with
    | tickIn outside _ => exact Ext.tickIn (fun hc => outside (sub hc)) (Set.mem_univ _)
    | ctrl _ _ _ h => exact (h (Set.mem_univ _)).elim
    | exitCtrl _ _ h => exact (h (Set.mem_univ _)).elim

/-- If admissible, synchronize the state at entry while retaining the interior history. -/
private noncomputable def alignChild (T : Table (Cell d) I L) (ell : ℕ) (x : Cell d)
    (C : Conc (Cell d)) (s : Rec) (y : State) : Rec :=
  if (controllerChildTest T ell x C).enter s (y,s.2) then (y,s.2) else s

private theorem alignChild_allowed (T : Table (Cell d) I L) (ell : ℕ) (x : Cell d)
    (C : Conc (Cell d)) (s : Rec) (y : State) :
    (controllerChildTest T ell x C).enter s (alignChild T ell x C s y) := by
  unfold alignChild
  split
  · assumption
  · exact ChildTest.enter_refl _ _

private theorem alignChild_spec (T : Table (Cell d) I L) (ell : ℕ) (x : Cell d)
    (C : Conc (Cell d)) (s : Rec) (y : State)
    (path : Travels T (Metric.closedBall x (4*(ell:ℝ))) s.1 y) :
    let z := alignChild T ell x C s y
    z.2 = s.2 ∧ Travels T (Metric.closedBall x (4*(ell:ℝ))) z.1 y ∧
    (¬(controllerChildTest T ell x C).failed z → ¬(controllerChildTest T ell x C).capped z →
      y.1 ∈ Metric.closedBall x (4*(ell:ℝ)) → z.1 = y) := by
  dsimp only
  unfold alignChild
  split
  · exact ⟨rfl,.refl,fun _ _ _ => rfl⟩
  · rename_i no
    refine ⟨rfl,path,?_⟩
    intro hf hc inside
    by_cases here : s.1.1 ∈ Metric.closedBall x (4*(ell:ℝ))
    · exact travels_eq_inside path here
    · exact (no (Or.inr ⟨hf,hc,here,rfl,inside,path⟩)).elim

variable (T : Table (Cell d) I L) {i : I} {R N : ℕ} {c : Cell d} {C : Conc (Cell d)}
    (P : CoverPolicy T i R N c C) (ell : ℕ) (u : U → Cell d) (Cw : Cell d → Conc (Cell d))

noncomputable def nestedPolicyMonitor : ChildMonitor Row Rec U where
  test j := controllerChildTest T ell (u j) (Cw (u j))
  inside j h := (policyAt P h).1.1 ∈ Metric.closedBall (u j) (4*(ell:ℝ))
  enter j h r s := alignChild T ell (u j) (Cw (u j)) s (policyAt P (h++[r])).1
  enter_allowed j h r s := alignChild_allowed T ell (u j) (Cw (u j)) s (policyAt P (h++[r])).1

noncomputable def nestedPolicyInitial (H : ℕ) (j : U) : ℕ × Rec :=
  (H,alignChild T ell (u j) (Cw (u j)) ((0,i,∅),[]) (policyAt P []).1)

/-- The ordered parent departure trace retained inside one closed child ball. -/
noncomputable def nestedPolicyPast (p : List Row) (j : U) : List State :=
  (policyAt P p).2.filter (fun z => z.1 ∈ Metric.closedBall (u j) (4*(ell:ℝ)))

private theorem nestedPolicyPast_snoc (p : List Row) (r : Row) (j : U) :
    nestedPolicyPast T P ell u (p++[r]) j = nestedPolicyPast T P ell u p j ++
      (if (policyAt P p).1.1 ∈ Metric.closedBall (u j) (4*(ell:ℝ)) then [(policyAt P p).1] else []) := by
  unfold nestedPolicyPast
  rw [policyAt_snd_snoc, List.filter_append]
  split <;> simp_all

open private departureRecord from JointChildFailure

/-- Before the physical trace reaches the cap, either a failure has already
been recorded or the monitor agrees with the retained trace. At an interior
departure the entire pending state agrees, including its relative edge marks. -/
private theorem nested_monitor_invariant (j : U)
    (sub : Metric.closedBall (u j) (4*(ell:ℝ)) ⊆ Metric.closedBall c (4*(R:ℝ))) (H : ℕ) :
    ∀ p : List Row, p.length ≤ H → ¬cpConc (Cw (u j)) (nestedPolicyPast T P ell u p j) →
    let D := Metric.closedBall (u j) (4*(ell:ℝ))
    let M := nestedPolicyMonitor T P ell u Cw
    let q := childRead M [] (nestedPolicyInitial T P ell u Cw H) p j
    (M.test j).failed q.2 ∨
      H ≤ q.1+p.length ∧ q.2.2 = nestedPolicyPast T P ell u p j ∧
      Travels T D q.2.1 (policyAt P p).1 ∧ ((policyAt P p).1.1 ∈ D → q.2.1 = (policyAt P p).1) := by
  intro p
  let M := nestedPolicyMonitor T P ell u Cw
  let initial := nestedPolicyInitial T P ell u Cw H
  let D := Metric.closedBall (u j) (4*(ell:ℝ))
  induction p using List.reverseRecOn with
  | nil =>
    intro _ nc
    change (M.test j).failed (initial j).2 ∨ _
    by_cases fail : (M.test j).failed (initial j).2
    · exact Or.inl fail
    · have path := parent_entry_travels sub (policyAt_nil_enter P)
      have spec := alignChild_spec T ell (u j) (Cw (u j)) ((0,i,∅),[]) (policyAt P []).1 path
      have past : nestedPolicyPast T P ell u [] j = [] := by
        unfold nestedPolicyPast
        rw [policyAt_nil_snd]
        rfl
      refine Or.inr ⟨le_refl _,spec.1.trans past.symm,spec.2.1,spec.2.2 fail ?_⟩
      change ¬cpConc _ _
      rwa [spec.1,← past]
  | append_singleton p r ih =>
    intro fit nc
    let before := childRead M [] initial p
    let q := before j
    have ps := nestedPolicyPast_snoc T P ell u p r j
    have old : ¬cpConc (Cw (u j)) (nestedPolicyPast T P ell u p j) := by
      intro capped
      apply nc
      rw [ps]
      unfold cpConc at *
      simpa only [List.filter_append,List.length_append] using Nat.le_add_right_of_le capped
    have len : (p++[r]).length = p.length+1 := by simp
    have len' : p.length < H := by omega
    have eq : childRead M [] initial (p++[r]) j = childRecordUpdate M p before r j := by
      rw [childRead_append]
      simp [childRead,List.foldl, before]
    change (M.test j).failed (childRead M [] initial (p++[r]) j).2 ∨ _
    rcases ih len'.le old with fail | ⟨qb,hpast,path,inside⟩
    · exact Or.inl (by simpa only [childRead_append] using
        childRead_failed M ([]++p) before [r] j fail)
    · change q.2.2 = _ at hpast
      change H ≤ q.1 + p.length at qb
      have bpos : 0 < q.1 := by omega
      by_cases fail : (M.test j).failed q.2
      · exact Or.inl (by simpa only [childRead_append] using
          childRead_failed M ([]++p) before [r] j fail)
      have cap : ¬(M.test j).capped q.2 := by change ¬cpConc _ q.2.2; rwa [hpast]
      have nextPath := parent_entry_travels sub (policyAt_next_entry P p r)
      let after := departureRecord M p j q r
      have data : H ≤ after.1+(p++[r]).length ∧ after.2.2 = nestedPolicyPast T P ell u (p++[r]) j ∧
          Travels T D after.2.1 (policyAt P (p++[r])).1 := by
        by_cases hit : (policyAt P p).1.1 ∈ D
        · have live : childLive M p j q := ⟨hit,bpos,fail,cap⟩
          have dq : after = (q.1-1,cdepart T q.2 r) := by simp [after,departureRecord,live]; rfl
          rw [dq]
          have syn := inside hit
          change q.2.1 = _ at syn
          refine ⟨by dsimp only; omega, ?_, ?_⟩
          · rw [ps, if_pos hit]
            exact congrArg₂ (· ++ ·) hpast (congrArg (fun z => [z]) syn)
          · change Travels T D (tick T r q.2.1) _
            rw [syn]
            exact nextPath
        · have inactive : ¬childLive M p j q := fun l => hit l.1
          have dq : after = q := by simp [after,departureRecord,inactive]
          rw [dq]
          refine ⟨by omega, ?_, ?_⟩
          · rw [ps,if_neg hit,List.append_nil]; exact hpast
          · exact path.trans ((Relation.ReflTransGen.single
              (Ext.tickIn (M := freshSetup T D) (r := r) hit (Set.mem_univ _))).trans nextPath)
      have spec := alignChild_spec T ell (u j) (Cw (u j)) after.2 (policyAt P (p++[r])).1 data.2.2
      rw [eq]
      by_cases f : (M.test j).failed (childRecordUpdate M p before r j).2
      · exact Or.inl f
      · refine Or.inr ⟨data.1,spec.1.trans data.2.1,spec.2.1,spec.2.2 f ?_⟩
        change ¬cpConc _ _
        rwa [spec.1,data.2.1]

/-- A physical child failure on the ordered interior trace of any observed parent
prefix before its child cap is registered by the common-row monitor. -/
theorem nestedPolicy_failure_recorded (H : ℕ) (p : List Row) (fit : p.length ≤ H) (j : U)
    (sub : Metric.closedBall (u j) (4*(ell:ℝ)) ⊆ Metric.closedBall c (4*(R:ℝ)))
    (fail : flConc (Cw (u j)) (nestedPolicyPast T P ell u p j))
    (live : ¬cpConc (Cw (u j)) (nestedPolicyPast T P ell u p j)) :
    let M := nestedPolicyMonitor T P ell u Cw
    (M.test j).failed (childRead M [] (nestedPolicyInitial T P ell u Cw H) p j).2 := by
  rcases nested_monitor_invariant T P ell u Cw j sub H p fit live with done | ⟨_,past,_,_⟩
  · exact done
  · change flConc _ _ ∧ ¬cpConc _ _
    rw [past]
    exact ⟨fail,live⟩

theorem nestedPolicyInitial_allowed (H : ℕ) (j : U) :
    (controllerChildTest T ell (u j) (Cw (u j))).enter ((0,i,∅),[])
      (nestedPolicyInitial T P ell u Cw H j).2 :=
  alignChild_allowed _ _ _ _ _ _

end ORRW.Theorem11.Coupling
