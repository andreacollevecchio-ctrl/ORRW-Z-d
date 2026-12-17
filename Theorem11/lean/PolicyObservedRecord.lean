/-
  Task 55.  The observed record of a `ChildPolicy`, and the padding of its failure event.

  For a deterministic child policy `A` (a decision tree on proposal rows) we define
  * `policyAt A p`  : the child-record state at which the departure after the prefix `p` is read
                      (after the policy's entry choice; beyond the policy's last departure the ordinary
                      rule `C.depart` continues);
  * `policyLeaf A w`, `policyDepth A w` : the final state and the number of departures of the run on
                      the word `w`;
  and prove, for the restricted-record child test `childTest M fl cp`:
  * `policyAt_snd_eq`    : the recorded trace of `policyAt A p` is the list of the positions
                           `(policyAt A (p.take j)).1`, `j < p.length`, appended to the start trace;
  * `policyAt_step`      : if the ordinary tick from `policyAt A p` lands in the child ball, then
                           `policyAt A (p ++ [r])` is that tick (the controller cannot intervene);
  * `childPolicyFails_iff_record` : `childPolicyFails A w` is the failure test on the record of the
                           prefix of length `policyDepth A w`;
  * `iid_pad_real`       : lifting an event of the first `n` rows to `n + m` rows preserves probability.
-/
import ControllerStepCutoff

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators Classical ENNReal

namespace ORRW.PolicyRecord

open ORRW.ChildRestriction ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Occupation
open ORRW.Theorem11.Coupling

/-! ## 1. Running a policy along a word -/

section Generic

variable {W S : Type*} {C : ChildTest W S}

/-- The state at which the departure after the prefix `p` is read. -/
def policyAt {n : ℕ} {s : S} (A : ChildPolicy C n s) : List W → S :=
  match A with
  | .finish (x := x) _ => fun p => p.foldl C.depart x
  | .depart (x := x) _ _ next => fun p =>
      match p with
      | [] => x
      | r :: p' => policyAt (next r) p'

/-- The final state of the run on the word `w`. -/
def policyLeaf {n : ℕ} {s : S} (A : ChildPolicy C n s) : (Fin n → W) → S :=
  match A with
  | .finish (x := x) _ => fun _ => x
  | .depart _ _ next => fun w => policyLeaf (next (w 0)) (Fin.tail w)

/-- The number of departures of the run on the word `w`. -/
def policyDepth {n : ℕ} {s : S} (A : ChildPolicy C n s) : (Fin n → W) → ℕ :=
  match A with
  | .finish _ => fun _ => 0
  | .depart _ _ next => fun w => policyDepth (next (w 0)) (Fin.tail w) + 1

theorem policyAt_nil_enter {n : ℕ} {s : S} (A : ChildPolicy C n s) :
    C.enter s (policyAt A []) := by
  cases A with
  | finish entry => simpa [policyAt] using entry
  | depart entry _ _ => simpa [policyAt] using entry

theorem childPolicyFails_iff_leaf {n : ℕ} {s : S} (A : ChildPolicy C n s) :
    ∀ w : Fin n → W, childPolicyFails A w ↔ C.failed (policyLeaf A w) := by
  induction A with
  | finish _ =>
    intro w
    simp [childPolicyFails, policyLeaf]
  | depart _ _ next ih =>
    intro w
    simpa [childPolicyFails, policyLeaf] using ih (w 0) (Fin.tail w)

theorem policyDepth_le {n : ℕ} {s : S} (A : ChildPolicy C n s) :
    ∀ w : Fin n → W, policyDepth A w ≤ n := by
  induction A with
  | finish _ =>
    intro w
    simp [policyDepth]
  | depart _ _ next ih =>
    intro w
    simpa [policyDepth] using ih (w 0) (Fin.tail w)

theorem policyLeaf_eq {n : ℕ} {s : S} (A : ChildPolicy C n s) :
    ∀ w : Fin n → W,
      policyLeaf A w = policyAt A ((List.ofFn w).take (policyDepth A w)) := by
  induction A with
  | finish _ =>
    intro w
    simp [policyLeaf, policyAt, policyDepth]
  | depart _ _ next ih =>
    intro w
    simpa [policyLeaf, policyAt, policyDepth, List.ofFn_succ, Fin.tail] using ih (w 0) (Fin.tail w)

end Generic

/-! ## 2. The record of the restricted-walk child test -/

section Record

variable {G I L Ξ : Type*} [AddCommGroup G] (M : Setup G I L Ξ) (fl cp : CRec G I → Prop)

theorem enter_snd {x y : CRec G I} (h : (childTest M fl cp).enter x y) : y.2 = x.2 := by
  have h' : center M fl cp x y := h
  rcases h' with rfl | ⟨_, _, _, h2, _⟩
  · rfl
  · exact h2

theorem policyAt_nil_snd {n : ℕ} {s : CRec G I} (A : ChildPolicy (childTest M fl cp) n s) :
    (policyAt A []).2 = s.2 :=
  enter_snd M fl cp (policyAt_nil_enter A)

/-- One more row appends the current position to the record. -/
theorem policyAt_snd_snoc {n : ℕ} {s : CRec G I} (A : ChildPolicy (childTest M fl cp) n s) :
    ∀ (p : List (Rows I L)) (r : Rows I L),
      (policyAt A (p ++ [r])).2 = (policyAt A p).2 ++ [(policyAt A p).1] := by
  induction A with
  | finish _ =>
    intro p r
    simp only [policyAt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  | @depart _ _ x entry live next ih =>
    intro p r
    cases p with
    | nil =>
      have e1 : policyAt (ChildPolicy.depart entry live next) ([] ++ [r]) =
          policyAt (next r) [] := by simp [policyAt]
      have e2 : policyAt (ChildPolicy.depart entry live next) [] = x := by simp [policyAt]
      rw [e1, e2]
      exact policyAt_nil_snd M fl cp (next r)
    | cons r' p' =>
      simpa [policyAt] using ih r' p' r

/-- The record of `policyAt A p` lists the positions at the departures `p.take j`. -/
theorem policyAt_snd_eq {n : ℕ} {s : CRec G I} (A : ChildPolicy (childTest M fl cp) n s)
    (p : List (Rows I L)) :
    (policyAt A p).2 = s.2 ++ (List.range p.length).map (fun j => (policyAt A (p.take j)).1) := by
  induction p using List.reverseRecOn with
  | nil => simpa using policyAt_nil_snd M fl cp A
  | append_singleton p r ih =>
    rw [policyAt_snd_snoc M fl cp A p r, ih]
    have e1 : (List.range p.length).map (fun j => (policyAt A ((p ++ [r]).take j)).1) =
        (List.range p.length).map (fun j => (policyAt A (p.take j)).1) := by
      apply List.map_congr_left
      intro j hj
      have hj' : j ≤ p.length := (List.mem_range.mp hj).le
      rw [List.take_append_of_le_length hj']
    have e2 : (policyAt A ((p ++ [r]).take p.length)).1 = (policyAt A p).1 := by
      rw [List.take_left]
    simp only [List.length_append, List.length_singleton, List.range_succ, List.map_append, e1,
      List.map_singleton, e2, List.append_assoc]

/-- **The controller cannot intervene while the walk stays in the child ball.** -/
theorem policyAt_step {n : ℕ} {s : CRec G I} (A : ChildPolicy (childTest M fl cp) n s) :
    ∀ (p : List (Rows I L)) (r : Rows I L),
      (tick M.T r (policyAt A p).1).1 ∈ M.child →
        (policyAt A (p ++ [r])).1 = tick M.T r (policyAt A p).1 := by
  induction A with
  | finish _ =>
    intro p r _
    simp only [policyAt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  | @depart _ _ x entry live next ih =>
    intro p r hmem
    cases p with
    | nil =>
      have e1 : policyAt (ChildPolicy.depart entry live next) ([] ++ [r]) =
          policyAt (next r) [] := by simp [policyAt]
      have e2 : policyAt (ChildPolicy.depart entry live next) [] = x := by simp [policyAt]
      rw [e2] at hmem
      rw [e1, e2]
      have en : center M fl cp (cdepart M.T x r) (policyAt (next r) []) := policyAt_nil_enter (next r)
      rcases en with eq | ⟨_, _, hout, _, _, _⟩
      · have hfst : (policyAt (next r) []).1 = (cdepart M.T x r).1 := congrArg Prod.fst eq
        exact hfst
      · exact (hout hmem).elim
    | cons r' p' =>
      simp only [policyAt] at hmem
      simpa [policyAt] using ih r' p' r hmem

/-- Failure of the policy is the failure test on the record of its run. -/
theorem childPolicyFails_iff_record (F : List (St G I) → Prop) {n : ℕ} {s : CRec G I}
    (A : ChildPolicy (childTest M (fun x => F x.2) cp) n s) (w : Fin n → Rows I L) :
    childPolicyFails A w ↔
      F (s.2 ++ (List.range (policyDepth A w)).map
        (fun j => (policyAt A (((List.ofFn w).take (policyDepth A w)).take j)).1)) := by
  rw [childPolicyFails_iff_leaf A w, policyLeaf_eq A w]
  have := policyAt_snd_eq M (fun x => F x.2) cp A
    (((List.ofFn w).take (policyDepth A w)))
  have len : ((List.ofFn w).take (policyDepth A w)).length = policyDepth A w := by
    rw [List.length_take, List.length_ofFn]
    exact min_eq_left (policyDepth_le A w)
  rw [len] at this
  change F (policyAt A ((List.ofFn w).take (policyDepth A w))).2 ↔ _
  rw [this]

end Record

/-! ## 3. Padding the proposal word -/

section Padding

variable {A : Type*}

/-- Restriction of a longer word to its first `n` rows. -/
def padRestrict (n m : ℕ) (w : Fin (n + m) → A) : Fin n → A :=
  fun i => w (Fin.castLE (Nat.le_add_right n m) i)

theorem ofFn_padRestrict (n m : ℕ) (w : Fin (n + m) → A) :
    List.ofFn (padRestrict n m w) = (List.ofFn w).take n := by
  apply List.ext_getElem
  · simp [min_eq_left (Nat.le_add_right n m)]
  · intro i hi hi'
    simp [padRestrict, List.getElem_take, List.getElem_ofFn, Fin.castLE]

/-- **The lift of an event of the first `n` rows to `n + m` rows has the same probability.** -/
theorem iid_pad_real [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure A) [IsProbabilityMeasure P] (n m : ℕ) (E : Set (Fin n → A)) :
    (iid P (n + m)).real {w | padRestrict n m w ∈ E} = (iid P n).real E := by
  have mp := selectRows P (⟨Fin.castLE (Nat.le_add_right n m),
    Fin.castLE_injective (Nat.le_add_right n m)⟩ : Fin n ↪ Fin (n + m))
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  have pre := mp.measure_preimage hE.nullMeasurableSet
  have eq : {w : Fin (n + m) → A | padRestrict n m w ∈ E} =
      (fun (w : Fin (n + m) → A) j => w (Fin.castLE (Nat.le_add_right n m) j)) ⁻¹' E := rfl
  simp only [measureReal_def, eq]
  exact congrArg ENNReal.toReal pre

end Padding

#print axioms childPolicyFails_iff_leaf
#print axioms policyAt_snd_eq
#print axioms policyAt_step
#print axioms childPolicyFails_iff_record
#print axioms iid_pad_real
end ORRW.PolicyRecord
