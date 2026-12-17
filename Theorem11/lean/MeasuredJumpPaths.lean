import ManuscriptMarking
import PredictableProposalInterleaving

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.ManuscriptGeometry
open ORRW.Theorem11.Coupling ORRW.Theorem11.JumpClock ORRW.Theorem11.ProposalArrays
open ORRW.Theorem11.PathMaximum

variable {d : ℕ} {I L : Type*}
local notation "V" => IntCell d × I
local notation "S" => State (Cell d) I
local notation "Row" => Rows I L

/-- Count actual changes of vertex through the first t rows. -/
noncomputable def tally (T : Table (Cell d) I L) (s : S) (ω : ℕ → Row) (t : ℕ) :=
  jumpCount T s (List.ofFn (fun i : Fin t => ω i))

/-- A positive witness that the k-th jump occurred, recording its first tick. -/
def attainedAt (T : Table (Cell d) I L) (s : S) (k : ℕ) (v : V) : Set (ℕ → Row) :=
  {ω | ∃ t, k ≤ tally T s ω t ∧ (∀ j < t, tally T s ω j < k) ∧
    markedStreamVertex T s ω t = liftVertex v}

def follows (T : Table (Cell d) I L) (s : S) (p : List (V)) : Set (ℕ → Row) :=
  {ω | ∀ (k : ℕ) (h : k < p.length), ω ∈ attainedAt T s (k+1) p[k]}

variable (T : Table (Cell d) I L) (s : State (Cell d) I)

theorem measurable_follows [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (p : List (V)) : MeasurableSet (follows T s p) := by
  have test (t : ℕ) (P : ℕ → Cell d × I → Prop) :
      MeasurableSet {ω | P (tally T s ω t) (markedStreamVertex T s ω t)} := by
    let f := fun (ω : ℕ → Row) (j : Fin t) => ω j
    have mf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact mf (Set.to_countable {w : Fin t → Row |
      P (jumpCount T s (List.ofFn w)) (vertex (run T s (List.ofFn w)))}).measurableSet
  simp only [follows, mem_setOf_eq, attainedAt, setOf_forall, setOf_exists, setOf_and]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
    MeasurableSet.iUnion fun t => ?_
  refine (test t (fun n _ => k+1 ≤ n)).inter (MeasurableSet.inter ?_
    (test t (fun _ y => y = liftVertex p[k])))
  exact MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => test j (fun n _ => n < k+1)

theorem attainedAt_zero (v : V) (ω : ℕ → Row) :
    ω ∈ attainedAt T s 0 v ↔ vertex s = liftVertex v := by
  constructor
  · rintro ⟨t,_,h,e⟩
    have eq : t = 0 := Nat.eq_zero_of_not_pos fun hp => (Nat.not_lt_zero _) (h 0 hp)
    subst t
    exact e
  · exact fun h => ⟨0,le_rfl,fun j hj => (Nat.not_lt_zero _ hj).elim,h⟩

theorem attainedAt_tail (v : V) (ω : ℕ → Row) (k m : ℕ)
    (step : k+1 = jump (vertex s) (vertex (tick T (ω 0) s)) + m) :
    ω ∈ attainedAt T s (k+1) v ↔
    (fun j => ω (j+1)) ∈ attainedAt T (tick T (ω 0) s) m v := by
  let y := tick T (ω 0) s
  let η := fun j => ω (j+1)
  have add (t : ℕ) : tally T s ω (t+1) =
      jump (vertex s) (vertex y) + tally T y η t := by
    unfold tally
    rw [List.ofFn_succ, jumpCount]
    rfl
  have atEnd (t : ℕ) : markedStreamVertex T s ω (t+1) = markedStreamVertex T y η t := by
    change vertex (run T s (List.ofFn (fun j : Fin (t+1) => ω j))) = _
    rw [List.ofFn_succ]
    rfl
  change k+1 = jump (vertex s) (vertex y) + m at step
  constructor
  · rintro ⟨_|t,le,prior,out⟩
    · exact (Nat.not_succ_le_zero k le).elim
    rw [add,step] at le
    refine ⟨t,Nat.le_of_add_le_add_left le,fun j hj => ?_,(atEnd t).symm.trans out⟩
    have before := prior (j+1) (Nat.succ_lt_succ hj)
    rw [add,step] at before
    exact Nat.lt_of_add_lt_add_left before
  · rintro ⟨t,le,prior,out⟩
    refine ⟨t+1,?_,?_,(atEnd t).trans out⟩
    · rw [add,step]
      exact Nat.add_le_add_left le _
    · rintro (_|j) hj
      · exact Nat.zero_lt_succ _
      rw [add,step]
      exact Nat.add_lt_add_left (prior j (Nat.lt_of_succ_lt_succ hj)) _

theorem follows_hold (p : List (V)) (ω : ℕ → Row) (stay : tick T (ω 0) s = s) :
    ω ∈ follows T s p ↔ (fun j => ω (j+1)) ∈ follows T s p := by
  have h (k : ℕ) (v : V) := attainedAt_tail T s v ω k (k+1) (by simp [stay,jump])
  simp only [stay] at h
  exact forall_congr' fun k => forall_congr' fun _ => h k _

theorem follows_move (w : V) (p : List (V)) (ω : ℕ → Row)
    (go : vertex s ≠ vertex (tick T (ω 0) s)) :
    ω ∈ follows T s (w::p) ↔ vertex (tick T (ω 0) s) = liftVertex w ∧
      (fun j => ω (j+1)) ∈ follows T (tick T (ω 0) s) p := by
  have h (k : ℕ) (v : V) := attainedAt_tail T s v ω k k (by simp [jump,go,Nat.add_comm])
  constructor
  · intro yes
    refine ⟨(attainedAt_zero T _ w _).mp ((h 0 w).mp (yes 0 (by simp))),?_⟩
    exact fun k hk => (h (k+1) _).mp (yes (k+1) (Nat.succ_lt_succ hk))
  · rintro ⟨eq,rest⟩ (_|k) hk
    · exact (h 0 w).mpr ((attainedAt_zero T _ w _).mpr eq)
    · exact (h (k+1) _).mpr (rest k (Nat.lt_of_succ_lt_succ hk))

/-- On a transient stream every positive level of the count is attained.
Otherwise all sufficiently late inverse times default to zero. -/
theorem follows_iff_jumps (v : Cell d × I) (M : Marks (Cell d) I) (ω : ℕ → Row)
    (tr : ∀ z, {m | markedJumpVertex T v M ω m = z}.Finite) (p : List (V)) :
    ω ∈ follows T (v.1,v.2,M) p ↔ ∀ (k : ℕ) (h : k < p.length),
      markedJumpVertex T v M ω (k+1) = liftVertex p[k] := by
  let z : S := (v.1,v.2,M)
  let A := fun m : ℕ => {t | (m:ℝ) ≤ tally T z ω t}
  have att (m : ℕ) : (A m).Nonempty := by
    by_contra empty
    obtain ⟨b,hb⟩ := (tr v).bddAbove
    have late : A (b+m+1) = ∅ := by
      apply Set.eq_empty_of_forall_not_mem
      intro t ht
      have bound : (m:ℝ) ≤ (↑(b+m+1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ b+m+1 by omega)
      exact empty ⟨t,bound.trans ht⟩
    have same : markedJumpVertex T v M ω (b+m+1) = v := by
      change markedStreamVertex T z ω (sInf (A (b+m+1))) = v
      rw [late,Nat.sInf_empty]
      rfl
    have := hb (show b+m+1 ∈ {m | markedJumpVertex T v M ω m = v} from same)
    omega
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  change ω ∈ attainedAt T z (k+1) p[k] ↔
    markedStreamVertex T z ω (sInf (A (k+1))) = liftVertex p[k]
  have iff (t : ℕ) : t ∈ A (k+1) ↔ k+1 ≤ tally T z ω t := by
    change ((↑(k+1 : ℕ) : ℝ) ≤ _) ↔ _
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨t,le,prior,e⟩
    have ht : sInf (A (k+1)) = t := le_antisymm (Nat.sInf_le ((iff t).mpr le))
      (le_of_not_gt fun lt => (not_le_of_gt (prior _ lt)) ((iff _).mp (Nat.sInf_mem (att _))))
    rwa [ht]
  · exact fun e => ⟨_,(iff _).mp (Nat.sInf_mem (att _)),fun j hj =>
      lt_of_not_ge fun le => (not_le_of_gt hj) (Nat.sInf_le ((iff j).mpr le)),e⟩

end ORRW.ManuscriptGeometry
