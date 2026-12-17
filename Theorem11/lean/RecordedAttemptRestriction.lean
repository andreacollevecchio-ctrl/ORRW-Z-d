import RecordedAttemptAgreement
import ChildControllerRestriction

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
variable {G I L : Type*} [AddCommGroup G]

/-- Keep precisely the marks whose two endpoints, in absolute coordinates, belong to D. -/
def internalEdge (D : Set G) (g : G) (e : Sym2 (G × I)) : Prop :=
  ∀ v ∈ e, g + v.1 ∈ D

noncomputable def internalMarks (D : Set G) (g : G) (H : Marks G I) : Marks G I :=
  H.filter (internalEdge D g)

noncomputable def internalState (D : Set G) (s : G × I × Marks G I) :=
  (s.1, s.2.1, internalMarks D s.1 s.2.2)

private theorem internal_shift (D : Set G) (g u : G) (H : Marks G I) :
    internalMarks D (g+u) (transportedMarks u H) =
    transportedMarks u (internalMarks D g H) := by
  ext e
  simp only [transportedMarks, internalMarks, Finset.mem_filter,
    ORRW.ChildRestriction.mem_image_shift]
  apply and_congr_right
  intro _
  constructor
  · intro inside v hv
    obtain ⟨p, hp, rfl⟩ := Sym2.mem_map.mp hv
    simpa [add_assoc,add_left_comm,add_comm] using inside p hp
  · intro inside p hp
    have h := inside (p.1+u,p.2) (Sym2.mem_map.mpr ⟨p,hp,rfl⟩)
    simpa [add_assoc,add_left_comm,add_comm] using h

/-- A rejected proposal may point outside D. The smaller marking also rejects it.
For an accepted proposal, confinement of its two successive positions keeps its edge. -/
theorem internal_tick (T : Table G I L) (D : Set G) (s : G × I × Marks G I)
    (row : Rows I L) (here : s.1 ∈ D) (next : (tick T row s).1 ∈ D) :
    tick T row (internalState D s) = internalState D (tick T row s) := by
  rcases s with ⟨g,i,H⟩
  change g ∈ D at here
  cases tab : T i (row i).1 with
  | none => simp [internalState,tick,localTick,tab]
  | some target =>
    rcases target with ⟨u,j⟩
    let e : Sym2 (G × I) := s((0,i),(u,j))
    by_cases active : e ∈ H ∨ (row i).2 = true
    · have dest : g+u ∈ D := by simpa [tick,localTick,tab,e,active] using next
      have inside : internalEdge D g e := by
        intro v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · simpa using here
        · exact dest
      have active' : e ∈ internalMarks D g H ∨ (row i).2 = true :=
        active.imp_left fun h => Finset.mem_filter.mpr ⟨h,inside⟩
      have ins : internalMarks D g (insert e H) = insert e (internalMarks D g H) := by
        simp [internalMarks,Finset.filter_insert,inside]
      change s((0,i),(u,j)) ∈ H ∨ _ at active
      change s((0,i),(u,j)) ∈ internalMarks D g H ∨ _ at active'
      simp only [internalState,tick,localTick,tab,if_pos active,if_pos active']
      change (_,_,transportedMarks u (insert e (internalMarks D g H))) =
        (_,_,internalMarks D (g+u) (transportedMarks u (insert e H)))
      rw [internal_shift,ins]
    · have active' : ¬(e ∈ internalMarks D g H ∨ (row i).2 = true) :=
        fun h => active (h.imp_left fun he => (Finset.mem_filter.mp he).1)
      change ¬(s((0,i),(u,j)) ∈ H ∨ _) at active
      change ¬(s((0,i),(u,j)) ∈ internalMarks D g H ∨ _) at active'
      simp [internalState,tick,localTick,tab,active,active']

theorem internal_run (T : Table G I L) (D : Set G) (s : G × I × Marks G I)
    (p : List (Rows I L))
    (stay : ∀ k ≤ p.length, (run T s (p.take k)).1 ∈ D) :
    run T (internalState D s) p = internalState D (run T s p) := by
  induction p generalizing s with
  | nil => rfl
  | cons row rest ih =>
    have here : s.1 ∈ D := by simpa [run] using stay 0 (by simp)
    have next : (tick T row s).1 ∈ D := by simpa [run] using stay 1 (by simp)
    change run T (tick T row (internalState D s)) rest = internalState D (run T (tick T row s) rest)
    rw [internal_tick T D s row here next]
    exact ih _ (fun k hk => by
      simpa [run,List.take_succ_cons] using stay (k+1) (by simp; omega))

variable {d : ℕ}
local notation "Row" => Rows I L
local notation "State" => Cell d × I × Marks (Cell d) I

/-- Transfer the concrete success event to the walk with its full initial marking.
Only positions strictly before the actual kill enter this argument. -/
theorem internal_success_subset (T : Table (Cell d) I L) (D : Set (Cell d)) (s : State)
    (lab : I → L) (h : ℕ) {m : ℕ} (start kill : (Fin m → Row) → ℕ)
    (stay : ∀ v t, t<kill v → (run T s ((List.ofFn v).take t)).1 ∈ D) :
    successfulAttempt T (internalState D s) lab h start kill ⊆
      successfulAttempt T s lab h start kill := by
  rintro v ⟨force,agree⟩
  refine ⟨force,?_⟩
  intro t after live
  have same (u : ℕ) (hu : u < kill v) :
      run T (internalState D s) ((List.ofFn v).take u) =
        internalState D (run T s ((List.ofFn v).take u)) := by
    apply internal_run
    intro k hk
    have ku : k≤u := hk.trans (by simp)
    rw [List.take_take,min_eq_left ku]
    exact stay v k (ku.trans_lt hu)
  have e := agree t after live
  simp only [recordedOffset] at e
  rw [same t live,same _ (after.trans live)] at e
  exact e

/-- Specialization to the comparison ball and to the actual cap/exit clock. -/
theorem recorded_internal_success (T : Table (Cell d) I L) (i : I) (x : Cell d)
    (cap b : ℕ) (p : List Row) (lab : I → L) (h : ℕ) {m : ℕ}
    (start : (Fin m → Row) → ℕ) :
    let s := recordedState T i p p.length
    let D := {y | ‖y-s.1‖ ≤ (b:ℝ)/2}
    let kill := recordedKill T i x cap b p (m := m)
    successfulAttempt T (internalState D s) lab h start kill ⊆
      successfulAttempt T s lab h start kill := by
  intro s D kill
  apply internal_success_subset
  intro v t live
  have ht := live.trans_le (recordedKill_le T i x cap b p v)
  have alive := (firstRecordTick_spec _ m).2.1 t live
  change ¬(_ ∨ (b:ℝ)/2 < ‖pos T i (p++(List.ofFn v).take t) (p.length+t)-s.1‖) at alive
  have bound := le_of_not_gt (fun over => alive (Or.inr over))
  have len : (p++(List.ofFn v).take t).length ≤ p.length+t := by simp
  simpa only [D,Set.mem_setOf_eq,s,recordedState,List.take_length,pos,List.take_of_length_le len,
    ORRW.InnerHitContinuation.run_append] using bound

#print axioms recorded_internal_success
#print axioms internal_run
#print axioms internal_success_subset
end ORRW.Theorem11.Coupling
