import MarkedRestart

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical

namespace ORRW.Theorem11.JumpClock

open ProposalArrays PathMaximum Coupling

variable {G I L : Type*} [AddCommGroup G]

abbrev State (G I : Type*) := G × I × Marks G I

def vertex (s : State G I) : G × I := (s.1, s.2.1)

/-- One genuine jump on the proposal clock, including a change of type in the same cell. -/
noncomputable def jump {V : Type*} (x y : V) : ℕ := if x = y then 0 else 1

omit [AddCommGroup G] in
theorem jump_sameCell {x : G} {i j : I} (h : i ≠ j) : jump (x,i) (x,j) = 1 := by
  simp [jump,h]

noncomputable def jumpCount (T : Table G I L) (s : State G I) : List (Rows I L) → ℕ
  | [] => 0
  | r :: w => jump (vertex s) (vertex (tick T r s)) + jumpCount T (tick T r s) w

theorem jumpCount_append (T : Table G I L) (s : State G I) (u v : List (Rows I L)) :
    jumpCount T s (u ++ v) = jumpCount T s u + jumpCount T (run T s u) v := by
  induction u generalizing s with
  | nil => simp [jumpCount,run]
  | cons r u ih => simp [jumpCount,run] at ih ⊢; rw [ih, Nat.add_assoc]

/-- Recentering a walk translates both ends of each transition and preserves all jumps. -/
theorem jumpCount_translate (T : Table G I L) (x : G) (s : State G I) (w : List (Rows I L)) :
    jumpCount T (translate x s) w = jumpCount T s w := by
  induction w generalizing s with
  | nil => rfl
  | cons r w ih =>
    have eqn : tick T r (translate x s) = translate x (tick T r s) := by
      simp [tick,translate,add_assoc]
    simp only [jumpCount,eqn,ih]
    simp only [jump,vertex,translate,Prod.mk.injEq,add_right_inj]

theorem jumpCount_le_length (T : Table G I L) (s : State G I) (w : List (Rows I L)) :
    jumpCount T s w ≤ w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons r w ih =>
    have ht := ih (tick T r s)
    simp only [jumpCount,List.length_cons,jump]
    split <;> omega

noncomputable def path (T : Table G I L) (s : State G I) (w : List (Rows I L)) (t : ℕ) :=
  vertex (run T s (w.take t))

private theorem count_succ (T : Table G I L) (s : State G I) (w : List (Rows I L))
    (t : ℕ) (ht : t < w.length) :
    jumpCount T s (w.take (t+1)) = jumpCount T s (w.take t) +
      jump (path T s w t) (path T s w (t+1)) := by
  unfold path
  rw [List.take_succ_eq_append_getElem ht, jumpCount_append]
  simp only [jumpCount,Nat.add_zero,run,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- Number of ticks strictly before n at which precisely one of the two paths jumps. -/
noncomputable def unmatched {V : Type*} (X Y : ℕ → V) : ℕ → ℕ
  | 0 => 0
  | t+1 => unmatched X Y t + jump (jump (X t) (X (t+1))) (jump (Y t) (Y (t+1)))

theorem jumpCount_error (T : Table G I L) (s r : State G I) (w : List (Rows I L)) :
    |(jumpCount T s w : ℝ) - jumpCount T r w| ≤ unmatched (path T s w) (path T r w) w.length := by
  let X := path T s w
  let Y := path T r w
  have bound (t : ℕ) (ht : t ≤ w.length) :
      jumpCount T s (w.take t) ≤ jumpCount T r (w.take t) + unmatched X Y t ∧
      jumpCount T r (w.take t) ≤ jumpCount T s (w.take t) + unmatched X Y t := by
    induction t with
    | zero => simp [jumpCount,unmatched]
    | succ t ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      rw [count_succ T s w t (by omega),count_succ T r w t (by omega)]
      change _ + jump (X t) (X (t+1)) ≤ _ + jump (Y t) (Y (t+1)) + unmatched X Y (t+1) ∧
        _ + jump (Y t) (Y (t+1)) ≤ _ + jump (X t) (X (t+1)) + unmatched X Y (t+1)
      by_cases hx : X t = X (t+1) <;> by_cases hy : Y t = Y (t+1) <;>
        simp [unmatched,jump,hx,hy] <;> omega
  obtain ⟨a,b⟩ := bound w.length le_rfl
  rw [List.take_length] at a b
  have a' : (jumpCount T s w : ℝ) ≤ jumpCount T r w + (unmatched X Y w.length : ℝ) := by exact_mod_cast a
  have b' : (jumpCount T r w : ℝ) ≤ jumpCount T s w + (unmatched X Y w.length : ℝ) := by exact_mod_cast b
  change _ ≤ (unmatched X Y w.length : ℝ)
  rw [abs_le]
  constructor <;> linarith

/-- Two full vertices at both ends of a tick agree up to one cell translation. -/
private theorem jump_of_offset {x y x' y' : G × I} {z : G}
    (a : x.1-y.1=z) (b : x'.1-y'.1=z) (c : x.2=y.2) (d : x'.2=y'.2) :
    jump x x' = jump y y' := by
  simp only [jump,Prod.ext_iff,sub_eq_iff_eq_add.mp a,sub_eq_iff_eq_add.mp b,c,d,add_right_inj]

/-- The observed failure uses cell separation and type at each tick. Checking all
intermediate ticks matters because the paths can separate and later meet again. -/
def observed {Ω : Type*} (X Y : Ω → ℕ → G × I) (force : Ω → ℕ → Prop) (h : ℕ) :=
  retryObservedFailure force (fun w t => (X w t).1 - (Y w t).1)
    (fun w t => (X w t).2 = (Y w t).2) h

theorem unmatched_retry {Ω : Type*} (X Y : Ω → ℕ → G × I)
    (force : Ω → ℕ → Prop) (ready : ℕ → Prop) (w : Ω) (kill H h N : ℕ)
    (hp : 0 < h) (sync : ∀ a, force w a → (X w (a+h)).2 = (Y w (a+h)).2)
    (windows : ∀ a, a+H ≤ kill → ∃ t, a ≤ t ∧ t < a+H ∧ ready t)
    (few : retryFailureTick (observed X Y force h w) kill
      (retryStartTick ready (observed X Y force h w) kill N) = kill) (t : ℕ) (ht : t ≤ kill) :
    (unmatched (X w) (Y w) t : ℝ) ≤ ((H:ℝ)+h+1)*(N+1:ℝ) := by
  let Z := fun r : ℕ => (unmatched (X w) (Y w) r : ℝ)
  have step (r : ℕ) (_ : r < kill) : ‖Z (r+1) - Z r‖ ≤ 2*(1/2:ℝ) := by
    by_cases hx : X w r = X w (r+1) <;> by_cases hy : Y w r = Y w (r+1) <;>
      norm_num [Z,unmatched,jump,hx,hy,Real.norm_eq_abs]
  have steady (a r : ℕ) (ar : a+h < r)
      (quiet : ∀ v, a<v → v≤r → ¬observed X Y force h w a v) : Z r=Z (a+h) := by
    have forced : force w a := Classical.byContradiction fun miss =>
      quiet (a+h) (by omega) ar.le (Or.inl ⟨rfl,miss⟩)
    let z := (X w (a+h)).1 - (Y w (a+h)).1
    have aligned (v : ℕ) (lo : a+h ≤ v) (hi : v ≤ r) :
        (X w v).1 - (Y w v).1 = z ∧ (X w v).2 = (Y w v).2 := by
      rcases lo.eq_or_lt with eq | lt
      · subst v
        exact ⟨rfl,sync a forced⟩
      · constructor
        · exact Classical.byContradiction fun separated =>
            quiet v (by omega) hi (Or.inr ⟨lt,Or.inl separated⟩)
        · exact Classical.byContradiction fun different =>
            quiet v (by omega) hi (Or.inr ⟨lt,Or.inr different⟩)
    have flat (v : ℕ) (lo : a+h ≤ v) (hi : v ≤ r) :
        unmatched (X w) (Y w) v = unmatched (X w) (Y w) (a+h) := by
      induction v with
      | zero =>
        have eq : a+h=0 := by omega
        rw [eq]
      | succ v ih =>
        rcases lo.eq_or_lt with eq | lt
        · rw [eq]
        · have u := aligned v (by omega) (by omega)
          have b := aligned (v+1) (by omega) hi
          have same := jump_of_offset u.1 b.1 u.2 b.2
          rw [unmatched,same]
          simpa only [jump,if_pos rfl,Nat.add_zero] using ih (by omega) (by omega)
    exact congrArg (fun n : ℕ => (n:ℝ)) (flat r ar.le le_rfl)
  have cost := retryScheduleErrorOfAgreement Z ready (observed X Y force h w) kill H h N
    (1/2) (by norm_num) windows step steady few t ht
  simpa [Z,unmatched,Real.norm_eq_abs] using cost

#print axioms jumpCount_error
#print axioms unmatched_retry

end ORRW.Theorem11.JumpClock
