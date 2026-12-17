import Theorem11

/-! Finite type synchronization from ordinary directed connectivity.
Loops need not be actual edges: the root's holding label is chosen separately. -/
namespace ORRW.ManuscriptGeometry

open Function Relation
variable {I : Type*}

/-- A directed path of exactly the specified length. -/
def typePath (r : I → I → Prop) : ℕ → I → I → Prop
  | 0, i, j => i = j
  | n+1, i, j => ∃ k, r i k ∧ typePath r n k j

theorem exists_typePath {r : I → I → Prop} {i j : I}
    (h : ReflTransGen r i j) : ∃ n, typePath r n i j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | @head i k h _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, k, h, hn⟩

noncomputable def typeDistance (r : I → I → Prop) (root : I)
    (conn : ∀ i, ReflTransGen r i root) (i : I) : ℕ := by
  classical
  exact Nat.find (exists_typePath (conn i))

theorem typeDistance_spec (r : I → I → Prop) (root : I)
    (conn : ∀ i, ReflTransGen r i root) (i : I) :
    typePath r (typeDistance r root conn i) i root := by
  classical
  exact Nat.find_spec (exists_typePath (conn i))

theorem typeDistance_le (r : I → I → Prop) (root : I)
    (conn : ∀ i, ReflTransGen r i root) {i : I} {n : ℕ}
    (h : typePath r n i root) : typeDistance r root conn i ≤ n := by
  classical
  exact Nat.find_min' (exists_typePath (conn i)) h

theorem typeDistance_zero_iff (r : I → I → Prop) (root : I)
    (conn : ∀ i, ReflTransGen r i root) (i : I) :
    typeDistance r root conn i = 0 ↔ i = root := by
  constructor
  · intro h
    have hs := typeDistance_spec r root conn i
    rw [h] at hs
    exact hs
  · intro h
    subst i
    exact Nat.eq_zero_of_le_zero (typeDistance_le r root conn (n := 0) rfl)

theorem typeDistance_descends (r : I → I → Prop) (root : I)
    (conn : ∀ i, ReflTransGen r i root) {i : I} (hi : i ≠ root) :
    ∃ k, r i k ∧ typeDistance r root conn k < typeDistance r root conn i := by
  have hp := typeDistance_spec r root conn i
  cases hn : typeDistance r root conn i with
  | zero => exact False.elim (hi ((typeDistance_zero_iff r root conn i).mp hn))
  | succ n =>
    rw [hn] at hp
    obtain ⟨k, hk, path⟩ := hp
    refine ⟨k, hk, ?_⟩
    exact Nat.lt_succ_of_le (typeDistance_le r root conn path)

noncomputable def typeParent (r : I → I → Prop) (root : I)
    (conn : ∀ i, ReflTransGen r i root) (i : I) : I := by
  classical
  exact if h : i = root then root else Classical.choose (typeDistance_descends r root conn h)

theorem typeParent_root (r : I → I → Prop) (root : I)
    (conn : ∀ i, ReflTransGen r i root) :
    typeParent r root conn root = root := by
  classical
  simp [typeParent]

theorem typeParent_step (r : I → I → Prop) (root : I)
    (conn : ∀ i, ReflTransGen r i root) {i : I} (hi : i ≠ root) :
    r i (typeParent r root conn i) ∧
      typeDistance r root conn (typeParent r root conn i) < typeDistance r root conn i := by
  classical
  simpa only [typeParent, dif_neg hi] using
    Classical.choose_spec (typeDistance_descends r root conn hi)

theorem iterate_typeParent (r : I → I → Prop) (root : I)
    (conn : ∀ i, ReflTransGen r i root) (n : ℕ) (i : I)
    (h : typeDistance r root conn i ≤ n) :
    (typeParent r root conn)^[n] i = root := by
  classical
  induction n generalizing i with
  | zero =>
    exact (typeDistance_zero_iff r root conn i).mp (Nat.eq_zero_of_le_zero h)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases hi : i = root
    · subst i
      rw [typeParent_root]
      exact ih root (by rw [(typeDistance_zero_iff r root conn root).mpr rfl]; exact Nat.zero_le n)
    · exact ih (typeParent r root conn i) (by have hs := (typeParent_step r root conn hi).2; omega)

/-- A finite directed type graph with paths to root supplies parent steps
and a single uniform iterate height. -/
theorem finite_type_tree [Fintype I] (r : I → I → Prop) (root : I)
    (conn : ∀ i, ReflTransGen r i root) :
    ∃ (parent : I → I) (height : ℕ), parent root = root ∧
      (∀ i, parent^[height] i = root) ∧ ∀ i, i ≠ root → r i (parent i) := by
  classical
  refine ⟨typeParent r root conn, Finset.univ.sup (typeDistance r root conn),
    typeParent_root r root conn, ?_, ?_⟩
  · intro i
    exact iterate_typeParent r root conn _ i (Finset.le_sup (Finset.mem_univ i))
  · intro i hi
    exact (typeParent_step r root conn hi).1

end ORRW.ManuscriptGeometry
