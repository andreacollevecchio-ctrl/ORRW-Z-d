import Theorem11
import Mathlib.Logic.Equiv.Fintype

/-! A bijection of occupied labels extends to a permutation of the original
finite padded label set. No relabelling of the proposal table is performed. -/
namespace ORRW.ManuscriptGeometry

open Function Set
variable {A B L : Type*} [Finite L]

noncomputable def occupiedEquiv (f : A ↪ L) (g : B ↪ L) (e : A ≃ B) :
    Set.range f ≃ Set.range g :=
  (Equiv.ofInjective f f.injective).symm.trans (e.trans (Equiv.ofInjective g g.injective))

noncomputable def paddedPermutation (f : A ↪ L) (g : B ↪ L) (e : A ≃ B) :
    Equiv.Perm L := by
  classical
  exact (occupiedEquiv f g e).extendSubtype

theorem paddedPermutation_apply (f : A ↪ L) (g : B ↪ L) (e : A ≃ B) (a : A) :
    paddedPermutation f g e (f a) = g (e a) := by
  classical
  unfold paddedPermutation
  rw [Equiv.extendSubtype_apply_of_mem _ _ (mem_range_self a)]
  change (g (e ((Equiv.ofInjective f f.injective).symm ⟨f a, mem_range_self a⟩))) = _
  rw [show (⟨f a, mem_range_self a⟩ : Set.range f) = (Equiv.ofInjective f f.injective) a from rfl,
    Equiv.symm_apply_apply]

theorem paddedPermutation_unused (f : A ↪ L) (g : B ↪ L) (e : A ≃ B) (l : L)
    (h : l ∉ Set.range f) : paddedPermutation f g e l ∉ Set.range g := by
  classical
  exact (occupiedEquiv f g e).extendSubtype_not_mem l h

theorem paddedPermutation_occupied_iff (f : A ↪ L) (g : B ↪ L) (e : A ≃ B) (l : L) :
    paddedPermutation f g e l ∈ Set.range g ↔ l ∈ Set.range f := by
  classical
  constructor
  · intro h
    by_contra hn
    exact paddedPermutation_unused f g e l hn h
  · rintro ⟨a, rfl⟩
    rw [paddedPermutation_apply]
    exact mem_range_self _

end ORRW.ManuscriptGeometry
