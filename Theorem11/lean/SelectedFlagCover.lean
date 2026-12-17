import PolicyInterruptedExcursions

open Set
open scoped Classical
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d)
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L

def finalFlags (w : Word) : Set (Cell d) :=
  {x | F.tracked c x ∧ F.flagged (through P w (endpoint P w)) x}

/-- A bound on the cardinality of every separated subfamily gives a finite
cover, even when the set of candidate centres was defined without enumeration. -/
theorem net_of_no_trigger (w : Word) (pos : 0 < (F.sc.r:ℝ))
    (small : ¬ F.fineTrigger c (through P w (endpoint P w))) :
    ∃ S : Finset (Cell d), S.card < F.k₁ ∧ (∀ x ∈ S, x ∈ finalFlags P F w) ∧
      ∀ y ∈ finalFlags P F w, ∃ x ∈ S, dist y x < F.sc.r := by
  let admissible := fun S : Finset (Cell d) => (∀ x ∈ S, x ∈ finalFlags P F w) ∧
    (↑S : Set (Cell d)).Pairwise (fun x y => (F.sc.r:ℝ) ≤ dist x y)
  have lt (S) (h : admissible S) : S.card < F.k₁ :=
    lt_of_not_ge (fun le => small ⟨S,le,h.1,h.2⟩)
  let sizes := (Finset.range F.k₁).filter (fun n => ∃ S, admissible S ∧ S.card = n)
  have empty : admissible ∅ := by simp [admissible]
  have mem (S) (h : admissible S) : S.card ∈ sizes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt S h),S,h,rfl⟩
  have ne : sizes.Nonempty := ⟨_,mem _ empty⟩
  obtain ⟨S,ok,card⟩ := (Finset.mem_filter.mp (sizes.max'_mem ne)).2
  refine ⟨S,lt S ok,ok.1,?_⟩
  intro y hy
  by_contra! far
  have fresh : y ∉ S := fun h => (not_le.mpr pos) (by simpa using far y h)
  have more : admissible (insert y S) := by
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hy
      · exact ok.1 a ha
    · intro a ha b hb diff
      rcases Finset.mem_insert.mp ha with aa|ina <;>
        rcases Finset.mem_insert.mp hb with bb|inb
      · exact (diff (aa.trans bb.symm)).elim
      · rw [aa]; exact far _ inb
      · rw [bb,dist_comm]; exact far _ ina
      · exact ok.2 ina inb diff
  have bound : (insert y S).card ≤ sizes.max' ne := Finset.le_max' sizes _ (mem _ more)
  rw [Finset.card_insert_of_not_mem fresh,← card] at bound
  omega

end OuterEntrance
end ORRW.Theorem11.Coupling
