import MarkedReturnBound

/-! Recover the absolute marked record from true proposal rows.
These lemmas use the existing relative-mark transport, not extra marks
placed at the entrance. -/
open scoped Classical
namespace ORRW.Theorem11.Coupling
open ProposalArrays ORRW.Theorem11.Occupation
open private ORRW.Theorem11.Occupation.absoluteMarks
  ORRW.Theorem11.Occupation.absoluteMarks_tick
  ORRW.Theorem11.Occupation.absoluteMarks_mono_tick
  ORRW.Theorem11.Occupation.newCrossing
  ORRW.Theorem11.Occupation.vertex from MarkedReturnBound

variable {G I L : Type*} [AddCommGroup G]

noncomputable def clusterAbsoluteMarks (z : G × I × Marks G I) : Marks G I :=
  transportedMarks (-z.1) z.2.2

/-- A true accepted proposal adds exactly its undirected edge in global
cell coordinates, whether or not that edge was marked previously. -/
theorem clusterAbsoluteMarks_true_step (T : Table G I L) (z : G × I × Marks G I)
    (row : Rows I L) (g : G) (j : I)
    (edge : T z.2.1 (row z.2.1).1 = some (g,j))
    (yes : (row z.2.1).2 = true) :
    clusterAbsoluteMarks (tick T row z) =
      insert s((z.1,z.2.1),(z.1+g,j)) (clusterAbsoluteMarks z) := by
  change ORRW.Theorem11.Occupation.absoluteMarks (tick T row z) = insert _ (ORRW.Theorem11.Occupation.absoluteMarks z)
  rw [ORRW.Theorem11.Occupation.absoluteMarks_tick]
  by_cases old : s(((0:G),z.2.1),(g,j)) ∈ z.2.2
  · have mem : s((z.1,z.2.1),(z.1+g,j)) ∈ clusterAbsoluteMarks z := by
      unfold clusterAbsoluteMarks transportedMarks
      apply Finset.mem_image.mpr
      refine ⟨s(((0:G),z.2.1),(g,j)),old,?_⟩
      simp [sub_neg_eq_add,add_comm]
    change s((z.1,z.2.1),(z.1+g,j)) ∈ ORRW.Theorem11.Occupation.absoluteMarks z at mem
    simp [ORRW.Theorem11.Occupation.newCrossing,edge,yes,old,Finset.insert_eq_of_mem mem]
  · simp [ORRW.Theorem11.Occupation.newCrossing,edge,yes,old,ORRW.Theorem11.Occupation.vertex]

theorem clusterAbsoluteMarks_hold (T : Table G I L) (z : G × I × Marks G I)
    (row : Rows I L) (edge : T z.2.1 (row z.2.1).1 = none) :
    clusterAbsoluteMarks (tick T row z) = clusterAbsoluteMarks z := by
  change ORRW.Theorem11.Occupation.absoluteMarks (tick T row z) = ORRW.Theorem11.Occupation.absoluteMarks z
  rw [ORRW.Theorem11.Occupation.absoluteMarks_tick]
  simp [ORRW.Theorem11.Occupation.newCrossing,edge]

/-- Every absolute edge once marked stays marked through any row word. -/
theorem clusterAbsoluteMarks_run_mono (T : Table G I L) (z : G × I × Marks G I)
    (p : List (Rows I L)) :
    clusterAbsoluteMarks z ⊆ clusterAbsoluteMarks (run T z p) := by
  induction p generalizing z with
  | nil => exact Finset.Subset.rfl
  | cons r p ih =>
    have h : clusterAbsoluteMarks z ⊆ clusterAbsoluteMarks (tick T r z) :=
      ORRW.Theorem11.Occupation.absoluteMarks_mono_tick T z r
    exact h.trans (ih (tick T r z))

end ORRW.Theorem11.Coupling
