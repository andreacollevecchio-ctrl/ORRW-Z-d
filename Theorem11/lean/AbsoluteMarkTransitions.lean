import MeasuredJumpPaths

open Set
open scoped Classical
namespace ORRW.ManuscriptGeometry
open ORRW.Theorem11.Coupling ORRW.Theorem11.JumpClock ORRW.Theorem11.ProposalArrays
open ORRW.Theorem11.PathMaximum
variable {d : ℕ} {I : Type*}
local notation "V" => IntCell d × I
local notation "M" => Marks (IntCell d) I

noncomputable def placed (v : V) (H : M) : State (Cell d) I :=
  (latticePoint v.1,v.2,relativeMarks v H)

theorem relativeMarks_cross (v w : V) (H : M) :
    (insert s((0,v.2),(latticePoint (w.1-v.1),w.2)) (relativeMarks v H)).image
      (edgeShift I (latticePoint (w.1-v.1))) = relativeMarks w (insert s(v,w) H) := by
  have edge : edgeShift I (latticePoint v.1) (liftEdge s(v,w)) =
      s((0, v.2), (latticePoint (w.1-v.1), w.2)) := by
    rw [liftEdge_pair, embed_sub, edgeShift, Sym2.map_pair_eq]
    simp
  rw [← edge, relativeMarks, ← Finset.image_insert (f := fun e => edgeShift I (latticePoint v.1) (liftEdge e)) (a := s(v,w)), Finset.image_image, relativeMarks]
  apply Finset.image_congr
  intro e _
  simp only [Function.comp_apply,edgeShift,Sym2.map_map,embed_sub]
  congr 1
  funext a
  simp [sub_sub_sub_cancel_right]

noncomputable def baseEq (d : ℕ) : DecidableEq (Cell d) := inferInstance

variable [eq : DecidableEq (Cell d)] in
theorem relativeMarks_cross_dec (v w : V) (H : M) :
    (insert s((0,v.2),(latticePoint (w.1-v.1),w.2)) (relativeMarks v H)).image
      (edgeShift I (latticePoint (w.1-v.1))) = relativeMarks w (insert s(v,w) H) := by
  have h : eq = baseEq d := by
    exact Subsingleton.elim _ _
  subst eq
  exact relativeMarks_cross v w H

namespace ManuscriptGraph

noncomputable def neighbors (G : ManuscriptGraph d I) (v : V) : Finset (V) :=
  (G.finiteNbr v.2).toFinset.image (fun u => (u.1+v.1,u.2))

theorem mem_neighbors (G : ManuscriptGraph d I) (v w : V) :
    w ∈ G.neighbors v ↔ G.Adj v w := by
  rw [neighbors, Finset.mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    simpa using G.translate (0,v.2) u v.1 ((Set.Finite.mem_toFinset _).mp hu)
  · intro h
    exact ⟨(w.1-v.1,w.2),(Set.Finite.mem_toFinset _).mpr ((G.adj_origin_iff v w).mp h),
      by simp⟩

variable [Fintype I] (G : ManuscriptGraph d I) (hd : 0 < d)
local notation "R" => Rows I (Fin (2*PeriodicGraph.Δ (periodic G hd)))
local notation "T" => PeriodicGraph.table (periodic G hd)

/-- A row proposes a specific absolute neighbour and passes the old-edge
or Bernoulli test. Unused labels never meet the first condition. -/
def crossingRow (v : V) (H : M) (w : V) : Set (R) :=
  {r | T v.2 (r v.2).1 = some (latticePoint (w.1-v.1),w.2) ∧
    (s(v,w) ∈ H ∨ (r v.2).2 = true)}

theorem crossingRow_adj {v w : V} {H : M} {r : R} (h : r ∈ G.crossingRow hd v H w) :
    G.Adj v w := by
  apply (G.adj_origin_iff v w).mpr
  apply (G.mem_periodic_nbr_embed hd v.2 (w.1-v.1) w.2).mp
  exact (G.table_iff_nbr hd v.2 _).mp ⟨_,h.1⟩

theorem crossingRow_update {v w : V} {H : M} {r : R} (h : r ∈ G.crossingRow hd v H w) :
    tick T r (placed v H) = placed w (insert s(v,w) H) := by
  have pass := Or.imp (relativeMarks_incident v w H).mpr id h.2
  unfold placed
  rw [tick_yes h.1 pass]
  have cross := @relativeMarks_cross_dec d I (Classical.typeDecidableEq _) v w H
  rw [← cross]
  apply Prod.ext
  · simp only [embed_sub,add_sub_cancel]
  · rfl

theorem crossingRow_moves {v w : V} {H : M} {r : R} (h : r ∈ G.crossingRow hd v H w) :
    r ∈ jumpSet T (placed v H) := by
  intro e
  rw [G.crossingRow_update hd h] at e
  have eq : v=w := liftVertex_injective e
  have adj := G.crossingRow_adj hd h
  rw [← eq] at adj
  exact G.loopless v adj

theorem row_cases (v : V) (H : M) (r : R) :
    tick T r (placed v H) = placed v H ∨ ∃ w, r ∈ G.crossingRow hd v H w := by
  cases ht : T v.2 (r v.2).1 with
  | none => exact Or.inl (tick_none ht)
  | some p =>
    obtain ⟨δ,j⟩ := p
    obtain ⟨u,rfl⟩ := G.table_lattice_displacements hd _ _ _ _ ht
    let w : V := (u+v.1,j)
    have sub : w.1-v.1 = u := add_sub_cancel_right _ _
    by_cases ok : s((0,v.2),(latticePoint u,j)) ∈ relativeMarks v H ∨ (r v.2).2 = true
    · right
      refine ⟨w,?_,Or.imp (relativeMarks_incident v w H).mp id ?_⟩
      · rw [sub]
        exact ht
      · rw [sub]
        exact ok
    · exact Or.inl (tick_no ht ok)

theorem nonjump_holds (v : V) (H : M) (r : R) (no : r ∉ jumpSet T (placed v H)) :
    tick T r (placed v H) = placed v H := by
  rcases G.row_cases hd v H r with h | ⟨_,h⟩
  · exact h
  · exact (no (G.crossingRow_moves hd h)).elim

theorem jump_iff_crossingRow (v : V) (H : M) (w : V) (r : R) :
    r ∈ jumpSet T (placed v H) ∧ vertex (tick T r (placed v H)) = liftVertex w ↔
      r ∈ G.crossingRow hd v H w := by
  constructor
  · rintro ⟨go,out⟩
    rcases G.row_cases hd v H r with stay | ⟨z,h⟩
    · exact (go (congrArg vertex stay.symm)).elim
    rw [G.crossingRow_update hd h] at out
    have eq : z = w := liftVertex_injective out
    rwa [← eq]
  · intro h
    refine ⟨G.crossingRow_moves hd h,?_⟩
    rw [G.crossingRow_update hd h]
    rfl

end ManuscriptGraph
end ORRW.ManuscriptGeometry
