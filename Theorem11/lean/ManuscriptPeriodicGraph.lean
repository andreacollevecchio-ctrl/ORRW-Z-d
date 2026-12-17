import ManuscriptAffineCoordinates
import PeriodicProposalRealization

/-! Periodic graph realization in the actual manuscript cell coordinates. -/
open Set
open scoped Classical
namespace ORRW.ManuscriptGeometry
open ORRW.Theorem11.JumpClock ORRW.Theorem11.Coupling
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum

variable {d : ℕ} {I : Type*}

/-- The manuscript graph on the integer lattice. Local finiteness at each
origin type follows from bounded degree; conversely, finitely many types
and translation imply a uniform degree bound. -/
structure ManuscriptGraph (d : ℕ) (I : Type*) where
  Adj : (IntCell d × I) → (IntCell d × I) → Prop
  symmetric : Symmetric Adj
  loopless : Irreflexive Adj
  translate : ∀ (v w : IntCell d × I) (z : IntCell d),
    Adj v w → Adj (v.1+z,v.2) (w.1+z,w.2)
  finiteNbr : ∀ i, {v : IntCell d × I | Adj (0,i) v}.Finite
  connected : ∀ v w, Relation.ReflTransGen Adj v w

namespace ManuscriptGraph

variable (G : ManuscriptGraph d I)

theorem adj_origin_iff (v w : IntCell d × I) :
    G.Adj v w ↔ G.Adj (0,v.2) (w.1-v.1,w.2) := by
  constructor
  · intro h
    simpa [sub_eq_add_neg] using G.translate v w (-v.1) h
  · intro h
    have ht := G.translate (0,v.2) (w.1-v.1,w.2) v.1 h
    simpa using ht

/-- Positive rank and connectivity give a genuine neighbor, without any
extra non-isolation premise. -/
theorem origin_hasNbr (hd : 0 < d) (i : I) :
    ∃ v : IntCell d × I, G.Adj (0,i) v := by
  let j : Fin d := ⟨0, hd⟩
  let w : IntCell d := Pi.single j 1
  have hne : (0,i) ≠ (w,i) := by
    intro heq
    have hh := congrFun (congrArg Prod.fst heq) j
    simp [w] at hh
  rcases (G.connected (0,i) (w,i)).cases_head with heq | ⟨v,hv,_⟩
  · exact False.elim (hne heq)
  · exact ⟨v,hv⟩

noncomputable def originNeighbors (i : I) : Finset (Cell d × I) :=
  (G.finiteNbr i).toFinset.image (fun v => (latticePoint v.1,v.2))

theorem mem_originNeighbors (i : I) (x : Cell d) (j : I) :
    (x,j) ∈ G.originNeighbors i ↔
      ∃ z : IntCell d, G.Adj (0,i) (z,j) ∧ latticePoint z = x := by
  classical
  unfold originNeighbors
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨z,k⟩, hz, heq⟩
    have hk : k = j := congrArg Prod.snd heq
    subst k
    exact ⟨z, (Set.Finite.mem_toFinset _).mp hz, congrArg Prod.fst heq⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(z,j), (Set.Finite.mem_toFinset _).mpr hz, rfl⟩

/-- Construct the actual padded proposal graph using the unmodified
PeriodicGraph.lab and PeriodicGraph.table. -/
noncomputable def periodic (hd : 0 < d) : PeriodicGraph (Cell d) I where
  nbr := G.originNeighbors
  loopFree i := by
    intro h
    obtain ⟨z,hz,heq⟩ := (G.mem_originNeighbors i 0 i).mp h
    have hz0 : z = 0 := embed_injective d (heq.trans (latticePoint_zero d).symm)
    subst z
    exact G.loopless _ hz
  hasNbr i := by
    obtain ⟨⟨z,j⟩,hz⟩ := G.origin_hasNbr hd i
    exact ⟨(latticePoint z,j), (G.mem_originNeighbors i _ j).mpr ⟨z,hz,rfl⟩⟩

theorem mem_periodic_nbr (hd : 0 < d) (i : I) (x : Cell d) (j : I) :
    (x,j) ∈ (G.periodic hd).nbr i ↔
      ∃ z : IntCell d, G.Adj (0,i) (z,j) ∧ latticePoint z = x :=
  G.mem_originNeighbors i x j

theorem mem_periodic_nbr_embed (hd : 0 < d) (i : I) (z : IntCell d) (j : I) :
    (latticePoint z,j) ∈ (G.periodic hd).nbr i ↔ G.Adj (0,i) (z,j) := by
  rw [mem_periodic_nbr]
  constructor
  · rintro ⟨w,hw,heq⟩
    have h : w = z := embed_injective d heq
    simpa [h] using hw
  · intro h
    exact ⟨z,h,rfl⟩

variable [Fintype I]

theorem table_iff_nbr (hd : 0 < d) (i : I) (w : Cell d × I) :
    (∃ l, (G.periodic hd).table i l = some w) ↔ w ∈ (G.periodic hd).nbr i := by
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨v,_,hv⟩ := (G.periodic hd).table_eq_some.mp hl
    exact hv ▸ v.2
  · intro hw
    exact ⟨(G.periodic hd).lab i ⟨w,hw⟩,
      (G.periodic hd).table_eq_some.mpr ⟨⟨w,hw⟩,rfl,rfl⟩⟩

/-- Exact equality of lifted adjacency relations, not just a quotient/type
graph isomorphism. -/
theorem latticeAdj_iff (hd : 0 < d) (v w : IntCell d × I) :
    latticeAdj (G.periodic hd).table v w ↔ G.Adj v w := by
  unfold ORRW.Theorem11.Coupling.latticeAdj
  rw [G.table_iff_nbr, ← embed_sub, G.mem_periodic_nbr_embed, ← G.adj_origin_iff]

theorem latticeConnected (hd : 0 < d) :
    LatticeConnected (G.periodic hd).table := by
  intro v w
  exact (G.connected v w).mono (fun x y h => (G.latticeAdj_iff hd x y).mpr h)

theorem table_lattice_displacements (hd : 0 < d) (i : I)
    (l : Fin (2*(G.periodic hd).Δ)) (x : Cell d) (j : I)
    (h : (G.periodic hd).table i l = some (x,j)) :
    ∃ z : IntCell d, x = latticePoint z := by
  obtain ⟨z,_,hz⟩ := (G.mem_periodic_nbr hd i x j).mp ((G.table_iff_nbr hd i (x,j)).mp ⟨l,h⟩)
  exact ⟨z,hz.symm⟩

omit [Fintype I] in
theorem reverse_nbr (hd : 0 < d) :
    ∀ i x j, (x,j) ∈ (G.periodic hd).nbr i → (-x,i) ∈ (G.periodic hd).nbr j := by
  intro i x j h
  obtain ⟨z,hz,rfl⟩ := (G.mem_periodic_nbr hd i x j).mp h
  apply (G.mem_periodic_nbr hd j _ i).mpr
  refine ⟨-z, ?_, embed_neg z⟩
  simpa using G.translate (z,j) (0,i) (-z) (G.symmetric hz)

end ManuscriptGraph
end ORRW.ManuscriptGeometry
