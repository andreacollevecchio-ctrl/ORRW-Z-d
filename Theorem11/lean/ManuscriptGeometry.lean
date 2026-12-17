import ManuscriptAffineSymmetry
import ManuscriptFiniteTree
import RecordedFreshCentreBound

/-! Construction of all fields of Geometry from manuscript graph data. -/
open Set Function
open scoped Classical BigOperators Matrix
namespace ORRW.ManuscriptGeometry
open ORRW.Theorem11.Coupling ORRW.Theorem11.JumpClock
open ORRW.Theorem11.PathMaximum ORRW.Theorem11.ProposalArrays

variable {d : ℕ} {I F : Type*} (G : ManuscriptGraph d I)

/-- Family, not necessarily a group; the fixed-vector constraint is
exactly the manuscript constraint on real coordinate vectors. -/
structure SymmetryFamily (G : ManuscriptGraph d I) (F : Type*) where
  maps : F → AffineData d I
  preserves : ∀ f, PreservesAdjacency G (maps f)
  fixed : ∀ u : Fin d → ℝ, (∀ f, (maps f).realMatrix *ᵥ u = u) → u = 0

namespace ManuscriptGraph

variable [Fintype I]

theorem padded_nonzero [Nonempty I] (hd : 0 < d) : 2*(G.periodic hd).Δ ≠ 0 :=
  (G.periodic hd).two_Δ_ne_zero

/-- All steps of the generated table belong to the integer lattice. -/
theorem latticeTable (hd : 0 < d) : LatticeTable (G.periodic hd).table :=
  G.table_lattice_displacements hd

/-- Padding supplies a holding label for every type, hence in particular
for the chosen root. -/
theorem table_has_hold [Nonempty I] (hd : 0 < d) (i : I) :
    ∃ l, (G.periodic hd).table i l = none := by
  classical
  let Γ := G.periodic hd
  have hex : ∃ l : Fin (2*Γ.Δ), l ∉ Set.range (Γ.lab i) := by
    by_contra! h
    have hsur : Function.Surjective (Γ.lab i) := h
    have card := Fintype.card_le_of_surjective _ hsur
    rw [Fintype.card_fin, Fintype.card_coe] at card
    have hle := Γ.card_le i
    have hp := Γ.Δ_pos
    omega
  obtain ⟨l,hl⟩ := hex
  refine ⟨l, ?_⟩
  change Γ.table i l = none
  cases h : Γ.table i l with
  | none => rfl
  | some w =>
    obtain ⟨v,hv,_⟩ := Γ.table_eq_some.mp h
    exact False.elim (hl ⟨v,hv⟩)

/-- Type relation uses the actual available proposal labels, not an
arbitrary quotient edge or a virtual displacement. -/
def typeEdge (hd : 0 < d) (i j : I) : Prop :=
  ∃ l x, (G.periodic hd).table i l = some (x,j)

theorem typeConnected (hd : 0 < d) (i j : I) :
    Relation.ReflTransGen (G.typeEdge hd) i j := by
  have hh := G.latticeConnected hd (0,i) (0,j)
  exact hh.lift Prod.snd (fun x y h => by
    obtain ⟨l,hl⟩ := h
    exact ⟨l,_,hl⟩)

/-- A finite, uniform displacement bound from all origin neighborhoods. -/
noncomputable def stepBound (hd : 0 < d) : ℝ :=
  ∑ i : I, ∑ w ∈ (G.periodic hd).nbr i, ‖w.1‖

theorem stepBound_nonneg (hd : 0 < d) : 0 ≤ G.stepBound hd := by
  unfold stepBound
  positivity

theorem norm_le_stepBound (hd : 0 < d) (i : I)
    (l : Fin (2*(G.periodic hd).Δ)) (x : Cell d) (j : I)
    (h : (G.periodic hd).table i l = some (x,j)) :
    ‖x‖ ≤ G.stepBound hd := by
  let Γ := G.periodic hd
  have hw : (x,j) ∈ Γ.nbr i := (G.table_iff_nbr hd i _).mp ⟨l,h⟩
  calc
    ‖x‖ ≤ ∑ w ∈ Γ.nbr i, ‖w.1‖ :=
      Finset.single_le_sum (fun w _ => norm_nonneg w.1) hw
    _ ≤ G.stepBound hd := by
      unfold stepBound
      exact Finset.single_le_sum (f := fun k : I => ∑ w ∈ Γ.nbr k, ‖w.1‖)
        (fun k _ => Finset.sum_nonneg (fun w _ => norm_nonneg w.1)) (Finset.mem_univ i)

/-- All existing Geometry fields are consequences of the manuscript inputs.
No root, parent tree, holding label, bound or table symmetry is supplied
by the caller. -/
theorem geometry_nonempty [Nonempty I] (hd : 0 < d) (S : SymmetryFamily G F) :
    Nonempty (Geometry F (G.periodic hd).table) := by
  classical
  let Γ := G.periodic hd
  let root : I := Classical.choice (inferInstance : Nonempty I)
  obtain ⟨parent,height,fixes,reaches,edges⟩ :=
    finite_type_tree (G.typeEdge hd) root (fun i => G.typeConnected hd i root)
  obtain ⟨holdLabel,hold⟩ := G.table_has_hold hd root
  let label : I → Fin (2*Γ.Δ) := fun i =>
    if h : i = root then holdLabel else Classical.choose (edges i h)
  refine ⟨{
    root := root
    parent := parent
    label := label
    height := height
    fixes := fixes
    reaches := reaches
    hold := ?_
    parentEdge := ?_
    symmetry := fun f => (S.maps f).tableSymmetry G (S.preserves f) hd
    fixed := ?_
    step := G.stepBound hd
    step_nonneg := G.stepBound_nonneg hd
    edge := G.norm_le_stepBound hd
  }⟩
  · simpa [label] using hold
  · intro i hi
    change ∃ x, Γ.table i (label i) = some (x,parent i)
    simpa only [label, dif_neg hi] using Classical.choose_spec (edges i hi)
  · intro v hv
    exact AffineData.fixed_cell_zero S.maps S.fixed v hv

noncomputable def geometry [Nonempty I] (hd : 0 < d) (S : SymmetryFamily G F) :
    Geometry F (G.periodic hd).table :=
  Classical.choice (G.geometry_nonempty hd S)

/-- All five graph-dependent inputs of the periodic theorem, simultaneously
for the actual constructed table. -/
theorem all_geometry_inputs [Nonempty I] (hd : 0 < d) (S : SymmetryFamily G F) :
    let Γ := G.periodic hd
    2*Γ.Δ ≠ 0 ∧ Nonempty (Geometry F Γ.table) ∧
      LatticeConnected Γ.table ∧ LatticeTable Γ.table ∧
      (∀ i x j, (x,j) ∈ Γ.nbr i → (-x,i) ∈ Γ.nbr j) :=
  ⟨G.padded_nonzero hd, G.geometry_nonempty hd S, G.latticeConnected hd,
    G.latticeTable hd, G.reverse_nbr hd⟩

end ManuscriptGraph
end ORRW.ManuscriptGeometry
