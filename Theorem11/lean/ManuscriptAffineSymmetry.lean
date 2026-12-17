import ManuscriptPeriodicGraph
import ManuscriptLabelPermutation

/-! Lift each manuscript affine symmetry to the original proposal labels. -/
open Set
open scoped Classical Matrix
namespace ORRW.ManuscriptGeometry
open ORRW.Theorem11.Coupling ORRW.Theorem11.JumpClock
open ORRW.Theorem11.PathMaximum ORRW.Theorem11.ProposalArrays
open ORRW.Theorem11.TypeSynchronization

variable {d : ℕ} {I : Type*} (G : ManuscriptGraph d I)

/-- Adjacency is preserved in both directions by the exact affine vertex map.
The unimodular matrix and type permutation supply bijectivity. -/
def PreservesAdjacency (g : AffineData d I) : Prop :=
  ∀ v w, G.Adj (g.vertex v) (g.vertex w) ↔ G.Adj v w

namespace AffineData
variable (g : AffineData d I)

theorem origin_relative_iff (sym : PreservesAdjacency G g) (i : I)
    (v : IntCell d × I) :
    G.Adj (0,g.φ i) (g.relative i v) ↔ G.Adj (0,i) v := by
  have h := (G.adj_origin_iff (g.vertex (0,i)) (g.vertex v)).symm
  have e := sym (0,i) v
  simpa [vertex, relative, Matrix.mulVec_zero] using h.trans e

/-- Relative action on real cell displacements. -/
noncomputable def realRelative (i : I) (v : Cell d × I) : Cell d × I :=
  (g.realLinear v.1 + latticePoint (g.b v.2) - latticePoint (g.b i),g.φ v.2)

theorem realRelative_injective (i : I) : Function.Injective (g.realRelative i) := by
  rintro ⟨x,j⟩ ⟨y,k⟩ heq
  have hj : j = k := g.φ.injective (congrArg Prod.snd heq)
  subst k
  have hx : g.realLinear x + latticePoint (g.b j) - latticePoint (g.b i) =
      g.realLinear y + latticePoint (g.b j) - latticePoint (g.b i) := congrArg Prod.fst heq
  exact Prod.ext (g.realLinear.injective (add_right_cancel (sub_left_inj.mp hx))) rfl

theorem realRelative_embed_pair (i : I) (v : IntCell d × I) :
    g.realRelative i (latticePoint v.1,v.2) =
      (latticePoint (g.relative i v).1, (g.relative i v).2) := by
  obtain ⟨z,j⟩ := v
  exact Prod.ext (g.relative_embed i z j).symm rfl

theorem realRelative_mem (sym : PreservesAdjacency G g) (hd : 0 < d) (i : I)
    {v : Cell d × I} (hv : v ∈ (G.periodic hd).nbr i) :
    g.realRelative i v ∈ (G.periodic hd).nbr (g.φ i) := by
  obtain ⟨x,j⟩ := v
  obtain ⟨z,hz,rfl⟩ := (G.mem_periodic_nbr hd i x j).mp hv
  rw [g.realRelative_embed_pair i (z,j)]
  exact (G.mem_periodic_nbr_embed hd (g.φ i) _ _).mpr
    ((g.origin_relative_iff G sym i (z,j)).mpr hz)

/-- Exact bijection of finite occupied-neighbor subtypes. Surjectivity uses
the inverse over ℤ, so it does not silently enlarge to arbitrary real cells. -/
noncomputable def neighborEquiv (sym : PreservesAdjacency G g) (hd : 0 < d) (i : I) :
    {v // v ∈ (G.periodic hd).nbr i} ≃ {v // v ∈ (G.periodic hd).nbr (g.φ i)} := by
  classical
  refine Equiv.ofBijective (fun v => ⟨g.realRelative i v.1, g.realRelative_mem G sym hd i v.2⟩) ⟨?_,?_⟩
  · intro v w heq
    exact Subtype.ext (g.realRelative_injective i (congrArg Subtype.val heq))
  · rintro ⟨⟨x,j⟩,hx⟩
    obtain ⟨z,hz,hzx⟩ := (G.mem_periodic_nbr hd (g.φ i) x j).mp hx
    let u := (g.relativeEquiv i).symm (z,j)
    have hu : g.relative i u = (z,j) := (g.relativeEquiv i).apply_symm_apply (z,j)
    have hAdj : G.Adj (0,i) u := (g.origin_relative_iff G sym i u).mp (hu ▸ hz)
    refine ⟨⟨(latticePoint u.1,u.2), (G.mem_periodic_nbr_embed hd i _ _).mpr hAdj⟩, ?_⟩
    apply Subtype.ext
    change g.realRelative i (latticePoint u.1,u.2) = (x,j)
    rw [g.realRelative_embed_pair, hu, hzx]

theorem neighborEquiv_apply (sym : PreservesAdjacency G g) (hd : 0 < d) (i : I)
    (v : {v // v ∈ (G.periodic hd).nbr i}) :
    (g.neighborEquiv G sym hd i v).1 = g.realRelative i v.1 := rfl

variable [Fintype I]

/-- The label permutation includes exactly the original occupied labels,
and a bijection between the unused holding labels. -/
noncomputable def labelPermutation (sym : PreservesAdjacency G g) (hd : 0 < d) (i : I) :
    Equiv.Perm (Fin (2*(G.periodic hd).Δ)) :=
  paddedPermutation ((G.periodic hd).lab i) ((G.periodic hd).lab (g.φ i))
    (g.neighborEquiv G sym hd i)

theorem labelPermutation_apply (sym : PreservesAdjacency G g) (hd : 0 < d) (i : I)
    (v : {v // v ∈ (G.periodic hd).nbr i}) :
    g.labelPermutation G sym hd i ((G.periodic hd).lab i v) =
      (G.periodic hd).lab (g.φ i) (g.neighborEquiv G sym hd i v) :=
  paddedPermutation_apply _ _ _ _

theorem labelPermutation_unused (sym : PreservesAdjacency G g) (hd : 0 < d) (i : I)
    (l : Fin (2*(G.periodic hd).Δ)) (hl : l ∉ Set.range ((G.periodic hd).lab i)) :
    g.labelPermutation G sym hd i l ∉ Set.range ((G.periodic hd).lab (g.φ i)) :=
  paddedPermutation_unused _ _ _ _ hl

/-- Actual padded table symmetry: the table equation includes every
label (including none), and does not depend on the choice of lab. -/
noncomputable def tableSymmetry (sym : PreservesAdjacency G g) (hd : 0 < d) :
    TableSymmetry (G.periodic hd).table where
  A := g.realLinear
  b := fun i => latticePoint (g.b i)
  φ := g.φ
  ρ := g.labelPermutation G sym hd
  table i l := by
    classical
    let Γ := G.periodic hd
    have none_of_unused (k : I) (l' : Fin (2*Γ.Δ)) (hu : l' ∉ Set.range (Γ.lab k)) :
        Γ.table k l' = none := by
      cases h : Γ.table k l' with
      | none => rfl
      | some v =>
        obtain ⟨w,hw,_⟩ := Γ.table_eq_some.mp h
        exact False.elim (hu ⟨w,hw⟩)
    by_cases hl : l ∈ Set.range (Γ.lab i)
    · obtain ⟨v,rfl⟩ := hl
      rw [g.labelPermutation_apply G sym hd i v]
      have hs : Γ.table i (Γ.lab i v) = some v.1 :=
        Γ.table_eq_some.mpr ⟨v,rfl,rfl⟩
      let w := g.neighborEquiv G sym hd i v
      have ht : Γ.table (g.φ i) (Γ.lab (g.φ i) w) = some w.1 :=
        Γ.table_eq_some.mpr ⟨w,rfl,rfl⟩
      change Γ.table (g.φ i) (Γ.lab (g.φ i) w) = (Γ.table i (Γ.lab i v)).map _
      rw [hs,ht]
      rfl
    · have hs := none_of_unused i l hl
      have ht := none_of_unused (g.φ i) (g.labelPermutation G sym hd i l)
        (g.labelPermutation_unused G sym hd i l hl)
      change Γ.table (g.φ i) (g.labelPermutation G sym hd i l) = (Γ.table i l).map _
      rw [hs,ht]
      rfl

theorem tableSymmetry_linear (sym : PreservesAdjacency G g) (hd : 0 < d) :
    (g.tableSymmetry G sym hd).A = g.realLinear := rfl

theorem tableSymmetry_translation (sym : PreservesAdjacency G g) (hd : 0 < d) (i : I) :
    (g.tableSymmetry G sym hd).b i = latticePoint (g.b i) := rfl

theorem tableSymmetry_type (sym : PreservesAdjacency G g) (hd : 0 < d) :
    (g.tableSymmetry G sym hd).φ = g.φ := rfl

end AffineData
end ORRW.ManuscriptGeometry
