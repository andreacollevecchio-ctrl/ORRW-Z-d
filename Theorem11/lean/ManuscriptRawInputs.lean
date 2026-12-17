import ManuscriptGeometry
import Mathlib.Data.Set.Card

/-! Direct constructors from the exact bounded-degree and determinant ±1
hypotheses in ORRW.tex, and the equivalence of origin finiteness with
uniform bounded degree for finite types. -/
open Set
open scoped Classical Matrix
namespace ORRW.ManuscriptGeometry
variable {d : ℕ} {I F : Type*}

namespace ManuscriptGraph

/-- The manuscript's raw adjacency relation, translation rule and literal
uniform finite degree bound give the graph input, without additional hypotheses. -/
def ofBoundedDegree (Adj : (IntCell d × I) → (IntCell d × I) → Prop)
    (symm : Symmetric Adj) (loopless : Irreflexive Adj)
    (translate : ∀ (v w : IntCell d × I) (z : IntCell d),
      Adj v w → Adj (v.1+z,v.2) (w.1+z,w.2))
    (D : ℕ) (bounded : ∀ v, {w | Adj v w}.encard ≤ D)
    (connected : ∀ v w, Relation.ReflTransGen Adj v w) : ManuscriptGraph d I where
  Adj := Adj
  symmetric := symm
  loopless := loopless
  translate := translate
  finiteNbr i := Set.finite_of_encard_le_coe (bounded (0,i))
  connected := connected

/-- Conversely, local finiteness at the finitely many origin types and
translation invariance give a uniform finite degree bound. -/
theorem bounded_degree [Fintype I] (G : ManuscriptGraph d I) :
    ∃ D : ℕ, ∀ v, {w | G.Adj v w}.encard ≤ D := by
  classical
  let D := Finset.univ.sup (fun i => (G.finiteNbr i).toFinset.card)
  refine ⟨D, fun v => ?_⟩
  let f := fun w : IntCell d × I => (w.1-v.1,w.2)
  have hm : MapsTo f {w | G.Adj v w} {w | G.Adj (0,v.2) w} :=
    fun w hw => (G.adj_origin_iff v w).mp hw
  have hi : InjOn f {w | G.Adj v w} := by
    intro x _ y _ heq
    change (x.1-v.1,x.2) = (y.1-v.1,y.2) at heq
    have h₁ : x.1 - v.1 = y.1 - v.1 := congrArg (fun p : IntCell d × I => p.1) heq
    have h₂ := congrArg (fun p : IntCell d × I => p.2) heq
    exact Prod.ext (sub_left_inj.mp h₁) h₂
  calc
    {w | G.Adj v w}.encard ≤ {w | G.Adj (0,v.2) w}.encard :=
      Set.encard_le_encard_of_injOn hm hi
    _ = ↑(G.finiteNbr v.2).toFinset.card := (G.finiteNbr v.2).encard_eq_coe_toFinset_card
    _ ≤ D := by exact_mod_cast (Finset.le_sup (f := fun i => (G.finiteNbr i).toFinset.card) (Finset.mem_univ v.2))

end ManuscriptGraph

namespace AffineData

theorem det_iff (A : Matrix (Fin d) (Fin d) ℤ) :
    IsUnit A.det ↔ A.det = 1 ∨ A.det = -1 := Int.isUnit_iff

def ofDet (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det = 1 ∨ A.det = -1)
    (b : I → IntCell d) (φ : Equiv.Perm I) : AffineData d I :=
  ⟨A, (det_iff A).mpr hA, b, φ⟩

end AffineData

namespace SymmetryFamily

/-- Assemble the family directly from the manuscript matrices, shift
vectors, and type permutations, with adjacency iff and common fixed vectors
stated in the original coordinates. -/
noncomputable def ofMatrices (G : ManuscriptGraph d I)
    (A : F → Matrix (Fin d) (Fin d) ℤ)
    (b : F → I → IntCell d) (φ : F → Equiv.Perm I)
    (det : ∀ f, (A f).det = 1 ∨ (A f).det = -1)
    (sym : ∀ (f : F) (v w : IntCell d × I),
      G.Adj (A f *ᵥ v.1 + b f v.2, φ f v.2)
        (A f *ᵥ w.1 + b f w.2, φ f w.2) ↔ G.Adj v w)
    (fixed : ∀ u : Fin d → ℝ,
      (∀ f, (Int.castRingHom ℝ).mapMatrix (A f) *ᵥ u = u) → u = 0) :
    SymmetryFamily G F where
  maps f := AffineData.ofDet (A f) (det f) (b f) (φ f)
  preserves := sym
  fixed := fixed

end SymmetryFamily

open ORRW.Theorem11.Coupling ORRW.Theorem11.JumpClock
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum

/-- Joint geometry conclusion directly from the raw manuscript hypotheses.
In particular no hidden finite-neighbor, label, fixed-space, or
connectivity premise is left to the caller. -/
theorem raw_all_geometry_inputs [Fintype I] [Nonempty I]
    (hd : 0 < d)
    (Adj : (IntCell d × I) → (IntCell d × I) → Prop)
    (symm : Symmetric Adj) (loopless : Irreflexive Adj)
    (translate : ∀ (v w : IntCell d × I) (z : IntCell d),
      Adj v w → Adj (v.1+z,v.2) (w.1+z,w.2))
    (D : ℕ) (bounded : ∀ v, {w | Adj v w}.encard ≤ D)
    (connected : ∀ v w, Relation.ReflTransGen Adj v w)
    (A : F → Matrix (Fin d) (Fin d) ℤ)
    (b : F → I → IntCell d) (φ : F → Equiv.Perm I)
    (det : ∀ f, (A f).det = 1 ∨ (A f).det = -1)
    (sym : ∀ (f : F) (v w : IntCell d × I),
      Adj (A f *ᵥ v.1 + b f v.2, φ f v.2)
        (A f *ᵥ w.1 + b f w.2, φ f w.2) ↔ Adj v w)
    (fixed : ∀ u : Fin d → ℝ,
      (∀ f, (Int.castRingHom ℝ).mapMatrix (A f) *ᵥ u = u) → u = 0) :
    let G := ManuscriptGraph.ofBoundedDegree Adj symm loopless translate D bounded connected
    let Γ := G.periodic hd
    2*Γ.Δ ≠ 0 ∧ Nonempty (Geometry F Γ.table) ∧
      LatticeConnected Γ.table ∧ LatticeTable Γ.table ∧
      (∀ i x j, (x,j) ∈ Γ.nbr i → (-x,i) ∈ Γ.nbr j) := by
  intro G Γ
  exact G.all_geometry_inputs hd (SymmetryFamily.ofMatrices G A b φ det sym fixed)

end ORRW.ManuscriptGeometry
