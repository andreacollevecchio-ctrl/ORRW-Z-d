import PeriodicCovariance

/-! Integer affine data and their exact real Euclidean coordinate action. -/
open scoped Matrix
namespace ORRW.ManuscriptGeometry
open ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum

abbrev IntCell (d : ℕ) := Fin d → ℤ

variable {d : ℕ} {I : Type*}

/-- The manuscript's linear integer matrix, type-dependent translation
and permutation. IsUnit det over ℤ is exactly determinant ±1. -/
structure AffineData (d : ℕ) (I : Type*) where
  A : Matrix (Fin d) (Fin d) ℤ
  unimodular : IsUnit A.det
  b : I → IntCell d
  φ : Equiv.Perm I

theorem embed_injective (d : ℕ) : Function.Injective (latticePoint (d := d)) := by
  intro x y h
  funext j
  have hj : (x j : ℝ) = (y j : ℝ) := congrArg (fun v : Cell d => v j) h
  exact_mod_cast hj

theorem embed_add (x y : IntCell d) :
    latticePoint (x+y) = latticePoint x + latticePoint y := by
  ext j
  simp [latticePoint]

theorem embed_sub (x y : IntCell d) :
    latticePoint (x-y) = latticePoint x - latticePoint y := by
  ext j
  simp [latticePoint]

theorem embed_neg (x : IntCell d) :
    latticePoint (-x) = -latticePoint x := by
  simpa using embed_sub (0 : IntCell d) x

namespace AffineData

variable (g : AffineData d I)

noncomputable def intLinear : IntCell d ≃ IntCell d where
  toFun x := g.A *ᵥ x
  invFun x := g.A⁻¹ *ᵥ x
  left_inv x := by
    change g.A⁻¹ *ᵥ (g.A *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ g.unimodular, Matrix.one_mulVec]
  right_inv x := by
    change g.A *ᵥ (g.A⁻¹ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ g.unimodular, Matrix.one_mulVec]

noncomputable def realMatrix : Matrix (Fin d) (Fin d) ℝ :=
  (Int.castRingHom ℝ).mapMatrix g.A

theorem real_det_unit : IsUnit g.realMatrix.det := by
  rw [realMatrix, ← (Int.castRingHom ℝ).map_det]
  exact g.unimodular.map (Int.castRingHom ℝ)

/-- Use the checked invertible real coordinate change, without orthogonality. -/
noncomputable def realLinear : Cell d ≃L[ℝ] Cell d :=
  matrixCellEquiv g.realMatrix g.real_det_unit

theorem realLinear_apply (x : Cell d) :
    g.realLinear x = Matrix.toEuclideanLin g.realMatrix x := rfl

theorem realLinear_embed (x : IntCell d) :
    g.realLinear (latticePoint x) = latticePoint (g.A *ᵥ x) := by
  rw [realLinear_apply, Matrix.toEuclideanLin_apply]
  ext j
  simp [realMatrix, latticePoint, Matrix.mulVec, dotProduct]

/-- The actual affine action on vertices. -/
def vertex (v : IntCell d × I) : IntCell d × I :=
  (g.A *ᵥ v.1 + g.b v.2, g.φ v.2)

/-- Unimodularity and a type permutation make the manuscript vertex map bijective. -/
noncomputable def vertexEquiv : (IntCell d × I) ≃ (IntCell d × I) where
  toFun := g.vertex
  invFun v := (g.intLinear.symm (v.1 - g.b (g.φ.symm v.2)), g.φ.symm v.2)
  left_inv v := by
    obtain ⟨x,j⟩ := v
    apply Prod.ext
    · change g.intLinear.symm (g.A *ᵥ x + g.b j - g.b (g.φ.symm (g.φ j))) = x
      rw [Equiv.symm_apply_apply, add_sub_cancel_right]
      exact Equiv.symm_apply_apply g.intLinear x
    · exact Equiv.symm_apply_apply g.φ j
  right_inv v := by
    obtain ⟨x,j⟩ := v
    apply Prod.ext
    · change g.intLinear (g.intLinear.symm (x - g.b (g.φ.symm j))) + g.b (g.φ.symm j) = x
      rw [Equiv.apply_symm_apply, sub_add_cancel]
    · exact Equiv.apply_symm_apply g.φ j

theorem vertex_bijective : Function.Bijective g.vertex :=
  g.vertexEquiv.bijective

/-- The relative action on the neighbor displacement at source type i. -/
def relative (i : I) (v : IntCell d × I) : IntCell d × I :=
  (g.A *ᵥ v.1 + g.b v.2 - g.b i, g.φ v.2)

noncomputable def relativeEquiv (i : I) : (IntCell d × I) ≃ (IntCell d × I) where
  toFun := g.relative i
  invFun v := (g.intLinear.symm (v.1 - g.b (g.φ.symm v.2) + g.b i), g.φ.symm v.2)
  left_inv v := by
    obtain ⟨x,j⟩ := v
    apply Prod.ext
    · change g.intLinear.symm (g.A *ᵥ x + g.b j - g.b i - g.b (g.φ.symm (g.φ j)) + g.b i) = x
      rw [Equiv.symm_apply_apply]
      have h : g.A *ᵥ x + g.b j - g.b i - g.b j + g.b i = g.intLinear x := by
        change _ = g.A *ᵥ x
        abel
      rw [h, Equiv.symm_apply_apply]
    · exact Equiv.symm_apply_apply g.φ j
  right_inv v := by
    obtain ⟨x,j⟩ := v
    apply Prod.ext
    · change g.A *ᵥ (g.intLinear.symm (x - g.b (g.φ.symm j) + g.b i)) +
        g.b (g.φ.symm j) - g.b i = x
      change g.intLinear (g.intLinear.symm _) + _ - _ = _
      rw [Equiv.apply_symm_apply]
      abel
    · exact Equiv.apply_symm_apply g.φ j

/-- Real relative displacement matches the exact integer displacement,
including both type-dependent shifts. -/
theorem relative_embed (i : I) (z : IntCell d) (j : I) :
    latticePoint (g.relative i (z,j)).1 =
      g.realLinear (latticePoint z) + latticePoint (g.b j) - latticePoint (g.b i) := by
  change latticePoint (g.A *ᵥ z + g.b j - g.b i) = _
  rw [embed_sub, embed_add, realLinear_embed]

/-- Common fixed vectors stated on coordinate vectors (as in the manuscript)
give precisely the required zero fixed subspace in Cell d. -/
theorem fixed_cell_zero {F : Type*} (gs : F → AffineData d I)
    (fixed : ∀ u : Fin d → ℝ, (∀ f, (gs f).realMatrix *ᵥ u = u) → u = 0)
    (v : Cell d) (hv : ∀ f, (gs f).realLinear v = v) : v = 0 := by
  let e := WithLp.equiv 2 (Fin d → ℝ)
  apply e.injective
  apply fixed
  intro f
  rw [← Matrix.piLp_equiv_toEuclideanLin_apply, ← realLinear_apply, hv]

end AffineData
end ORRW.ManuscriptGeometry
