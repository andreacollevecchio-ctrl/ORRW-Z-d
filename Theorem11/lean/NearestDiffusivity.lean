import NearestScalarCompactLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.ClippedJumpClock ORRW.JumpClockTimeChange
local instance (H : ℝ) (d : ℕ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) (d : ℕ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

/-- Nearest-neighbour diffusivity and the second moment of the genuine walk.
The real cutoff and the dimension-specific error constant precede a.
The only input beyond the dimension is existence of the child-policy induction. -/
theorem nearest_genuine_diffusivity_of_child_induction (d : ℕ) (hd : 4≤d) :
    letI : NeZero d := ⟨by omega⟩
    nearestChildInduction d →
    ∃ (aG D : ℝ), 0<aG ∧ aG<1 ∧ 0≤D ∧ ∀ a : ℝ, aG≤a → ∀ ha : a≤1,
      let α := ENNReal.ofReal a
      let hα : α≤1 := by simpa [α] using (ENNReal.ofReal_le_ofReal ha)
      ∃ σ : ℝ, 0<σ ∧ 0.9/d≤σ^2 ∧ σ^2≤1.1/d ∧ (a=1 → σ^2=1/(d:ℝ)) ∧
        (σ^2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
        (∀ n : ℕ, 1≤n → ∀ j : Fin d,
          |(∫ ω, (W d n ω j)^2 ∂law d α hα) - n*σ^2| ≤ D*(n:ℝ)^(0.56:ℝ)) ∧
        ∀ (H : ℝ) (hH : 0<H), Tendsto (signedJumpPolygonLawOn (d := d) α hα H) atTop
          (𝓝 (jumpBrownianLaw H hH (σ^2 • (1 : Matrix (Fin d) (Fin d) ℝ)))) := by
  letI : NeZero d := ⟨by omega⟩
  intro child
  obtain ⟨c,_,D,half,lt,_,D0,go⟩ := nearest_scalar_variance_and_compact_limits hd child
  have fin : c≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top lt.le
  have pos : 0<c := (by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le half
  refine ⟨c.toReal,D,ENNReal.toReal_pos pos.ne' fin,?_,D0,?_⟩
  · simpa using (ENNReal.toReal_lt_toReal fin ENNReal.one_ne_top).mpr lt
  intro a low ha α hα
  have close : c≤α := by
    rw [← ENNReal.ofReal_toReal fin]
    exact ENNReal.ofReal_le_ofReal low
  obtain ⟨_,_,q,θ,_,_,_,_,lo,hi,one,err,V,_,_,_,limits⟩ := go α hα close
  have qpos : 0<q := (div_pos (by norm_num : (0:ℝ)<0.9) (Nat.cast_pos.mpr (by omega : 0<d))).trans_le lo
  refine ⟨Real.sqrt q,Real.sqrt_pos.mpr qpos,?_⟩
  rw [Real.sq_sqrt qpos.le]
  refine ⟨lo,hi,?_,?_,fun n hn j => err n j hn,?_⟩
  · intro eq
    exact one (by simp [α,eq])
  · simpa only [inv_inv] using jump_covariance_posdef (1 : Matrix (Fin d) (Fin d) ℝ)
      Matrix.PosDef.one q⁻¹ (inv_pos.mpr qpos)
  · intro H hH
    simpa only [jumpBrownianLaw,scalar_brownian_root q qpos.le] using (limits H hH).2.2.2

end ORRW.FreshLatticeSymmetry.NN
