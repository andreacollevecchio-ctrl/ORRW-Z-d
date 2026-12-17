import BrownianBallVolume
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
variable {Ξ : Type*} [MeasurableSpace Ξ]

def largeGridJump (B : OccupationBrownian d Ξ) (R : ℕ) (b : ℝ) : Set Ξ :=
  ⋃ j ∈ Finset.range (R^2), (Gk B 1 b j)ᶜ

theorem short_grid_step (B : OccupationBrownian d Ξ) {R j : ℕ} {b : ℝ} {z : Ξ}
    (good : z ∉ largeGridJump B R b) (hj : j < R^2) (y : Cell d) :
    dist (y+B.path ((j+1:ℕ):ℝ) z) (y+B.path j z) ≤ b := by
  have hg : z ∈ Gk B 1 b j := by
    by_contra bad
    exact good (Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,bad⟩)
  rw [dist_add_left,dist_eq_norm]
  exact hg 1 le_rfl

theorem largeGridJump_price (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    (R : ℕ) {b : ℝ} (bp : 0 < b) :
    B.law.real (largeGridJump B R b) ≤
      (R:ℝ)^2 * (2*d*Real.exp (-(5/(11*d:ℝ)*b^2))) := by
  haveI := B.probability
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun j _ => block_max_good B hd j 1 bp)).trans ?_
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_one,div_one,le_refl]

/-- A polynomially growing tolerance makes the absolute error negligible,
even after charging the entire volume of starting points and all R² steps. -/
theorem grid_jump_budget (hd : 1 ≤ d) {ε r p : ℝ} (ep : 0 < ε) (rp : 0 < r)
    (pp : 0 < p) :
    ∀ᶠ R : ℕ in atTop, ∀ l : ℕ, (R:ℝ)^r ≤ (l:ℝ) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (B : OccupationBrownian d Ω),
      B.law.real (largeGridJump B R (ε*l)) * ((R:ℝ)^d * cellUnitVol d) ≤ p := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  let α := 5/(11*d:ℝ)
  have ap : 0 < α := by unfold α; positivity
  have vp := cellUnitVol_pos d
  let D := 2*(d:ℝ)*cellUnitVol d
  have dp' : 0 < D := by unfold D; positivity
  have lim := (bernsteinTail ((d+2:ℕ):ℝ) (r*2) (α*ε^2) (by positivity) (by positivity)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, lim.eventually_le_const (div_pos pp dp')] with R big low
  intro l grow Ω _ B
  have hR : (0:ℝ) < R := by exact_mod_cast big
  have hl := (Real.rpow_pos_of_pos hR r).trans_le grow
  simp only [Function.comp_apply,Real.rpow_natCast] at low
  have exponent : -(α * (ε*l)^2) ≤ -(α*ε^2)*(R:ℝ)^(r*2) := by
    rw [Real.rpow_mul hR.le,Real.rpow_two,mul_pow,← mul_assoc, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.rpow_nonneg hR.le _) grow 2) (by positivity))
  have small := (Real.exp_le_exp.mpr exponent)
  calc
    _ ≤ ((R:ℝ)^2 * (2*d*Real.exp (-(α*ε^2)*(R:ℝ)^(r*2)))) * ((R:ℝ)^d * cellUnitVol d) :=
      mul_le_mul_of_nonneg_right ((largeGridJump_price B hd R (mul_pos ep hl)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small (by positivity)) (by positivity)))
        (by positivity)
    _ = ((R:ℝ)^(d+2) * Real.exp (-(α*ε^2)*(R:ℝ)^(r*2))) * D := by
          rw [pow_add]; unfold D; ring
    _ ≤ p := (le_div_iff₀ dp').mp low
end ORRW.Theorem11.Coupling
