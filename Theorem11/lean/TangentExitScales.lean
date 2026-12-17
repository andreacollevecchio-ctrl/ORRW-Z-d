import TangentExitStopped

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling.TangentExit
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

noncomputable def cap (A r : ℝ) : ℕ := ⌈A*r^2⌉₊
noncomputable def err (A r : ℝ) : ℝ := (cap A r:ℝ)^(0.492:ℝ)
noncomputable def outer (r : ℝ) : ℝ := 63*r/4-2*r^(0.992:ℝ)
noncomputable def width (r : ℝ) : ℝ := r^(0.999:ℝ)

/-- Scale conditions only. They have no dependence on the underlying
probability space, the covariance, or the starting displacement. -/
def Fits (d : ℕ) (A r : ℝ) : Prop :=
  64 ≤ r ∧ 1 ≤ A ∧ err A r ≤ r^(0.992:ℝ) ∧
  (2*(63*r/4)^2/(r^(0.992:ℝ))^4 + 2/(r^(0.992:ℝ))^2)*
    (vectorNormalMoment d 4 * 1.21) ≤ 0.05

theorem fits_eventually (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ r : ℝ in atTop, Fits d A r := by
  filter_upwards [eventually_ge_atTop (64:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.008)).eventually_ge_atTop
      ((A+1)^(0.492:ℝ)),
    eventually_ge_atTop (10000*(vectorNormalMoment d 4*1.21))] with r big small bound
  have rp : 0 < r := by linarith
  have ap : 0 < A := by linarith
  have one : 1 ≤ r := by linarith
  refine ⟨big,hA,?_,?_⟩
  · have cm : (cap A r:ℝ) ≤ (A+1)*r^2 := by
      unfold cap
      have ceil := (Nat.ceil_lt_add_one (show 0 ≤ A*r^2 by positivity)).le
      nlinarith only [ceil,one]
    unfold err
    refine (Real.rpow_le_rpow (by positivity) cm (by norm_num : (0:ℝ) ≤ 0.492)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul rp.le]
    refine (mul_le_mul_of_nonneg_right small (by positivity)).trans ?_
    rw [← Real.rpow_add rp]
    norm_num
  · have h4 : r^3 ≤ (r^(0.992:ℝ))^4 := by
      rw [← Real.rpow_mul_natCast rp.le,← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    have h2 : r ≤ (r^(0.992:ℝ))^2 := by
      rw [← Real.rpow_mul_natCast rp.le]
      exact (Real.rpow_one r).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le one (by norm_num))
    have coeff : 2*(63*r/4)^2/(r^(0.992:ℝ))^4 + 2/(r^(0.992:ℝ))^2 ≤ 500/r := by
      refine (add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) h4)
        (div_le_div_of_nonneg_left (by norm_num) rp h2)).trans ?_
      rw [← le_sub_iff_add_le,div_sub_div_same,div_le_div_iff₀ (by positivity) rp]
      linarith only [show 0 ≤ r^3 by positivity]
    refine (mul_le_mul_of_nonneg_right coeff
      (mul_nonneg (vectorNormalMoment_nonneg d 4) (by norm_num))).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ rp]
    linarith only [bound]

theorem fits_eventually_nat (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, Fits d A n :=
  tendsto_natCast_atTop_atTop.eventually (fits_eventually d hA)

variable {A r : ℝ}

theorem Fits.cap_one (fit : Fits d A r) : 1 ≤ (cap A r:ℝ) := by
  have one : 1 ≤ r := by linarith only [fit.1]
  exact (one_le_mul_of_one_le_of_one_le fit.2.1 (one_le_pow₀ one)).trans (Nat.le_ceil _)

theorem Fits.margin (fit : Fits d A r) : r/2 < outer r := by
  have one : 1 ≤ r := by linarith only [fit.1]
  have le := Real.rpow_le_self_of_one_le one (by norm_num : (0.992:ℝ) ≤ 1)
  unfold outer
  linarith

end ORRW.Theorem11.Coupling.TangentExit
