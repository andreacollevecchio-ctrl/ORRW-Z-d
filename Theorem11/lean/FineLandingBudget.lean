import FineLandingPrice
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

/-- The cutoff depends only on the dimension, the cover bound and the
requested coefficient. The duration multiplier will be chosen separately. -/
theorem unitCost_small (hd : 1 ≤ d) (m : ℕ) {p : ℝ} (pp : 0 < p) :
    ∀ᶠ l : ℕ in atTop, unitCost d m l ≤ p := by
  let C := 2*(d:ℝ)*m*26^d*cellUnitVol d
  have c0 : 0 ≤ C := by
    have := cellUnitVol_pos d
    unfold C
    positivity
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  let α := 5/(11*d:ℝ)/16
  have ap : 0 < α := by unfold α; positivity
  have lim := (bernsteinTail (d:ℝ) 2 α (by norm_num) ap).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_le_const (div_pos pp (show 0 < C+1 by positivity))] with l small
  simp only [Function.comp_apply,Real.rpow_natCast,Real.rpow_two] at small
  have e : unitCost d m l = ((l:ℝ)^d * Real.exp (-α*(l:ℝ)^2))*C := by
    unfold unitCost
    rw [show -(5 / (11 * (d:ℝ)) * ((l:ℝ)/4)^2) = -α*(l:ℝ)^2 by unfold α; ring, mul_pow]
    unfold C
    ring
  rw [e]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity)).trans ((le_div_iff₀ (by positivity)).mp small)

theorem order_one (hd : 4 ≤ d) {k l : ℕ} (kp : 1 ≤ k) (lp : 1 ≤ l) :
    1 ≤ (k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) := by
  have dp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have exp : 0 ≤ 1-2/(d:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < d)]
    linarith
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast kp) exp)
    (one_le_pow₀ (by exact_mod_cast lp))

theorem rejected_budget (hd : 4 ≤ d) {m l k : ℕ} (lp : 1 ≤ l) (kp : 1 ≤ k)
    {p : ℝ} (pp : 0 < p) (small : unitCost d m l ≤ p) (a : ℕ) :
    (((a*l)^2:ℕ):ℝ) * unitCost d m l ≤
      p*(k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) * ((a*l:ℕ):ℝ)^2 := by
  rw [Nat.cast_pow,mul_comm _ (unitCost ..),mul_assoc p _ ((l:ℝ)^(d-2))]
  exact mul_le_mul_of_nonneg_right
    (small.trans (le_mul_of_one_le_right pp.le (order_one hd kp lp))) (sq_nonneg _)
end FineBridge
end ORRW.Theorem11.Coupling
