import DirectedTubeLaw
import PolicyRetryAtGreenScale
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}
local notation "Row" => Rows I L

/-- One near-one interval. Half of the small exponent pays for the fixed
tube probability, half pays for asking the two walks to agree. -/
theorem directed_price (p K Cg : ℝ) (pp : 0 < p) (cg : 0 ≤ Cg) :
    ∃ a₀ : ℝ, 1/2 ≤ a₀ ∧ a₀ < 1 ∧ ∀ᶠ r : ℕ in atTop,
    ∀ a : ℝ, a₀ ≤ a → a ≤ 1 → ∀ V : ℝ, V ≤ K*Real.log r →
      (r:ℝ)^(-0.0001:ℝ) ≤ p*Real.exp (-(2*(1-a)*Cg*V/p)) := by
  obtain ⟨a₀,half,lt,cut⟩ := policy_retry_cutoff (2*Cg*|K|/p) 0.00005
    (by positivity) (by norm_num)
  refine ⟨a₀,half,lt,?_⟩
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.00005)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_ge_atTop p⁻¹,eventually_ge_atTop 1] with r large hr
  intro a low high V bound
  have rp : (0:ℝ)<r := by exact_mod_cast hr
  have r1 : (1:ℝ)≤r := by exact_mod_cast hr
  have weight : p⁻¹≤(r:ℝ)^(0.00005:ℝ) := large
  have factor : 1≤p*(r:ℝ)^(0.00005:ℝ) :=
    (mul_inv_cancel₀ pp.ne').symm.le.trans (mul_le_mul_of_nonneg_left weight pp.le)
  have nonneg := Real.log_nonneg r1
  have nv := bound.trans (mul_le_mul_of_nonneg_right (le_abs_self K) nonneg)
  have cost : 2*(1-a)*Cg*V/p ≤ 0.00005*Real.log r := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left nv
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr high)) cg)) pp.le) ?_
    exact le_trans (le_of_eq (by ring : 2*(1-a)*Cg*(|K| *Real.log r)/p =
      ((1-a)*(2*Cg*|K|/p))*Real.log r)) (mul_le_mul_of_nonneg_right (cut a low) nonneg)
  have pen : (r:ℝ)^(-0.00005:ℝ) ≤ Real.exp (-(2*(1-a)*Cg*V/p)) := by
    rw [Real.rpow_def_of_pos rp]
    apply Real.exp_le_exp.mpr
    linarith only [cost]
  calc
    _ ≤ (p*(r:ℝ)^(0.00005:ℝ))*(r:ℝ)^(-0.0001:ℝ) := by
      simpa using mul_le_mul_of_nonneg_right factor (Real.rpow_nonneg rp.le (-0.0001:ℝ))
    _ = p*(r:ℝ)^(-0.00005:ℝ) := by rw [mul_assoc,← Real.rpow_add rp]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left pen pp.le
end OuterEntrance
end ORRW.Theorem11.Coupling
