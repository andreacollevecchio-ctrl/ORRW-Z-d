import FineFirstExit
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

/-- The long comparison applies from h², where h = ⌈R^(3/4)⌉.
The error of using the short comparison through h² is paid once. -/
noncomputable def bandStart (R : ℕ) : ℕ := ⌈(R:ℝ)^(0.75:ℝ)⌉₊

theorem bandStart_lower (R : ℕ) : (R:ℝ)^(1.5:ℝ) ≤ ((bandStart R^2:ℕ):ℝ) := by
  rw [Nat.cast_pow]
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) R) (0.75:ℝ))
    (Nat.le_ceil _) 2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)] at h
  unfold bandStart
  norm_num at h ⊢
  exact h

theorem bandStart_range {d R : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ R) :
    rScale d R ≤ bandStart R ∧ bandStart R ≤ R := by
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have one : (1:ℝ) ≤ R := by exact_mod_cast hr
  constructor
  · apply Nat.ceil_mono
    apply Real.rpow_le_rpow_of_exponent_le one
    unfold eta
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · apply Nat.ceil_le.mpr
    exact (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (0.75:ℝ) ≤ 1)).trans
      (Real.rpow_one _).le

theorem bandStart_small {ξ : ℝ} (hx : 0 < ξ) (C : ℝ) (hc : 1 ≤ C) :
    ∀ᶠ R : ℕ in atTop, C * (bandStart R : ℝ) ≤ ξ*R := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.25)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually_ge_atTop (2*C/ξ),eventually_ge_atTop 1] with R big one
  have one' : (1:ℝ) ≤ R := by exact_mod_cast one
  have rp : (0:ℝ) < R := by linarith
  have lim : (bandStart R:ℝ) ≤ 2*(R:ℝ)^(0.75:ℝ) := by
    unfold bandStart
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg rp.le (0.75:ℝ)),
      Real.one_le_rpow one' (by norm_num : (0:ℝ) ≤ 0.75)]
  have b : 2*C ≤ (R:ℝ)^(0.25:ℝ)*ξ := (div_le_iff₀ hx).mp big
  have e : (R:ℝ)^(0.25:ℝ)*(R:ℝ)^(0.75:ℝ) = R := by rw [← Real.rpow_add rp]; norm_num
  linarith only [mul_le_mul_of_nonneg_left lim (show 0 ≤ C by linarith),
    mul_le_mul_of_nonneg_right b (Real.rpow_nonneg rp.le (0.75:ℝ)),congrArg (ξ*·) e]

theorem bandStart_cost {d : ℕ} (hd : 1 ≤ d) {ξ p : ℝ} (hx : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ R : ℕ in atTop, let n := ((bandStart R^2:ℕ):ℝ)
      n^(0.492:ℝ) ≤ ξ*R ∧
        n^(-6:ℝ) + 2*d*Real.exp (-(5/(11*d)*((ξ*R)^2/n))) ≤ p/8 := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have cp : (0:ℝ) < 5/(11*d) := by positivity
  have dec := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop cp))
  have small := dec.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < p/16/(2*d)))
  obtain ⟨C,hC,exp⟩ := (eventually_ge_atTop (1:ℝ) |>.and small).exists
  have tail := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<6)).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < p/16))
  obtain ⟨M,mass⟩ := eventually_atTop.mp tail
  filter_upwards [bandStart_small hx C hC,eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1.5)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop M] with R fit one huge
  intro n
  have nr : M ≤ n := le_trans huge (bandStart_lower R)
  have oneR : (1:ℝ) ≤ R := by exact_mod_cast one
  have hn : 1 ≤ n := (Real.one_le_rpow oneR (by norm_num : (0:ℝ) ≤ 1.5)).trans (bandStart_lower R)
  have np : 0 < n := by linarith
  have nb : n = (bandStart R:ℝ)^2 := Nat.cast_pow ..
  have nc : C ≤ (ξ*R)^2/n := by
    rw [le_div_iff₀ np,nb]
    have sq := pow_le_pow_left₀ (show 0 ≤ C * (bandStart R:ℝ) by positivity) fit 2
    rw [mul_pow] at sq
    exact (mul_le_mul_of_nonneg_right (by nlinarith : C ≤ C^2) (sq_nonneg _)).trans sq
  constructor
  · have h := Real.rpow_le_rpow_of_exponent_le hn (show (0.492:ℝ) ≤ 1/2 by norm_num)
    rw [nb,← Real.rpow_natCast_mul (Nat.cast_nonneg _) _ (1/2:ℝ)] at h
    rw [show ((2:ℕ):ℝ)*(1/2:ℝ) = 1 by norm_num,Real.rpow_one] at h
    rw [nb]
    exact h.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) hC).trans fit)
  · have small' : Real.exp (-(5/(11*d)*C)) < p/16/(2*d) := exp
    have t : n^(-6:ℝ) < p/16 := mass _ nr
    have dec' := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left nc cp.le))
    linarith only [t,(lt_div_iff₀ (by positivity : (0:ℝ)<2*d)).mp (dec'.trans_lt small')]

end ORRW.Theorem11.Coupling.OuterEntrance
