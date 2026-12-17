import JumpSingleWindows
import JumpEndpointCovariance

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum
open ORRW.Theorem11.GridCoupling.GenuineJump
variable {d : ℕ} [NeZero d]

/-- The one-path input at the jump clock. Its scale cutoff and constants can
be fixed before the reinforcement parameter and the coordinate. -/
def JumpWindowEstimate (a : ℝ≥0∞) (ha : a≤1) (C B : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n, n₀ ≤ n → (iid (choiceLaw (d := d) a ha) n).real
    {w | ¬singleJumpWindows a ha n (freshH n) (C * Real.log n) (List.ofFn w)} ≤ B / (n:ℝ)^2

private theorem retry_scales :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
      2*((freshH n:ℝ)+1)*((⌈(n:ℝ)^(0.003:ℝ)⌉₊:ℝ)+1) ≤ (n:ℝ)^(0.06:ℝ) ∧
      Real.exp (-(n:ℝ)^(0.002:ℝ)) ≤ 1/(n:ℝ)^2 := by
  filter_upwards [retryErrorBudget 1 (by norm_num) 0,retryPolynomialFailure,eventually_ge_atTop 1]
    with n budget tail hn
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have pos : (0:ℝ)<n := by linarith
  refine ⟨hn,?_,?_⟩
  · have fit := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (0.05:ℝ)≤0.06)
    simp only [Nat.cast_zero,add_zero,mul_one] at budget
    apply le_trans _ fit
    simpa only [freshH,add_comm (1:ℝ)] using budget.le
  · apply tail.trans
    have le := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (-450:ℝ)≤ -2)
    simpa [Real.rpow_neg pos.le,Real.rpow_two,one_div] using le

/-- Uniform in the splice point, the coordinate, and the reinforcement.
The probability of exceptional windows is the only probabilistic assumption. -/
theorem directJumpTail_of_single_windows (C B : ℝ) (hC : 0≤C) (hB : 0≤B) (n₀ : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ (a : ℝ≥0∞) (ha : a≤1),
      1/2≤a.toReal → 8*(1-a.toReal)*C ≤ 0.001 →
      JumpWindowEstimate (d := d) a ha C B n₀ → ∀ l : Fin d, DirectJumpTail a ha l 1 D := by
  obtain ⟨n₁,scale⟩ := eventually_atTop.1 retry_scales
  let nmin := max n₀ n₁
  let D := (nmin:ℝ)^2 + 2*B + 1
  have d0 : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D,d0,?_⟩
  intro a ha half small windows l i j hi hj
  let n := i+j
  have hn : 1 ≤ n := by dsimp [n]; omega
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have sqpos : 0 < (n:ℝ)^2 := by positivity
  by_cases big : nmin ≤ n
  · have fit := scale n ((le_max_right n₀ n₁).trans big)
    have cost : 0 ≤ C*Real.log n := mul_nonneg hC (Real.log_nonneg one)
    let V := C * Real.log n
    let N := ⌈(n:ℝ)^(0.003:ℝ)⌉₊
    have hp : 0 < freshH n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos pos _)
    have ap : 0 < a := by
      by_contra! h; have z := nonpos_iff_eq_zero.mp h; simp [z] at half; linarith
    have bound := directJumpError_retry_bound a ha ap half l i j (freshH n) N (2*V) (by dsimp [V]; positivity)
    have pair := jump_pair_exception (d := d) a ha i j (freshH n) hp V
    have win := windows n ((le_max_left n₀ n₁).trans big)
    have weak : (n:ℝ)^(-0.001:ℝ) ≤ Real.exp (-(4*(1-a.toReal)*(2*V))) := by
      rw [Real.rpow_def_of_pos pos]
      apply Real.exp_le_exp.mpr
      have paid := mul_le_mul_of_nonneg_right small (Real.log_nonneg one)
      dsimp [V]; linarith only [paid]
    have a1 : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
    have q0 : 0 ≤ 1-Real.exp (-(4*(1-a.toReal)*(2*V))) := sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr a1)) (mul_nonneg (by norm_num) cost))))
    have q1 : 1-Real.exp (-(4*(1-a.toReal)*(2*V))) ≤ 1 := by linarith [Real.exp_pos (-(4*(1-a.toReal)*(2*V)))]
    have power : (1-Real.exp (-(4*(1-a.toReal)*(2*V))))^(N+1) ≤ 1/(n:ℝ)^2 := by
      calc
        _ ≤ (1-Real.exp (-(4*(1-a.toReal)*(2*V))))^N := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg q0 N) q1
        _ ≤ (1-(n:ℝ)^(-0.001:ℝ))^N := pow_le_pow_left₀ q0 (by linarith) _
        _ ≤ _ := (retryFailureExponent n hn).trans fit.2.2
    have incl : {v : Fin (i+j) → JumpRow d | 1*(n:ℝ)^(0.06:ℝ) < |directJumpError l i j v|} ⊆
        {v | 2*((freshH n:ℝ)+1)*(N+1:ℝ) < |directJumpError l i j v|} := by
      intro v bad
      exact lt_of_le_of_lt fit.2.1 (by simpa only [one_mul,Set.mem_setOf_eq] using bad)
    apply (measureReal_mono incl (measure_ne_top _ _)).trans
    apply bound.trans
    have win' := pair.trans (mul_le_mul_of_nonneg_left win (by norm_num))
    calc
      _ ≤ 2*(B/(n:ℝ)^2) + 1/(n:ℝ)^2 := add_le_add win' power
      _ ≤ D/(n:ℝ)^2 := by rw [mul_div_assoc',←add_div]; apply div_le_div_of_nonneg_right _ sqpos.le; dsimp [D]; nlinarith [sq_nonneg (nmin:ℝ)]
  · apply measureReal_le_one.trans
    change 1 ≤ D/(n:ℝ)^2
    apply (le_div_iff₀ sqpos).mpr
    have fit : (n:ℝ) ≤ nmin := by exact_mod_cast le_of_lt (lt_of_not_ge big)
    dsimp [D]; nlinarith [sq_le_sq' (by linarith : -(nmin:ℝ)≤n) fit]

#print axioms directJumpTail_of_single_windows
end ORRW.FreshLatticeSymmetry.NN
