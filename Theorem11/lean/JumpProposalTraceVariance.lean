import JumpTickTraceTransfer

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal BigOperators
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11 ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum
variable {d : ℕ} [NeZero d]

private theorem width_ratio : (1.02:ℝ) ≤ (3:ℝ)^(0.035:ℝ) ∧ (3:ℝ)^(0.035:ℝ) ≤ 1.25 := by
  have poweq : ((3:ℝ)^(0.035:ℝ))^200 = 3^7 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · by_contra! lt
    have h := pow_lt_pow_left₀ lt (Real.rpow_nonneg (by norm_num) _) (by norm_num : 200 ≠ 0)
    rw [poweq] at h
    norm_num at h
  · by_contra! lt
    have h := pow_lt_pow_left₀ lt (by norm_num : (0:ℝ)≤1.25) (by norm_num : 200 ≠ 0)
    rw [poweq] at h
    norm_num at h

private theorem horizon_sizes :
    ∀ᶠ n : ℕ in atTop, 1≤n ∧ freshH n ≤ n ∧ freshH (3*n) ≤ n ∧
      3*freshH (3*n) ≤ 4*freshH n ∧
      freshH (3*n)+freshH n ≤ 300*(freshH (3*n)+1-freshH n) := by
  have big := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.035)).comp tendsto_natCast_atTop_atTop
  have sep := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.965)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,big.eventually_ge_atTop 100,sep.eventually_ge_atTop 2] with n hn h100 h2
  let x := (n:ℝ)^(0.035:ℝ)
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have x100 : 100 ≤ x := h100
  have slope : 2*x ≤ (n:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show 2≤(n:ℝ)^(0.965:ℝ) from h2) (show 0≤x by linarith)
    dsimp [x] at h ⊢; rwa [← Real.rpow_add pos,show (0.965:ℝ)+0.035=1 by norm_num,Real.rpow_one] at h
  have xlo : x ≤ (freshH n:ℝ) := Nat.le_ceil _
  have xhi : (freshH n:ℝ) < x+1 := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have ex : ((3*n:ℕ):ℝ)^(0.035:ℝ) = (3:ℝ)^(0.035:ℝ)*x := by
    push_cast; rw [Real.mul_rpow (by norm_num) pos.le]
  have ylo := Nat.le_ceil (((3*n:ℕ):ℝ)^(0.035:ℝ))
  have yhi := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (3*n)) (0.035:ℝ))
  change _ ≤ (freshH (3*n):ℝ) at ylo
  change (freshH (3*n):ℝ) < _ at yhi
  rw [ex] at ylo yhi
  obtain ⟨r1,r2⟩ := width_ratio
  have xl := (mul_le_mul_of_nonneg_right r1 (show 0≤x by linarith)).trans ylo
  have xu := yhi.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right r2 (show 0≤x by linarith)) 1)
  have num : freshH (3*n)+freshH n+300*freshH n ≤ 300*(freshH (3*n)+1) := by
    exact_mod_cast (show (freshH (3*n):ℝ)+freshH n+300*freshH n ≤ 300*((freshH (3*n):ℝ)+1) by linarith)
  refine ⟨hn,?_,?_,?_,by omega⟩
  · exact_mod_cast (show (freshH n:ℝ) ≤ n by linarith)
  · exact_mod_cast (show (freshH (3*n):ℝ) ≤ n by linarith)
  · exact_mod_cast (show 3*(freshH (3*n):ℝ) ≤ 4*freshH n by linarith)

private theorem small_binomial {p : ℝ} (p0 : 0≤p) (hp : p ≤ ((1:ℝ)/2)^300)
    {L k h : ℕ} (fit : L+h ≤ 300*k) : (2:ℝ)^L*p^k ≤ ((1:ℝ)/2)^h := by
  have b := pow_le_pow_of_le_one (by norm_num : 0≤(1:ℝ)/2) (by norm_num : (1:ℝ)/2≤1) fit
  calc
    _ ≤ (2:ℝ)^L * (((1:ℝ)/2)^300)^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p0 hp _) (by positivity)
    _ ≤ (2:ℝ)^L * ((1:ℝ)/2)^(L+h) := by rw [←pow_mul]; exact mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by rw [pow_add,←mul_assoc,←mul_pow]; norm_num

private theorem clock_polynomial :
    ∀ᶠ n : ℕ in atTop, ((1:ℝ)/2)^(freshH n) ≤ 1/(n:ℝ)^4 := by
  have big := (bernsteinTail 4 0.035 (Real.log 2) (by norm_num) (Real.log_pos (by norm_num))).comp tendsto_natCast_atTop_atTop
  filter_upwards [big.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1] with n bound hn
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have sz : (n:ℝ)^(0.035:ℝ) ≤ (freshH n:ℝ) := Nat.le_ceil _
  have ex : ((1:ℝ)/2)^freshH n = Real.exp (-(Real.log 2)*(freshH n:ℝ)) := by
    rw [mul_comm,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]
  rw [ex]
  apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left sz (neg_nonpos.mpr (Real.log_nonneg (by norm_num))))).trans
  apply (le_div_iff₀ (pow_pos hp 4)).mpr
  change (n:ℝ)^(4:ℝ)*Real.exp (-(Real.log 2)*(n:ℝ)^(0.035:ℝ)) < 1 at bound
  rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] at bound
  linarith only [bound]

/-- On the actual tick path use the ordinary window length belonging to
horizon 3n. The additional clock probability is at most 4/n², uniformly
over the start of the tested jump window. -/
theorem jump_trace_from_regular_ticks :
    ∀ᶠ n : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a≤1), 0<a →
      1-a.toReal ≤ ((1:ℝ)/2)^300 → ∀ (g : Zd d → ℝ), (∀ x, 0≤g x) → ∀ V : ℝ,
      (law d a ha).real {ω | ¬traceWindows g n (freshH n) V (fun k => Wpos d k ω)} ≤
        (law d a ha).real {ω | ¬∀ s, s+freshH (3*n)≤3*n →
          (7:ℝ)/10*freshH (3*n) ≤ rc (fun t => (∑ x ∈ jumpTraceCells (tickPosition ω) t,g x) ≤ V) s (freshH (3*n))} +
        4/(n:ℝ)^2 := by
  filter_upwards [horizon_sizes,clock_polynomial] with n sizes decay
  obtain ⟨hn,hH,hL,fit,gap⟩ := sizes
  intro a ha ap close g g0 V
  have le : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have low := small_binomial (sub_nonneg.mpr le) close (show 2*n+n ≤ 300*(2*n+1-n) by omega)
  have high := small_binomial (sub_nonneg.mpr le) close gap
  have vs := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2≤1) hH
  apply (jump_trace_from_tick_trace a ha ap g g0 n _ _ fit V).trans
  apply add_le_add
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω bad all
    exact bad (fun s hs => all s (by omega))
  · apply (add_le_add (low.trans (vs.trans decay)) (mul_le_mul_of_nonneg_left (high.trans decay) (Nat.cast_nonneg _))).trans
    have pos : (1:ℝ)≤n := by exact_mod_cast hn
    push_cast
    have gap2 : 2*(n:ℝ)+2 ≤ 4*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
    rw [mul_one_div,←add_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right gap2 (sq_nonneg (n:ℝ))]

#print axioms jump_trace_from_regular_ticks
end ORRW.FreshLatticeSymmetry.NN
