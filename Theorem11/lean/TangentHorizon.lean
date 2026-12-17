import DirectedTagSizes
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

/-- All quantities are on the proposal clock. The price estimates hold
for any fixed positive multiplier, including one below unity. -/
structure HorizonFit (e m m₀ : ℕ) (J : ℝ) : Prop where
  one : 1 ≤ (e:ℝ)
  width : (1+J)*(hScale e:ℝ) ≤ (e:ℝ)/400
  large : m₀ ≤ m
  lower : e ≤ m
  tile : 15*hScale e ≤ freshH m
  failure : (m:ℝ)^(-6:ℝ) ≤ (e:ℝ)^(-10:ℝ)
  error : (m:ℝ)^(0.492:ℝ) < (e:ℝ)^(0.986:ℝ)

set_option maxHeartbeats 1600000 in
theorem tangent_horizon (A J : ℝ) (ha : 0 < A) (hj : 0 ≤ J) (m₀ : ℕ) :
    ∀ᶠ e : ℕ in atTop, HorizonFit e ⌈A*(e:ℝ)^2⌉₊ m₀ J := by
  have grow (p : ℝ) (hp : 0 < p) := (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,tiles⟩ := eventually_atTop.mp widths_fit
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop m₀,eventually_ge_atTop M,
    (grow 0.96 (by norm_num)).eventually_ge_atTop (800*(1+J)),
    (grow 0.1 (by norm_num)).eventually_ge_atTop (1/A),
    (grow 0.004 (by norm_num)).eventually_ge_atTop (A+1)] with e two ge em width low up
  have ep : 1 < (e:ℝ) := by exact_mod_cast (show 1 < e by omega)
  have one := ep.le
  have pos := zero_lt_one.trans ep
  let m := ⌈A*(e:ℝ)^2⌉₊
  change 1/A ≤ (e:ℝ)^(0.1:ℝ) at low
  change A+1 ≤ (e:ℝ)^(0.004:ℝ) at up
  change 800*(1+J) ≤ (e:ℝ)^(0.96:ℝ) at width
  have bot : (e:ℝ)^(1.9:ℝ) ≤ m := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp low)
      (Real.rpow_nonneg pos.le (1.9:ℝ))
    rw [mul_one, ← mul_assoc, ← Real.rpow_add pos,
      show (1.9:ℝ)+0.1 = 2 by norm_num,Real.rpow_two,mul_comm] at h
    exact le_trans (by linarith only [h]) (Nat.le_ceil _ : A*(e:ℝ)^2 ≤ m)
  have top : (m:ℝ) ≤ (e:ℝ)^(2.004:ℝ) := by
    have hi : (m:ℝ) < A*(e:ℝ)^2+1 := Nat.ceil_lt_add_one (by positivity)
    have h := mul_le_mul_of_nonneg_left up (sq_nonneg (e:ℝ))
    rw [← Real.rpow_two, ← Real.rpow_add pos,show (2:ℝ)+0.004 = 2.004 by norm_num] at h
    rw [Real.rpow_two] at h
    linarith only [hi,h,one_le_pow₀ one (n:=2)]
  have le : e ≤ m := by
    have h := Real.rpow_le_rpow_of_exponent_le one (show (1:ℝ) ≤ 1.9 by norm_num)
    rw [Real.rpow_one] at h
    exact_mod_cast h.trans bot
  have half := (Real.rpow_le_rpow_of_exponent_le one (show (1.5:ℝ) ≤ 1.9 by norm_num)).trans bot
  refine ⟨one,?_,ge.trans le,le,?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right width (Real.rpow_nonneg pos.le (0.04:ℝ))
    rw [← Real.rpow_add pos,show (0.96:ℝ)+0.04 = 1 by norm_num,Real.rpow_one] at h
    apply (mul_le_mul_of_nonneg_left (ceil_rpow_le one (by norm_num : (0:ℝ) ≤ 0.04))
      (by linarith : 0 ≤ 1+J)).trans
    linarith only [h]
  · simpa only [max_self] using tiles m (by omega) e e (by omega) (by omega) half half
  · apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos pos _) bot
      (by norm_num : (-6:ℝ) ≤ 0)).trans
    rw [← Real.rpow_mul pos.le]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  · apply lt_of_le_of_lt (Real.rpow_le_rpow (Nat.cast_nonneg _) top
      (by norm_num : (0:ℝ) ≤ 0.492))
    rw [← Real.rpow_mul pos.le]
    exact Real.rpow_lt_rpow_of_exponent_lt ep (by norm_num)

namespace Family
variable {d : ℕ} (f : Family d)

theorem horizon_upper {R e : ℕ} {A : ℝ} (small : e ≤ R/f.g.Q)
    (ha : A ≤ 4*(f.g.Q:ℝ)^2) : ⌈A*(e:ℝ)^2⌉₊ ≤ 4*R^2 := by
  have size : (f.g.Q:ℝ)*e ≤ R := by
    exact_mod_cast (Nat.mul_le_mul_left f.g.Q small).trans (Nat.mul_div_le R f.g.Q)
  apply Nat.ceil_le.mpr
  push_cast
  have sq := pow_le_pow_left₀ (by positivity) size 2
  linarith only [sq,mul_le_mul_of_nonneg_right ha (sq_nonneg (e:ℝ))]
end Family

end OuterEntrance
end ORRW.Theorem11.Coupling
