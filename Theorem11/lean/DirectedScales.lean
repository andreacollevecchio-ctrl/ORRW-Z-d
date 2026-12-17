import DirectedPrice
import RetryPremiseCounting
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}
local notation "Row" => Rows I L

/-- Conditions on the local scale alone. -/
structure EntranceSize (d m₀ r : ℕ) (J : ℝ) : Prop where
  one : 1 ≤ r
  shift : (hScale r:ℝ)*J ≤ (r:ℝ)^(0.999:ℝ)/32
  room : 3*(r:ℝ)^(0.999:ℝ)/2 + J < 1/100*r
  fit : let b := (r:ℝ)^(0.999:ℝ)
        let m := ⌈b^2⌉₊
        let n := ⌊b⌋₊
        m₀ ≤ m ∧ m ≤ 4*r^2 ∧ n^2 ≤ m ∧ m ≤ 2*n^2 ∧ tubeR0 d 2 (1/8) ≤ n ∧
          (n:ℝ) ≤ b ∧ b ≤ 2*n ∧ (m:ℝ)^(0.49:ℝ) ≤ b/32 ∧ (m:ℝ)^(-15:ℝ) ≤ directedP d

theorem entrance_rounding (b : ℝ) (big : 10 ≤ b) :
    let m := ⌈b^2⌉₊
    let n := ⌊b⌋₊
    n^2 ≤ m ∧ m ≤ 2*n^2 ∧ (n:ℝ) ≤ b ∧ b ≤ 2*n ∧ b ≤ m ∧ (m:ℝ) ≤ 2*b^2 := by
  intro m n
  have lo : b^2 ≤ m := Nat.le_ceil _
  have hi : (m:ℝ) < b^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
  have nb : (n:ℝ) ≤ b := Nat.floor_le (by linarith)
  have bn : b < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have nm := (pow_le_pow_left₀ (Nat.cast_nonneg _) nb 2).trans lo
  have mn : (m:ℝ) ≤ 2*(n:ℝ)^2 := by
    nlinarith [sq_nonneg ((n:ℝ)-2),mul_self_le_mul_self (by linarith : 0 ≤ b) bn.le]
  exact ⟨by exact_mod_cast nm,by exact_mod_cast mn,nb,by linarith,by nlinarith,by nlinarith⟩

theorem entrance_error (b : ℝ) (big : 10 ≤ b) (grow : 64 ≤ b^(0.02:ℝ))
    (m : ℕ) (hi : (m:ℝ) ≤ 2*b^2) : (m:ℝ)^(0.49:ℝ) ≤ b/32 := by
  have bp : 0 < b := by linarith
  have e : (2:ℝ)^(0.49:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (0.49:ℝ) ≤ 1)
  have g := mul_le_mul_of_nonneg_right grow (Real.rpow_nonneg bp.le (0.98:ℝ))
  rw [← Real.rpow_add bp] at g
  rw [show (0.02:ℝ)+0.98 = 1 by norm_num,Real.rpow_one] at g
  apply (Real.rpow_le_rpow (Nat.cast_nonneg m) hi (by norm_num : (0:ℝ) ≤ 0.49)).trans
  rw [Real.mul_rpow (by norm_num) (sq_nonneg _),← Real.rpow_two b,← Real.rpow_mul bp.le]
  rw [show (2:ℝ)*0.49 = 0.98 by norm_num]
  apply (mul_le_mul_of_nonneg_right e (Real.rpow_nonneg bp.le _)).trans
  linarith only [g]

set_option maxHeartbeats 800000 in
theorem entrance_sizes (d m₀ : ℕ) (J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ r : ℕ in atTop, EntranceSize d m₀ r J := by
  have large : Tendsto (fun r : ℕ => (r:ℝ)^(0.999:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.999)).comp tendsto_natCast_atTop_atTop
  have extra := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.02)).comp large
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.959)).comp tendsto_natCast_atTop_atTop
  have slow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.001)).comp tendsto_natCast_atTop_atTop
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<15)).eventually
    (ge_mem_nhds (directedP_pos d)))
  filter_upwards [eventually_ge_atTop 1,large.eventually_ge_atTop 10,large.eventually_ge_atTop J,
    large.eventually_ge_atTop m₀,large.eventually_ge_atTop (2*(tubeR0 d 2 (1/8):ℝ)),
    large.eventually_ge_atTop A,extra.eventually_ge_atTop 64,fast.eventually_ge_atTop (64*J),
    slow.eventually_ge_atTop 300] with r one big jg mg ng ag ex g₁ g₂
  let b := (r:ℝ)^(0.999:ℝ)
  let m := ⌈b^2⌉₊
  let n := ⌊b⌋₊
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast one
  have rp := zero_lt_one.trans_le r1
  have br : b ≤ (r:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le r1 (by norm_num : (0.999:ℝ) ≤ 1)
  change 10 ≤ b at big
  change J ≤ b at jg
  change 64*J ≤ (r:ℝ)^(0.959:ℝ) at g₁
  change 300 ≤ (r:ℝ)^(0.001:ℝ) at g₂
  obtain ⟨nm,mn,nb,bn,bm,hi⟩ := entrance_rounding b big
  refine ⟨one,?_,?_,?_⟩
  · have a := mul_le_mul_of_nonneg_right g₁ (Real.rpow_nonneg rp.le (0.04:ℝ))
    rw [← Real.rpow_add rp] at a
    norm_num at a
    exact (mul_le_mul_of_nonneg_right (hScale_le_two_mul_rpow r1) hj).trans (by linarith only [a])
  · have a := mul_le_mul_of_nonneg_right g₂ (Real.rpow_nonneg rp.le (0.999:ℝ))
    rw [← Real.rpow_add rp] at a
    rw [show (0.001:ℝ)+0.999 = 1 by norm_num,Real.rpow_one] at a
    change 3*b/2 + J < 1/100*r
    change 300*b ≤ (r:ℝ) at a
    linarith
  · have n0 : tubeR0 d 2 (1/8) ≤ n := by
      change 2*(tubeR0 d 2 (1/8):ℝ) ≤ b at ng
      exact Nat.cast_le.mp (by linarith only [ng,bn] : (tubeR0 d 2 (1/8):ℝ) ≤ n)
    have up : (m:ℝ) ≤ 4*(r:ℝ)^2 := by
      nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ b) br 2]
    exact ⟨Nat.cast_le.mp (mg.trans bm), by exact_mod_cast up,nm,mn,n0,nb,bn,
      entrance_error b big ex m hi,hA _ (ag.trans bm)⟩
end OuterEntrance
end ORRW.Theorem11.Coupling
