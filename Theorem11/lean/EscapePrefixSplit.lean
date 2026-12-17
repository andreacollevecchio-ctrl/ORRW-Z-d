import BrownianInteriorTube
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
/-- Reserve the last u ticks for endpoint localization. The sum of the two
durations is exactly the square of the mesh, including integer rounding. -/
theorem tangent_prefix_split {K η : ℝ} (hk : 0 < K) (hp : 0 < η)
    (he : η ≤ 0.01) (hke : K*η ≤ 0.01) (l : ℕ) (big : 1 ≤ η^2*l) :
    ∃ s u : ℕ, s^2+u = l^2 ∧ (l:ℝ)/2 ≤ s ∧ 2 ≤ u ∧ 1 ≤ Real.sqrt u ∧
      η*s/8 ≤ Real.sqrt u ∧ Real.sqrt u ≤ l ∧
      3*l + η*s/8 + K*Real.sqrt u ≤ 6*l := by
  let s := ⌊(l:ℝ) - η^2*l⌋₊
  have l0 := Nat.cast_nonneg (α:=ℝ) l
  have thin : η^2*l ≤ 0.01*l :=
    mul_le_mul_of_nonneg_right (by nlinarith) l0
  have sl : (s:ℝ) ≤ (l:ℝ) - η^2*l := Nat.floor_le (by linarith)
  have su : (l:ℝ) - η^2*l < s+1 := Nat.lt_floor_add_one _
  have left : (l:ℝ)/2 ≤ s := by linarith
  have right : (s:ℝ) ≤ l := by linarith
  have fit : s ≤ l := by exact_mod_cast right
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left fit 2)
  have sq : (l:ℝ)^2 = (s:ℝ)^2 + u := by exact_mod_cast hu
  have lo : (η*l)^2 ≤ (u:ℝ) := by
    have diff : η^2*l ≤ (l:ℝ)-s := by linarith
    linarith only [sq,mul_le_mul_of_nonneg_right diff l0,
      mul_nonneg (sub_nonneg.mpr right) (Nat.cast_nonneg (α:=ℝ) s)]
  have hi : (u:ℝ) ≤ (2*(η*l))^2 := by
    have diff : (l:ℝ)-s ≤ 2*(η^2*l) := by linarith
    linarith only [sq,mul_le_mul_of_nonneg_right diff l0,sq_nonneg ((l:ℝ)-s)]
  have small := mul_le_mul_of_nonneg_right he l0
  have two : 2 ≤ η*l := by
    linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ η*l by positivity)]
  have low := (Real.le_sqrt (by positivity) (by positivity)).mpr lo
  have high := Real.sqrt_le_iff.mpr ⟨by positivity,hi⟩
  have two' : (2:ℝ) ≤ u := by nlinarith only [lo,two]
  have eps := mul_le_mul_of_nonneg_left right hp.le
  refine ⟨s,u,hu.symm,left,by exact_mod_cast two',by linarith,by linarith,by linarith,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hke l0,
    mul_le_mul_of_nonneg_left high hk.le,eps,small,l0]
end ORRW.Theorem11.Coupling
