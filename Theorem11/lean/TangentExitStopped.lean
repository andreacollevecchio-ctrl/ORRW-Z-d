import TangentExitStep

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling.TangentExit
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The crossing increment is paid, even if it lands exactly on the boundary.
There is no increment starting at the stopping tick. -/
theorem gain_sum (B : OccupationBrownian d Ξ) (x : Cell d) (R L : ℝ)
    (m n : ℕ) (w : Ξ) :
    (∑ j ∈ Finset.range n, gain B x R L m j w) =
      clip L (x+B.path ((min n (clock B x R m w):ℕ):ℝ) w) - clip L x -
        3.55 * ((min n (clock B x R m w):ℕ):ℝ) := by
  induction n with
  | zero => simp [B.zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,gain]
    by_cases h : n < clock B x R m w
    · rw [if_pos h,min_eq_left h.le,min_eq_left (Nat.succ_le_of_lt h),Nat.cast_succ]
      ring
    · rw [if_neg h,min_eq_right (le_of_not_gt h),
        min_eq_right ((le_of_not_gt h).trans (Nat.le_succ _)),add_zero]

/-- Sum the drift over the deterministic times 0,...,m-1. The cap on
the potential bounds the value at the common terminal tick. -/
theorem stopped_drift (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {L δ R : ℝ} (dp : 0 < δ) (room : R ≤ L-δ)
    (loss : (2*L^2/δ^4 + 2/δ^2)*(vectorNormalMoment d 4 * 1.21) ≤ 0.05)
    (x : Cell d) (m : ℕ) :
    3.55 * (∫ w, (clock B x R m w:ℝ) ∂B.law) ≤ L^2 - clip L x := by
  haveI := B.probability
  let g := gain B x R L m
  have each (j : ℕ) : Integrable (g j) B.law ∧ 0 ≤ ∫ w, g j w ∂B.law :=
    gain_nonneg B hd dp room loss x m j
  let S := fun w => ∑ j ∈ Finset.range m, g j w
  have si : Integrable S B.law := integrable_finset_sum _ (fun j _ => (each j).1)
  have spos : 0 ≤ ∫ w, S w ∂B.law := by
    unfold S
    rw [integral_finset_sum _ (fun j _ => (each j).1)]
    exact Finset.sum_nonneg fun j _ => (each j).2
  have pay (w) : S w + 3.55 * (clock B x R m w:ℝ) ≤ L^2 - clip L x := by
    unfold S g
    rw [gain_sum,min_eq_right (clock_spec B x R m w).2.1,sub_add_cancel]
    exact sub_le_sub (clip_bounds _ _).2 le_rfl
  have ti := (integrable_clock B x R m).const_mul (3.55:ℝ)
  have tot : (∫ w, S w + 3.55 * (clock B x R m w:ℝ) ∂B.law) ≤
      ∫ _w, L^2-clip L x ∂B.law := integral_mono (si.add ti) (integrable_const _) pay
  rw [integral_add si ti,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at tot
  exact (le_add_of_nonneg_left spos).trans tot

/-- A near-boundary start leaves at most (567/16)ℓb of squared radius.
This also bounds the available increase when the starting point is outside. -/
theorem radius_budget {r b : ℝ} (rp : 0 ≤ r) (bp : 0 ≤ b) (x : Cell d)
    (gap : 63*r/4 - ‖x‖ ≤ 9*b/8) :
    (63*r/4)^2 - clip (63*r/4) x ≤ (567/16)*r*b := by
  unfold clip
  rcases le_total ‖x‖ (63*r/4) with h|h
  · rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    have le := mul_le_mul gap (by linarith : 63*r/4+‖x‖ ≤ 2*(63*r/4))
      (by positivity) (by positivity)
    linarith only [le]
  · rw [min_eq_right (pow_le_pow_left₀ (by positivity) h 2),sub_self]
    positivity

end ORRW.Theorem11.Coupling.TangentExit
