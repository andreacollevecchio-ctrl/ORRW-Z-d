import HoleHitProbability
import EscapePrepend
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {Ξ : Type} [MeasurableSpace Ξ]

/-- A horizon-uniform upper bound by summing dyadic windows after h. -/
theorem late_ball_visit (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {h : ℕ} (hp : 1 ≤ h) {b : ℝ} (hb : 3*(d:ℝ) ≤ b) (hs : 5*b^2 ≤ h)
    (w : Cell d) (N : ℕ) :
    B.law.real {c | ∃ i : ℕ, h < i ∧ i ≤ N ∧ ‖B.path (i:ℝ) c - w‖ ≤ b} ≤
      2 * (cHit d * (b^2/h)) := by
  haveI := B.probability
  let A (j : ℕ) := {c | ∃ i : ℕ, h*2^j ≤ i ∧ i ≤ 2*(h*2^j) ∧ ‖B.path (i:ℝ) c - w‖ ≤ b}
  have price (j : ℕ) : B.law.real (A j) ≤ cHit d * (b^2/h) * (1/2:ℝ)^j := by
    have hj : h ≤ h*2^j := Nat.le_mul_of_pos_right _ (by positivity)
    have hr : (h:ℝ) ≤ ((h*2^j:ℕ):ℝ) := by exact_mod_cast hj
    refine (window_hit B hd _ (hp.trans hj) hb (hs.trans hr) w).trans_eq ?_
    push_cast
    rw [div_mul_eq_div_div,one_div,inv_pow]
    ring
  refine le_trans (b:=B.law.real (⋃ j ∈ Finset.range N, A j)) (measureReal_mono ?_) ?_
  · rintro c ⟨i,lo,hi,near⟩
    obtain ⟨j,hj,_,left,right⟩ := dyadic_cover h N i hp lo hi
    exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,i,left,right,near⟩
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun j _ => price j)).trans ?_)
  rw [← Finset.mul_sum,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (sum_geometric_two_le N)
    (mul_nonneg (cHit_nonneg _) (by positivity))

/-- A single maximal-displacement constant works for every horizon up to
four diffusive time units, with failure probability at most 1/16. -/
theorem four_units_max (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    {n : ℕ} (hn : 1 ≤ n) {r J : ℝ} (hr : 0 < r)
    (hnr : (n:ℝ) ≤ 4*r^2) (hj : 20*(d:ℝ) ≤ J) :
    B.law.real {b | ∀ i ≤ n, ‖B.path (i:ℝ) b‖ ≤ J*r}ᶜ ≤ 1/16 := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have jp : 0 < J := by linarith
  have np : (0:ℝ) < n := by exact_mod_cast hn
  refine (good_event_compl_le B hd n _ (mul_pos jp hr)).trans ?_
  let x := 5/(11*(d:ℝ)) * ((J*r)^2/n)
  have ratio : J^2/4 ≤ (J*r)^2/n := by
    rw [le_div_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_left hnr (sq_nonneg J)]
  have low : 32*(d:ℝ) ≤ x := by
    unfold x
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) hj 2,ratio,sq_nonneg (d:ℝ)]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp x]
end ORRW.Theorem11.Coupling
