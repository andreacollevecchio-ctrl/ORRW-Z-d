import EscapePrefixSplit
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter

/-- The cost is uniform in the starting point and in every allowed rate.
During the whole prefix the path remains in the ball of radius 6l. -/
theorem tangent_prefix_balls (hd : 1 ≤ d) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ l : ℕ in atTop,
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
        (z x y : Cell d), dist x z ≤ 2*l → dist y z ≤ 3*l →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        a*(ρ/l)^d ≤ B.law.real {b | y+B.path ((l^2:ℕ):ℝ) b ∈ Metric.closedBall x ρ ∧
          b ∈ stayInside B y (Metric.closedBall z (6*l)) (l^2)} := by
  obtain ⟨K,hk,last⟩ := interiorLast_exists hd
  let η := 0.01/(K+1)
  have hp : 0 < η := by unfold η; positivity
  have eq : η*(K+1) = 0.01 := div_mul_cancel₀ _ (by positivity)
  have hke : K*η ≤ 0.01 := by linarith only [eq,hp]
  have he : η ≤ 0.01 := by linarith only [eq,mul_pos hk hp]
  have cp := gaussianEndpointConstant_pos hd 1
  have tp := tubeP_pos d 10 η
  refine ⟨gaussianEndpointConstant d 1/2 * tubeP d 10 η,by positivity,?_⟩
  have lim := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [lim.eventually_ge_atTop (1/η^2),
    lim.eventually_ge_atTop (2*tubeR0 d 10 η)] with l big far
  obtain ⟨s,u,len,lo,two,one,eps,up,room⟩ :=
    tangent_prefix_split hk hp he hke l
      (((div_le_iff₀ (by positivity : 0 < η^2)).mp big).trans_eq (mul_comm _ _))
  have bigS : tubeR0 d 10 η ≤ s := by
    have : (tubeR0 d 10 η:ℝ) ≤ s := by linarith only [lo,far]
    exact_mod_cast this
  intro Ξ _ B z x y hx hy ρ hρ small
  have reach : ‖y-x‖ ≤ 10*s := by
    rw [← dist_eq_norm]
    apply (dist_triangle y z x).trans
    rw [dist_comm z x]
    linarith only [lo,hx,hy]
  have prob := interior_endpoint_lower hd hk last B hp
    (hx.trans (show 2*(l:ℝ) ≤ 3*l by linarith)) hy bigS reach two eps room hρ (small.trans one)
  rw [len] at prob
  have same (b : Ξ) : ‖B.path ((l^2:ℕ):ℝ) b - (x-y)‖ ≤ ρ ↔
      y+B.path ((l^2:ℕ):ℝ) b ∈ Metric.closedBall x ρ := by
    rw [Metric.mem_closedBall,dist_eq_norm,show B.path ((l^2:ℕ):ℝ) b - (x-y) =
      y + B.path ((l^2:ℕ):ℝ) b - x by abel]
  simp_rw [same] at prob
  refine le_trans ?_ prob
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hρ.le (by linarith) up) _) (by positivity)) tp.le
end ORRW.Theorem11.Coupling
