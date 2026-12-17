import OccupationGaussianMoments
import BrownianTubeProbability

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling.TangentExit
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Bound the terminal overshoot without requiring a tail estimate at a random time. -/
noncomputable def clip (L : ℝ) (x : Cell d) : ℝ := min (‖x‖^2) (L^2)

theorem clip_bounds (L : ℝ) (x : Cell d) : 0 ≤ clip L x ∧ clip L x ≤ L^2 :=
  ⟨le_min (sq_nonneg _) (sq_nonneg _),min_le_right _ _⟩

theorem measurable_clip (L : ℝ) : Measurable (clip (d:=d) L) :=
  (measurable_id.norm.pow_const 2).min measurable_const

theorem integrable_clip {μ : Measure Ξ} [IsFiniteMeasure μ] (L : ℝ)
    {X : Ξ → Cell d} (mX : Measurable X) : Integrable (fun w => clip L (X w)) μ := by
  refine (integrable_const (μ:=μ) (L^2)).mono'
    ((measurable_clip L).comp mX).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (clip_bounds L (X w)).1]
  exact (clip_bounds ..).2

/-- A deterministic majorant for the clipping loss. -/
theorem clip_loss {L δ : ℝ} (dp : 0 < δ) {y : Cell d} (inside : ‖y‖ ≤ L-δ)
    (z : Cell d) :
    ‖y+z‖^2 ≤ clip L (y+z) + (2*L^2/δ^4 + 2/δ^2)*‖z‖^4 := by
  have lp : 0 ≤ L := by linarith [norm_nonneg y]
  unfold clip
  by_cases small : ‖y+z‖ ≤ L
  · rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) small 2)]
    exact le_add_of_nonneg_right (by positivity)
  have large : δ ≤ ‖z‖ := by linarith [norm_add_le y z]
  have c₁ : 2*L^2 ≤ 2*L^2/δ^4 * ‖z‖^4 := by
    exact (div_mul_cancel₀ (2*L^2) (by positivity : δ^4 ≠ 0)).symm.le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le large 4) (by positivity))
  have c₂ : 2*‖z‖^2 ≤ 2/δ^2 * ‖z‖^4 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le large 2)
      (sq_nonneg ‖z‖)]
  have up : ‖y+z‖ ≤ L+‖z‖ := by linarith [norm_add_le y z]
  have m := (clip_bounds L (y+z)).1
  unfold clip at m
  rw [add_mul]
  linarith only [m,c₁,c₂,pow_le_pow_left₀ (norm_nonneg _) up 2,sq_nonneg (L-‖z‖)]

/-- Summing marginal variances does not require independent coordinates. -/
theorem unit_variance_lower (B : OccupationBrownian d Ξ) :
    0.9*(d:ℝ) ≤ ∫ w, ‖B.path 1 w‖^2 ∂B.law := by
  have hM := blockMoments B 1
  have eq : (∫ w, ‖B.path 1 w‖^2 ∂B.law) =
      ∑ i : Fin d, (B.rate (EuclideanSpace.single i (1:ℝ)) : ℝ) := by
    simp_rw [norm_sq_eq_sum_inner]
    rw [integral_finset_sum _ (fun i _ => by simpa using hM.int2 (EuclideanSpace.single i (1:ℝ)))]
    exact Finset.sum_congr rfl fun i _ => by simpa using hM.mean2 (EuclideanSpace.single i (1:ℝ))
  rw [eq]
  calc 0.9*(d:ℝ) = ∑ _i : Fin d, (0.9:ℝ) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa [EuclideanSpace.norm_single] using (B.spectrum (EuclideanSpace.single i (1:ℝ))).1

/-- Unit step drift for any admissible rate. The full trace leaves at
least 3.55 after paying at most 0.05 for clipping in dimension ≥ 4. -/
theorem clipped_drift (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {L δ : ℝ} (dp : 0 < δ)
    (loss : (2*L^2/δ^4 + 2/δ^2)*(vectorNormalMoment d 4 * 1.21) ≤ 0.05)
    (y : Cell d) (inside : ‖y‖ ≤ L-δ) :
    clip L y + 3.55 ≤ ∫ w, clip L (y+B.path 1 w) ∂B.law := by
  haveI := B.probability
  let c := 2*L^2/δ^4 + 2/δ^2
  have cp : 0 ≤ c := by unfold c; positivity
  have hm := blockMoments B 1
  have ip : Integrable (fun w => ⟪y,B.path 1 w⟫_ℝ) B.law := by simpa using hm.int1 y
  have ep : (∫ w, ⟪y,B.path 1 w⟫_ℝ ∂B.law) = 0 := by simpa using hm.mean1 y
  have iq : Integrable (fun w => ‖B.path 1 w‖^2) B.law := by
    simpa using integrable_norm_sq B 1 hm
  have h4 : Integrable (fun w => ‖B.path 1 w‖^4) B.law ∧
      (∫ w, ‖B.path 1 w‖^4 ∂B.law) ≤ vectorNormalMoment d 4 * 1.21 := by
    simpa using fourth_moment B 1
  have ic : Integrable (fun w => clip L (y+B.path 1 w)) B.law :=
    integrable_clip L (measurable_const.add (B.measurablePath _))
  have cmp : (∫ w, ‖y‖^2 + 2*⟪y,B.path 1 w⟫_ℝ + ‖B.path 1 w‖^2 ∂B.law) ≤
      ∫ w, clip L (y+B.path 1 w) + c*‖B.path 1 w‖^4 ∂B.law := by
    refine integral_mono (((integrable_const _).add (ip.const_mul 2)).add iq)
      (ic.add (h4.1.const_mul c)) (fun w => ?_)
    simp only [Pi.add_apply,← norm_add_sq_real]
    exact clip_loss dp inside _
  have ia : Integrable (fun w => ‖y‖^2 + 2*⟪y,B.path 1 w⟫_ℝ) B.law :=
    (integrable_const _).add (ip.const_mul 2)
  rw [integral_add ia iq,
    integral_add (integrable_const _) (ip.const_mul 2),integral_const_mul,ep,
    integral_const,measureReal_univ_eq_one,one_smul,integral_add ic (h4.1.const_mul c),
    integral_const_mul] at cmp
  have paid := (mul_le_mul_of_nonneg_left h4.2 cp).trans loss
  have dl : (4:ℝ) ≤ d := by exact_mod_cast hd
  have le : clip L y ≤ ‖y‖^2 := min_le_left _ _
  have low : (3.6:ℝ) ≤ ∫ w, ‖B.path 1 w‖^2 ∂B.law :=
    le_trans (by linarith only [dl] : (3.6:ℝ) ≤ 0.9*d) (unit_variance_lower B)
  have upper := (add_le_add (show clip L y ≤ ‖y‖^2 + 2*0 by simpa using le) low).trans
    (cmp.trans (add_le_add le_rfl paid))
  exact le_of_add_le_add_right
    ((show clip L y + 3.55 + (0.05:ℝ) = clip L y + 3.6 by ring).le.trans upper)

end ORRW.Theorem11.Coupling.TangentExit
