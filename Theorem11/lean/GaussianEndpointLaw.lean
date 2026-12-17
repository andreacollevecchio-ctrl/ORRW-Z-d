import GaussianEndpointCovariance

/- Standard coordinates are independent on this auxiliary space only. -/
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Matrix InnerProductSpace Real

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation
namespace GaussianEndpoint

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
local notation "V" => EuclideanSpace ℝ (Fin d)

noncomputable def standard (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

noncomputable def image (B : OccupationBrownian d Ξ) (n : ℕ) (z : Fin d → ℝ) : V :=
  root B n ((WithLp.equiv 2 _).symm z)

theorem image_measurable (B : OccupationBrownian d Ξ) (n : ℕ) :
    Measurable (image B n) :=
  ((root B n).continuous_of_finiteDimensional.comp (PiLp.continuous_equiv_symm 2 _)).measurable

theorem image_projection (B : OccupationBrownian d Ξ) (n : ℕ) (u : V) :
    (standard d).map (fun z => ⟪image B n z, u⟫_ℝ) =
      gaussianReal 0 ((n : ℝ≥0) * B.rate u) := by
  have eq : (fun z => ⟪image B n z, u⟫_ℝ) =
      fun z : Fin d → ℝ => ∑ i, root B n u i * z i := by
    funext z
    unfold image
    rw [root_inner]
    rfl
  rw [eq, standard, gaussianLinearForm (fun i => root B n u i)]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_natCast, ← root_norm_sq, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- The law equality is valid also at time zero and for correlated coordinates. -/
theorem endpoint_law (B : OccupationBrownian d Ξ) (n : ℕ) :
    B.law.map (B.path n) = (standard d).map (image B n) := by
  letI := B.probability
  letI : IsProbabilityMeasure (standard d) := by unfold standard; infer_instance
  apply ORRW.BrownianPathLaw.measure_ext_of_inner_marginals
  intro u
  have meas : Measurable (fun v : V => ⟪v, u⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  rw [Measure.map_map meas (B.measurablePath n), Measure.map_map meas (image_measurable B n)]
  simp only [Function.comp_def]
  rw [image_projection, ← projection_law B n u]
  exact congrArg (Measure.map · B.law) (funext fun w => real_inner_comm _ _)

/-- Coarse two-sided singular value bounds, uniform in the covariance. -/
theorem root_bounds (B : OccupationBrownian d Ξ) (n : ℕ) (u : V) :
    Real.sqrt n * ‖u‖ ≤ 2 * ‖root B n u‖ ∧
    ‖root B n u‖ ≤ 2 * Real.sqrt n * ‖u‖ := by
  obtain ⟨hlo, hhi⟩ := B.spectrum u
  have hn := Nat.cast_nonneg (α := ℝ) n
  have nn := mul_nonneg hn (sq_nonneg ‖u‖)
  constructor
  · rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt hn, root_norm_sq]
    linarith only [mul_le_mul_of_nonneg_left hlo hn, nn]
  · rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt hn, root_norm_sq]
    linarith only [mul_le_mul_of_nonneg_left hhi hn, nn]

theorem root_surjective (B : OccupationBrownian d Ξ) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (root B n) := by
  apply LinearMap.surjective_of_injective
  intro u v eq
  have h := (root_bounds B n (u-v)).1
  rw [map_sub, eq, sub_self, norm_zero, mul_zero] at h
  have hs : 0 < Real.sqrt n := by positivity
  have hz := nonpos_of_mul_nonpos_right h hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

theorem centre_preimage (B : OccupationBrownian d Ξ) {n : ℕ} (hn : 0 < n)
    (x : V) {A : ℝ} (hx : ‖x‖ ≤ A * Real.sqrt n) :
    ∃ y : V, root B n y = x ∧ ‖y‖ ≤ 2*A := by
  obtain ⟨y, hy⟩ := root_surjective B hn x
  refine ⟨y, hy, ?_⟩
  have lo := (root_bounds B n y).1
  rw [hy] at lo
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt n by positivity)
  linarith only [lo,hx]
end GaussianEndpoint
end ORRW.Theorem11.Coupling
