import BrownianSmallBall
import PeriodicCovariance

/- Reconstruct the full endpoint covariance using only the projected moments.
The time factor is included in the matrix. No independence of coordinates is used. -/
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Matrix InnerProductSpace Real

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation
namespace GaussianEndpoint

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
local notation "V" => EuclideanSpace ℝ (Fin d)

noncomputable def covariance (B : OccupationBrownian d Ξ) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ w, B.path n w i * B.path n w j ∂B.law

theorem integrable_entry (B : OccupationBrownian d Ξ) (n : ℕ) (i j : Fin d) :
    Integrable (fun w => B.path n w i * B.path n w j) B.law := by
  have meas (k : Fin d) : Measurable (fun w => B.path n w k) :=
    (measurable_pi_apply k).comp ((PiLp.continuous_equiv 2 _).measurable.comp (B.measurablePath n))
  apply (integrable_norm_sq B n (blockMoments B n)).mono' ((meas i).mul (meas j)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun w => by
    rw [norm_mul, pow_two]
    exact mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)

theorem square_expansion (u v : V) :
    ⟪u, v⟫_ℝ ^ 2 = ∑ i, ∑ j, u i * u j * (v i * v j) := by
  rw [real_inner_comm]
  change (∑ i, u i * v i) ^ 2 = _
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem covariance_form (B : OccupationBrownian d Ξ) (n : ℕ) (u : V) :
    matrixForm (covariance B n) u = (n : ℝ) * (B.rate u : ℝ) := by
  have hi (i j : Fin d) : Integrable
      (fun w => u i * u j * (B.path n w i * B.path n w j)) B.law :=
    (integrable_entry B n i j).const_mul _
  rw [matrixForm_sum, ← (blockMoments B n).mean2 u]
  simp_rw [square_expansion]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  rfl

theorem covariance_psd (B : OccupationBrownian d Ξ) (n : ℕ) :
    (covariance B n).PosSemidef := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, covariance, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  · intro v
    rw [star_trivial]
    let u : V := (WithLp.equiv 2 _).symm v
    change 0 ≤ matrixForm (covariance B n) u
    rw [covariance_form]
    positivity

noncomputable def root (B : OccupationBrownian d Ξ) (n : ℕ) : V →ₗ[ℝ] V :=
  Matrix.toEuclideanLin (covariance_psd B n).sqrt

theorem root_symmetric (B : OccupationBrownian d Ξ) (n : ℕ) :
    (covariance_psd B n).sqrtᵀ = (covariance_psd B n).sqrt := by
  simpa [Matrix.conjTranspose] using (covariance_psd B n).posSemidef_sqrt.isHermitian.eq

theorem root_inner (B : OccupationBrownian d Ξ) (n : ℕ) (u v : V) :
    ⟪root B n v, u⟫_ℝ = ⟪v, root B n u⟫_ℝ := by
  let A := (covariance_psd B n).sqrt
  change (fun i => u i) ⬝ᵥ (A *ᵥ fun i => v i) =
    (A *ᵥ fun i => u i) ⬝ᵥ (fun i => v i)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, show Aᵀ = A from root_symmetric B n]

theorem root_norm_sq (B : OccupationBrownian d Ξ) (n : ℕ) (u : V) :
    ‖root B n u‖^2 = (n : ℝ) * (B.rate u : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, ← root_inner, ← covariance_form]
  let A := (covariance_psd B n).sqrt
  change (fun i => u i) ⬝ᵥ (A *ᵥ (A *ᵥ fun i => u i)) = _
  rw [Matrix.mulVec_mulVec, show A * A = covariance B n from (covariance_psd B n).sqrt_mul_self]
  rfl
end GaussianEndpoint
end ORRW.Theorem11.Coupling
