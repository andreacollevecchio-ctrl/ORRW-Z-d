import EscapeFirstHit
import GaussianEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}

/-- The endpoint premise in the integer-time occupation estimates follows
from the projected Gaussian laws, including for non-diagonal covariance. -/
theorem gaussian_free_endpoint (hd : 1 ≤ d) (A : ℝ) :
    FreeEndpointLower d (gaussianEndpointConstant d A) A := by
  intro Ξ _ B n hn
  exact free_endpoint_lower hd A B n (by omega)

variable {Ξ : Type} [MeasurableSpace Ξ]

theorem gaussian_occupation_lower_killed (hd : 1 ≤ d) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ξ : Type) [MeasurableSpace Ξ]
      (B : OccupationBrownian d Ξ) (y : Cell d) (E : Finset (Cell d)) (ρ : ℝ),
      0 < ρ → (∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 2 * ρ < dist x x') → ∀ n : ℕ, 2 ≤ n →
      ρ ≤ Real.sqrt n → (∀ x ∈ E, ‖x - y‖ ≤ A * Real.sqrt n) →
      (E.card : ℝ) * ((gaussianEndpointConstant d A / 2) * (ρ / Real.sqrt n) ^ d) ≤
        B.law.real {b | (∃ x ∈ E, ‖y + B.path (n : ℝ) b - x‖ ≤ ρ) ∧
          ∀ j ≤ n, ‖B.path (j : ℝ) b‖ ≤ K * Real.sqrt n} := by
  obtain ⟨K, hK, kill⟩ := killed_endpoint_lower.{0} hd A
  refine ⟨K, hK, ?_⟩
  intro Ω _ B y E ρ hρ hsep n hn hρn hfar
  have hP : MeasurableSet {b : Ω | ∀ j ≤ n, ‖B.path (j : ℝ) b‖ ≤ K * Real.sqrt n} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (B.measurablePath _).norm measurable_const
  rw [nearSet_eq_sum B y E hsep n _ hP, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x hx => kill B n hn ρ hρ hρn (x-y) (hfar x hx)

/-- Uniform first-hit estimate, including time zero in the occupation upper bound. -/
theorem gaussian_hit_mass_lower (hd : 4 ≤ d) {A : ℝ} (hA0 : 0 ≤ A)
    (B : OccupationBrownian d Ξ) (y : Cell d) {D : Set (Cell d)} (hD : MeasurableSet D)
    (E : Finset (Cell d)) (hne : E.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 2 * ρ < dist x x')
    (hED : ∀ x ∈ E, Metric.closedBall x ρ ⊆ D) (n₁ N : ℕ) (hn₁ : 2 ≤ n₁)
    (hρn : ρ ≤ Real.sqrt n₁) (hfar : ∀ x ∈ E, ‖x - y‖ ≤ A * Real.sqrt n₁) :
    ((N + 1 - n₁ : ℕ) : ℝ) * ((E.card : ℝ) *
      (gaussianEndpointConstant d A * (ρ / Real.sqrt N) ^ d)) ≤
      (2 + (1 + Real.exp (1 / 2)) * (E.card : ℝ) ^ (2 / (d : ℝ)) * (ρ ^ 2 / 0.9)) *
        B.law.real (hitBy B y D N) := by
  have dim : 1 ≤ d := by omega
  have hk : 1 ≤ (E.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr hne : 1 ≤ E.card)
  refine (hit_mass_lower (gaussianEndpointConstant_pos dim A).le (gaussian_free_endpoint dim A)
    B y hD E hρ hsep hED n₁ N hn₁ hρn hfar hA0).trans ?_
  exact mul_le_mul_of_nonneg_right (gb_sum_le hd hk hρ N) measureReal_nonneg
end ORRW.Theorem11.Coupling
