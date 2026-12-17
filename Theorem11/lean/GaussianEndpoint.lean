import GaussianEndpointBox
import KilledScale

/- Uniform endpoint lower bounds for the original OccupationBrownian interface.
Confinement refers to the integer observations through and including n. -/
open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation GaussianEndpoint

/-- The explicit free constant. The confined constant is half of this. -/
noncomputable def gaussianEndpointConstant (d : ℕ) (A : ℝ) : ℝ :=
  (floorDensity A / Real.sqrt d)^d

theorem gaussianEndpointConstant_pos {d : ℕ} (hd : 1 ≤ d) (A : ℝ) :
    0 < gaussianEndpointConstant d A := by
  have dp : 0 < d := hd
  exact pow_pos (div_pos (floorDensity_pos A) (by positivity)) _

/-- Uniform unrestricted endpoint estimate. In fact one integer step suffices. -/
theorem free_endpoint_lower {d : ℕ} (hd : 1 ≤ d) (A : ℝ) {Ξ : Type*} [MeasurableSpace Ξ]
    (B : OccupationBrownian d Ξ) (n : ℕ) (hn : 1 ≤ n)
    (ρ : ℝ) (hr : 0 < ρ) (hρ : ρ ≤ Real.sqrt n)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ A * Real.sqrt n) :
    gaussianEndpointConstant d A * (ρ / Real.sqrt n)^d ≤
      B.law.real {b | ‖B.path n b - x‖ ≤ ρ} := by
  have dn : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have ds : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt dn
  have dp : 0 < Real.sqrt d := by linarith
  have np : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let r := (ρ / Real.sqrt n) / (2 * Real.sqrt d)
  have rp : 0 < r := by unfold r; positivity
  have rs : r ≤ 1 := by
    unfold r
    rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt d)]
    linarith only [ds, (div_le_one np).mpr hρ]
  have size : 2 * Real.sqrt n * (Real.sqrt d * r) ≤ ρ := by
    apply le_of_eq
    unfold r
    field_simp
    ring
  obtain ⟨y,hy,bd⟩ := centre_preimage B hn x hx
  let S := {v : EuclideanSpace ℝ (Fin d) | ‖v-x‖ ≤ ρ}
  have ms : MeasurableSet S :=
    measurableSet_le (measurable_id.sub measurable_const).norm measurable_const
  have distLaw : B.law.real {b | ‖B.path n b - x‖ ≤ ρ} =
      (standard d).real (GaussianEndpoint.image B n ⁻¹' S) := by
    change (B.law (B.path n ⁻¹' S)).toReal = ((standard d) _).toReal
    rw [← Measure.map_apply (B.measurablePath n) ms, endpoint_law,
      Measure.map_apply (image_measurable B n) ms]
  haveI : IsProbabilityMeasure (standard d) := by unfold standard; infer_instance
  rw [distLaw, gaussianEndpointConstant, ← mul_pow]
  have scalar : floorDensity A / Real.sqrt d * (ρ / Real.sqrt n) =
      floorDensity A * (2*r) := by unfold r; ring
  rw [scalar]
  exact (box_mass y bd rp rs).trans (measureReal_mono (box_subset B n x y hy rp.le size))

/-- One confinement multiple works simultaneously for all allowed motions,
times, radii and centres. -/
theorem killed_endpoint_lower {d : ℕ} (hd : 1 ≤ d) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
      (n : ℕ), 2 ≤ n → ∀ ρ : ℝ, 0 < ρ → ρ ≤ Real.sqrt n →
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ A * Real.sqrt n →
      (gaussianEndpointConstant d A / 2) * (ρ / Real.sqrt n)^d ≤
        B.law.real {b | ‖B.path n b - x‖ ≤ ρ ∧
          ∀ j ≤ n, ‖B.path j b‖ ≤ K * Real.sqrt n} := by
  obtain ⟨K, hk, useK⟩ := killed_of_free hd (gaussianEndpointConstant_pos hd A)
  refine ⟨K,hk,?_⟩
  intro Ξ _ B n hn ρ hr hρ x hx
  exact useK B n hn ρ hr x (free_endpoint_lower hd A B n (by omega) ρ hr hρ x hx)

/-- The existential form giving both estimates with one choice of constants
made before the sample space or any other instance data. -/
theorem gaussian_endpoint_bounds {d : ℕ} (hd : 1 ≤ d) (A : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
      (n : ℕ), 2 ≤ n → ∀ ρ : ℝ, 0 < ρ → ρ ≤ Real.sqrt n →
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ A * Real.sqrt n →
      c * (ρ / Real.sqrt n)^d ≤ B.law.real {b | ‖B.path n b - x‖ ≤ ρ} ∧
      (c / 2) * (ρ / Real.sqrt n)^d ≤ B.law.real {b | ‖B.path n b - x‖ ≤ ρ ∧
          ∀ j ≤ n, ‖B.path j b‖ ≤ K * Real.sqrt n} := by
  obtain ⟨K,hk,confined⟩ := killed_endpoint_lower hd A
  refine ⟨_,K,gaussianEndpointConstant_pos hd A,hk,?_⟩
  intro Ξ _ B n hn ρ hr hρ x hx
  exact ⟨free_endpoint_lower hd A B n (by omega) ρ hr hρ x hx,
    confined B n hn ρ hr hρ x hx⟩

end ORRW.Theorem11.Coupling
