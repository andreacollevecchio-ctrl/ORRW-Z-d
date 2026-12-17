import GaussianEndpointLaw

/- A density estimate for standard coordinates, followed by a finite product. -/
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal Matrix InnerProductSpace Real

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation
namespace GaussianEndpoint

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Minimum standard normal density used in a box centred at a preimage. -/
noncomputable def floorDensity (A : ℝ) : ℝ := gaussianPDFReal 0 1 (2*A+1)

theorem floorDensity_pos (A : ℝ) : 0 < floorDensity A :=
  gaussianPDFReal_pos 0 1 _ one_ne_zero

theorem density_on_interval {A a r t : ℝ} (ha : |a| ≤ 2*A) (hr : r ≤ 1)
    (ht : t ∈ Icc (a-r) (a+r)) : floorDensity A ≤ gaussianPDFReal 0 1 t := by
  have ab : |t| ≤ 2*A+1 := by
    obtain ⟨lo,hi⟩ := abs_le.mp ha
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have sq : t^2 ≤ (2*A+1)^2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) ab 2
  unfold floorDensity gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  simp only [NNReal.coe_one, sub_zero]
  linarith only [sq]

theorem interval_mass {A a r : ℝ} (ha : |a| ≤ 2*A) (hp : 0 < r) (hr : r ≤ 1) :
    floorDensity A * (2*r) ≤ (gaussianReal 0 1).real (Icc (a-r) (a+r)) := by
  have nn : 0 ≤ ∫ t in Icc (a-r) (a+r), gaussianPDFReal 0 1 t :=
    setIntegral_nonneg measurableSet_Icc (fun t _ => gaussianPDFReal_nonneg 0 1 t)
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal nn]
  have est := setIntegral_ge_of_const_le (μ := volume) (s := Icc (a-r) (a+r))
    (f := gaussianPDFReal 0 1) (c := floorDensity A) measurableSet_Icc (by simp)
    (fun _ ht => density_on_interval ha hr ht) (integrable_gaussianPDFReal 0 1).integrableOn
  rw [Real.volume_real_Icc_of_le (by linarith : a-r ≤ a+r),
    show a+r-(a-r) = 2*r by ring] at est
  exact est

def box (y : V) (r : ℝ) : Set (Fin d → ℝ) :=
  univ.pi (fun i => Icc (y i-r) (y i+r))

theorem box_mass {A r : ℝ} (y : V) (hy : ‖y‖ ≤ 2*A) (hp : 0 < r) (hr : r ≤ 1) :
    (floorDensity A * (2*r))^d ≤ (standard d).real (box y r) := by
  unfold standard box
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have h (i : Fin d) : |y i| ≤ 2*A := (PiLp.norm_apply_le y i).trans hy
  calc
    _ = ∏ _i : Fin d, floorDensity A * (2*r) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ =>
      mul_nonneg (floorDensity_pos A).le (by positivity)) (fun i _ => interval_mass (h i) hp hr)

theorem box_norm (y : V) {r : ℝ} (hr : 0 ≤ r) (z : Fin d → ℝ) (hz : z ∈ box y r) :
    ‖(WithLp.equiv 2 _).symm z - y‖ ≤ Real.sqrt d * r := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _i : Fin d, r^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := hz i (mem_univ i)
      have h' : |z i - y i| ≤ r := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      exact pow_le_pow_left₀ (abs_nonneg _) h' 2
    _ = _ := by simp

/-- Any point in the box maps into the prescribed endpoint ball. -/
theorem box_subset (B : OccupationBrownian d Ξ) (n : ℕ) (x y : V) (hy : root B n y = x)
    {r ρ : ℝ} (hr : 0 ≤ r) (size : 2 * Real.sqrt n * (Real.sqrt d * r) ≤ ρ) :
    box y r ⊆ image B n ⁻¹' {v : V | ‖v-x‖ ≤ ρ} := by
  intro z hz
  change ‖root B n ((WithLp.equiv 2 _).symm z) - x‖ ≤ ρ
  rw [← hy, ← map_sub]
  exact (root_bounds B n _).2.trans
    ((mul_le_mul_of_nonneg_left (box_norm y hr z hz) (by positivity)).trans size)
end GaussianEndpoint
end ORRW.Theorem11.Coupling
