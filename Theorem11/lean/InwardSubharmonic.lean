/-
  Task 76, part 1.  Uniform one-step subharmonicity of a Gaussian radial test function.


  For `ℓ > 0` put `λ = 40 d` and `F_ℓ(y) = exp(-λ ‖y‖² / ℓ²)` (`ihitF`).  For every
  `OccupationBrownian` (any covariance with quadratic form between `0.9` and `1.1` times the
  squared norm; coordinates may be correlated) and every `y` with `ℓ/4 ≤ ‖y‖ ≤ 16 ℓ`,
  `ℓ ≥ ihitScale d`:

      F_ℓ(y) ≤ E F_ℓ(y + B_1)                                    (`ihit_one_step`).

  Proof.  `F(y+Z) = F(y) e^{-(u+v)}`, `u = 2κ⟪y,Z⟫`, `v = κ‖Z‖²`, `κ = λ/ℓ²`.
  Pointwise `e^{-w} ≥ 1 - w + w²/3 - |w|³` (`ihit_exp_cubic`; from `(1 - w/3)³ ≤ e^{-w}` on
  `[0,3]` and the quadratic bound for `w ≤ 0`), hence (`ihit_exp_lower`)
      e^{-(u+v)} ≥ 1 - u - v + u²/6 - v²/3 - 4|u|³ - 4v³.
  Only one-dimensional Gaussian marginals and norm moments are used:
  `E⟪y,Z⟫ = 0`, `E⟪y,Z⟫² = rate y ≥ 0.9‖y‖²`, `E‖Z‖² ≤ 1.1 d`, `E‖Z‖^p ≤ ihitMom d p`.
  With `w = 1/ℓ`, `κ = 40 d w²`, `κ ℓ = 40 d w` the remaining inequality is
  `44d²w² + (1600/3)d²w⁴M₄ + 4(1280dw)³M₃ + 256000 d³w⁶M₆ ≤ 60 d²w²` (`ihit_step_arith`),
  true once `w · ihitErr d ≤ 16`.
-/
import OccupationGaussianMoments
import BrownianTubeProbability

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation

section Subharmonic

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The exponent rate `λ = 40 d`. -/
noncomputable def ihitLam (d : ℕ) : ℝ := 40 * (d : ℝ)

/-- The radial test function `exp(-λ ‖y‖² / ℓ²)`. -/
noncomputable def ihitF (d : ℕ) (ℓ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(ihitLam d * ‖y‖ ^ 2 / ℓ ^ 2))

/-- Moment constant for `‖B_1‖^p` (dimension and order only). -/
noncomputable def ihitMom (d p : ℕ) : ℝ := vectorNormalMoment d p * Real.sqrt 1.1 ^ p

/-- Error constant. -/
noncomputable def ihitErr (d : ℕ) : ℝ :=
  1600 / 3 * ihitMom d 4 + 8388608000 * (d : ℝ) * ihitMom d 3 + 256000 * (d : ℝ) * ihitMom d 6

/-- Scale threshold for the one-step inequality (dimension only). -/
noncomputable def ihitScale (d : ℕ) : ℝ := max 1 (ihitErr d / 16)

theorem ihitLam_nonneg (d : ℕ) : 0 ≤ ihitLam d := by
  unfold ihitLam
  positivity

theorem ihitMom_nonneg (d p : ℕ) : 0 ≤ ihitMom d p :=
  mul_nonneg (vectorNormalMoment_nonneg d p) (pow_nonneg (Real.sqrt_nonneg _) p)

theorem ihitF_pos (d : ℕ) (ℓ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : 0 < ihitF d ℓ y :=
  Real.exp_pos _

theorem ihitF_le_one (d : ℕ) (ℓ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ihitF d ℓ y ≤ 1 := by
  unfold ihitF
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg (mul_nonneg (ihitLam_nonneg d) (sq_nonneg _)) (sq_nonneg _)

theorem continuous_ihitF (d : ℕ) (ℓ : ℝ) : Continuous (ihitF d ℓ) := by
  show Continuous (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-(ihitLam d * ‖y‖ ^ 2 / ℓ ^ 2)))
  fun_prop

/-- Factorisation of the radial test function along an increment. -/
theorem ihitF_add (d : ℕ) (ℓ : ℝ) (y z : EuclideanSpace ℝ (Fin d)) :
    ihitF d ℓ (y + z) = ihitF d ℓ y *
      Real.exp (-(2 * (ihitLam d / ℓ ^ 2) * ⟪y, z⟫_ℝ + ihitLam d / ℓ ^ 2 * ‖z‖ ^ 2)) := by
  unfold ihitF
  rw [← Real.exp_add, norm_add_sq_real]
  congr 1
  ring

/-- `e^{-w} ≥ 1 - w + w²/3 - |w|³` for every real `w`. -/
theorem ihit_exp_cubic (w : ℝ) : 1 - w + w ^ 2 / 3 - |w| ^ 3 ≤ Real.exp (-w) := by
  have a3 : 0 ≤ |w| ^ 3 := pow_nonneg (abs_nonneg w) 3
  have w2 : 0 ≤ w ^ 2 := sq_nonneg w
  rcases le_total w 0 with hw | hw
  · have h := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr hw)
    have e2 : (-w) ^ 2 = w ^ 2 := by ring
    linarith
  · have habs : |w| ^ 3 = w ^ 3 := by rw [abs_of_nonneg hw]
    have w3 : 0 ≤ w ^ 3 := pow_nonneg hw 3
    rcases le_total w 3 with h3 | h3
    · have h := Real.one_sub_div_pow_le_exp_neg (n := 3) (t := w) (by push_cast; linarith)
      have e : (1 - w / ((3 : ℕ) : ℝ)) ^ 3 = 1 - w + w ^ 2 / 3 - w ^ 3 / 27 := by
        push_cast
        ring
      linarith
    · have hp := Real.exp_pos (-w)
      have hc : 0 ≤ w ^ 2 * (w - 3) := mul_nonneg w2 (by linarith)
      nlinarith

/-- Lower bound for `e^{-(u+v)}` with `v ≥ 0`, splitting the linear and quadratic parts. -/
theorem ihit_exp_lower (u v : ℝ) (hv : 0 ≤ v) :
    1 - u - v + u ^ 2 / 6 - v ^ 2 / 3 - 4 * |u| ^ 3 - 4 * v ^ 3 ≤ Real.exp (-(u + v)) := by
  have h := ihit_exp_cubic (u + v)
  have h1 : u ^ 2 / 2 - v ^ 2 ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u + 2 * v)]
  have h2 : |u + v| ≤ |u| + v :=
    (abs_add_le u v).trans (le_of_eq (by rw [abs_of_nonneg hv]))
  have h3 : |u + v| ^ 3 ≤ (|u| + v) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h2 3
  have h4 : (|u| + v) ^ 3 ≤ 4 * (|u| ^ 3 + v ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (abs_nonneg u) hv) (sq_nonneg (|u| - v))]
  linarith

/-- The polynomial inequality behind the one-step bound, in `w = 1/ℓ`. -/
theorem ihit_step_arith {D κ t w M3 M4 M6 : ℝ} (hd : 1 ≤ D) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hκ : κ = 40 * D * w ^ 2) (hq : κ * t = 40 * D * w)
    (_hM3 : 0 ≤ M3) (hM4 : 0 ≤ M4) (hM6 : 0 ≤ M6)
    (hK : w * (1600 / 3 * M4 + 8388608000 * D * M3 + 256000 * D * M6) ≤ 16) :
    κ * (11 / 10 * D) + κ ^ 2 / 3 * M4 + 4 * (32 * (κ * t)) ^ 3 * M3 + 4 * κ ^ 3 * M6 ≤
      3 / 80 * (κ * t) ^ 2 := by
  rw [hq, hκ]
  have hw2 : w ^ 2 ≤ w := by nlinarith [mul_le_mul_of_nonneg_left hw1 hw0.le]
  have h3 : w ^ 3 ≤ 1 := pow_le_one₀ hw0.le hw1
  have hw4 : w ^ 4 ≤ w := by nlinarith [mul_le_mul_of_nonneg_left h3 hw0.le]
  have hd0 : 0 ≤ D := by linarith
  have hb : 1600 / 3 * w ^ 2 * M4 + 8388608000 * D * w * M3 + 256000 * D * w ^ 4 * M6 ≤ 16 := by
    nlinarith [mul_le_mul_of_nonneg_right hw2 hM4,
      mul_le_mul_of_nonneg_right hw4 (mul_nonneg hd0 hM6)]
  have hdw : 0 ≤ D ^ 2 * w ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hb hdw]

/-- Norm moments of `B_1` of every order `p ≥ 1`, from the one-dimensional marginals only. -/
theorem ihit_moment (B : OccupationBrownian d Ξ) (p : ℕ) (hp : 1 ≤ p) :
    Integrable (fun w => ‖B.path 1 w‖ ^ p) B.law ∧
      ∫ w, ‖B.path 1 w‖ ^ p ∂B.law ≤ ihitMom d p := by
  letI := B.probability
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have cap : ∀ i, (((1 : ℝ≥0) * B.rate (e i) : ℝ≥0) : ℝ) ≤ 1.1 := by
    intro i
    have h := (B.spectrum (e i)).2
    have h' : (B.rate (e i) : ℝ) ≤ 1.1 := by
      simpa only [e.norm_eq_one, one_pow, mul_one] using h
    rw [NNReal.coe_mul, NNReal.coe_one, one_mul]
    exact h'
  have law : ∀ i, B.law.map (fun w => ⟪e i, B.path 1 w⟫_ℝ) =
      gaussianReal 0 ((1 : ℝ≥0) * B.rate (e i)) := by
    intro i
    have h := projection_law B 1 (e i)
    simpa only [Nat.cast_one] using h
  have h := gaussianVectorMoment B.law (fun w => B.path 1 w) (B.measurablePath 1) e p hp
    (fun i => (1 : ℝ≥0) * B.rate (e i)) 1.1 law cap
  simp only [Fintype.card_fin] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **Uniform one-step subharmonicity** on the annulus `ℓ/4 ≤ ‖y‖ ≤ 16 ℓ`. -/
theorem ihit_one_step (B : OccupationBrownian d Ξ) (hd : 1 ≤ d) {ℓ : ℝ} (hℓ : ihitScale d ≤ ℓ)
    (y : EuclideanSpace ℝ (Fin d)) (hy1 : ℓ / 4 ≤ ‖y‖) (hy2 : ‖y‖ ≤ 16 * ℓ) :
    ihitF d ℓ y ≤ ∫ b, ihitF d ℓ (y + B.path 1 b) ∂B.law := by
  haveI := B.probability
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hℓne : ℓ ≠ 0 := hℓ0.ne'
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = ihitLam d / ℓ ^ 2 := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκdef]; exact div_nonneg (ihitLam_nonneg d) (sq_nonneg _)
  -- moments of the increment
  have hM := blockMoments B 1
  have iP : Integrable (fun b => ⟪y, B.path 1 b⟫_ℝ) B.law := by
    simpa only [Nat.cast_one] using hM.int1 y
  have iQ : Integrable (fun b => ⟪y, B.path 1 b⟫_ℝ ^ 2) B.law := by
    simpa only [Nat.cast_one] using hM.int2 y
  have mP : ∫ b, ⟪y, B.path 1 b⟫_ℝ ∂B.law = 0 := by
    simpa only [Nat.cast_one] using hM.mean1 y
  have mQ : ∫ b, ⟪y, B.path 1 b⟫_ℝ ^ 2 ∂B.law = (B.rate y : ℝ) := by
    simpa only [Nat.cast_one, one_mul] using hM.mean2 y
  have i2 : Integrable (fun b => ‖B.path 1 b‖ ^ 2) B.law := by
    simpa only [Nat.cast_one] using integrable_norm_sq B 1 hM
  have h2 : ∫ b, ‖B.path 1 b‖ ^ 2 ∂B.law ≤ 11 / 10 * d := by
    have h := integral_norm_sq_le B 1
    simp only [Nat.cast_one, mul_one] at h
    rw [show (1.1 : ℝ) = 11 / 10 by norm_num] at h
    exact h
  obtain ⟨i3, h3⟩ := ihit_moment B 3 (by norm_num)
  obtain ⟨i4, h4⟩ := ihit_moment B 4 (by norm_num)
  obtain ⟨i6, h6⟩ := ihit_moment B 6 (by norm_num)
  have hr : 9 / 10 * ‖y‖ ^ 2 ≤ (B.rate y : ℝ) := by
    have h := (B.spectrum y).1
    rw [show (0.9 : ℝ) = 9 / 10 by norm_num] at h
    exact h
  -- the pointwise lower bound
  have point : ∀ b, ihitF d ℓ y *
      (1 + (2 * κ ^ 2 / 3 * ⟪y, B.path 1 b⟫_ℝ ^ 2 - 2 * κ * ⟪y, B.path 1 b⟫_ℝ) -
        (κ * ‖B.path 1 b‖ ^ 2 + κ ^ 2 / 3 * ‖B.path 1 b‖ ^ 4 +
          4 * (2 * κ * ‖y‖) ^ 3 * ‖B.path 1 b‖ ^ 3 + 4 * κ ^ 3 * ‖B.path 1 b‖ ^ 6)) ≤
      ihitF d ℓ (y + B.path 1 b) := by
    intro b
    rw [ihitF_add, ← hκdef]
    refine mul_le_mul_of_nonneg_left ?_ (ihitF_pos d ℓ y).le
    have h := ihit_exp_lower (2 * κ * ⟪y, B.path 1 b⟫_ℝ) (κ * ‖B.path 1 b‖ ^ 2)
      (mul_nonneg κ0 (sq_nonneg _))
    have hu : |2 * κ * ⟪y, B.path 1 b⟫_ℝ| ≤ 2 * κ * ‖y‖ * ‖B.path 1 b‖ := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * κ)]
      nlinarith [abs_real_inner_le_norm y (B.path 1 b), κ0]
    have hu3 := pow_le_pow_left₀ (abs_nonneg _) hu 3
    linarith
  -- integrability
  have iQc : Integrable (fun b => 2 * κ ^ 2 / 3 * ⟪y, B.path 1 b⟫_ℝ ^ 2) B.law :=
    iQ.const_mul _
  have iPc : Integrable (fun b => 2 * κ * ⟪y, B.path 1 b⟫_ℝ) B.law := iP.const_mul _
  have iL : Integrable (fun b => 2 * κ ^ 2 / 3 * ⟪y, B.path 1 b⟫_ℝ ^ 2 -
      2 * κ * ⟪y, B.path 1 b⟫_ℝ) B.law := iQc.sub iPc
  have i1 : Integrable (fun _ : Ξ => (1 : ℝ)) B.law := integrable_const 1
  have i1L : Integrable (fun b => 1 + (2 * κ ^ 2 / 3 * ⟪y, B.path 1 b⟫_ℝ ^ 2 -
      2 * κ * ⟪y, B.path 1 b⟫_ℝ)) B.law := i1.add iL
  have i2c : Integrable (fun b => κ * ‖B.path 1 b‖ ^ 2) B.law := i2.const_mul _
  have i4c : Integrable (fun b => κ ^ 2 / 3 * ‖B.path 1 b‖ ^ 4) B.law := i4.const_mul _
  have i3c : Integrable (fun b => 4 * (2 * κ * ‖y‖) ^ 3 * ‖B.path 1 b‖ ^ 3) B.law :=
    i3.const_mul _
  have i6c : Integrable (fun b => 4 * κ ^ 3 * ‖B.path 1 b‖ ^ 6) B.law := i6.const_mul _
  have iAB : Integrable (fun b => κ * ‖B.path 1 b‖ ^ 2 + κ ^ 2 / 3 * ‖B.path 1 b‖ ^ 4) B.law :=
    i2c.add i4c
  have iABC : Integrable (fun b => κ * ‖B.path 1 b‖ ^ 2 + κ ^ 2 / 3 * ‖B.path 1 b‖ ^ 4 +
      4 * (2 * κ * ‖y‖) ^ 3 * ‖B.path 1 b‖ ^ 3) B.law := iAB.add i3c
  have iErr : Integrable (fun b => κ * ‖B.path 1 b‖ ^ 2 + κ ^ 2 / 3 * ‖B.path 1 b‖ ^ 4 +
      4 * (2 * κ * ‖y‖) ^ 3 * ‖B.path 1 b‖ ^ 3 + 4 * κ ^ 3 * ‖B.path 1 b‖ ^ 6) B.law :=
    iABC.add i6c
  have iG : Integrable (fun b => 1 + (2 * κ ^ 2 / 3 * ⟪y, B.path 1 b⟫_ℝ ^ 2 -
      2 * κ * ⟪y, B.path 1 b⟫_ℝ) - (κ * ‖B.path 1 b‖ ^ 2 + κ ^ 2 / 3 * ‖B.path 1 b‖ ^ 4 +
      4 * (2 * κ * ‖y‖) ^ 3 * ‖B.path 1 b‖ ^ 3 + 4 * κ ^ 3 * ‖B.path 1 b‖ ^ 6)) B.law :=
    i1L.sub iErr
  have iF : Integrable (fun b => ihitF d ℓ (y + B.path 1 b)) B.law :=
    Integrable.of_mem_Icc 0 1
      ((continuous_ihitF d ℓ).measurable.comp (measurable_const.add (B.measurablePath 1))).aemeasurable
      (ae_of_all _ fun b => ⟨(ihitF_pos d ℓ _).le, ihitF_le_one d ℓ _⟩)
  -- integrals
  have one : ∫ _ : Ξ, (1 : ℝ) ∂B.law = 1 := by simp
  have eErr : ∫ b, (κ * ‖B.path 1 b‖ ^ 2 + κ ^ 2 / 3 * ‖B.path 1 b‖ ^ 4 +
      4 * (2 * κ * ‖y‖) ^ 3 * ‖B.path 1 b‖ ^ 3 + 4 * κ ^ 3 * ‖B.path 1 b‖ ^ 6) ∂B.law =
      κ * ∫ b, ‖B.path 1 b‖ ^ 2 ∂B.law + κ ^ 2 / 3 * ∫ b, ‖B.path 1 b‖ ^ 4 ∂B.law +
        4 * (2 * κ * ‖y‖) ^ 3 * ∫ b, ‖B.path 1 b‖ ^ 3 ∂B.law +
        4 * κ ^ 3 * ∫ b, ‖B.path 1 b‖ ^ 6 ∂B.law := by
    rw [integral_add iABC i6c, integral_add iAB i3c, integral_add i2c i4c,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have eG : ∫ b, (1 + (2 * κ ^ 2 / 3 * ⟪y, B.path 1 b⟫_ℝ ^ 2 - 2 * κ * ⟪y, B.path 1 b⟫_ℝ) -
      (κ * ‖B.path 1 b‖ ^ 2 + κ ^ 2 / 3 * ‖B.path 1 b‖ ^ 4 +
        4 * (2 * κ * ‖y‖) ^ 3 * ‖B.path 1 b‖ ^ 3 + 4 * κ ^ 3 * ‖B.path 1 b‖ ^ 6)) ∂B.law =
      1 + (2 * κ ^ 2 / 3 * (B.rate y : ℝ) - 2 * κ * 0) -
        (κ * ∫ b, ‖B.path 1 b‖ ^ 2 ∂B.law + κ ^ 2 / 3 * ∫ b, ‖B.path 1 b‖ ^ 4 ∂B.law +
          4 * (2 * κ * ‖y‖) ^ 3 * ∫ b, ‖B.path 1 b‖ ^ 3 ∂B.law +
          4 * κ ^ 3 * ∫ b, ‖B.path 1 b‖ ^ 6 ∂B.law) := by
    rw [integral_sub i1L iErr, integral_add i1 iL, integral_sub iQc iPc, integral_const_mul,
      integral_const_mul, mQ, mP, one, eErr]
  -- the arithmetic
  have w0 : 0 < ℓ⁻¹ := inv_pos.mpr hℓ0
  have w1 : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ1
  have hwt : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ hℓne
  have hκw : κ = 40 * (d : ℝ) * ℓ⁻¹ ^ 2 := by
    rw [hκdef]
    unfold ihitLam
    ring
  have hqw : κ * ℓ = 40 * (d : ℝ) * ℓ⁻¹ := by
    rw [hκw]
    calc 40 * (d : ℝ) * ℓ⁻¹ ^ 2 * ℓ = 40 * (d : ℝ) * ℓ⁻¹ * (ℓ⁻¹ * ℓ) := by ring
      _ = 40 * (d : ℝ) * ℓ⁻¹ := by rw [hwt, mul_one]
  have hE : ihitErr d ≤ 16 * ℓ := by
    have := (le_max_right 1 (ihitErr d / 16)).trans hℓ
    linarith
  have hK : ℓ⁻¹ * ihitErr d ≤ 16 := by
    calc ℓ⁻¹ * ihitErr d ≤ ℓ⁻¹ * (16 * ℓ) := mul_le_mul_of_nonneg_left hE w0.le
      _ = 16 := by rw [mul_comm 16 ℓ, ← mul_assoc, hwt, one_mul]
  have key := ihit_step_arith hdR w0 w1 hκw hqw (ihitMom_nonneg d 3) (ihitMom_nonneg d 4)
    (ihitMom_nonneg d 6) hK
  have a1 : κ * ∫ b, ‖B.path 1 b‖ ^ 2 ∂B.law ≤ κ * (11 / 10 * d) :=
    mul_le_mul_of_nonneg_left h2 κ0
  have a2 : κ ^ 2 / 3 * ∫ b, ‖B.path 1 b‖ ^ 4 ∂B.law ≤ κ ^ 2 / 3 * ihitMom d 4 :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have nny : 0 ≤ 2 * κ * ‖y‖ := mul_nonneg (mul_nonneg zero_le_two κ0) (norm_nonneg y)
  have a3 : 4 * (2 * κ * ‖y‖) ^ 3 * ∫ b, ‖B.path 1 b‖ ^ 3 ∂B.law ≤
      4 * (2 * κ * ‖y‖) ^ 3 * ihitMom d 3 :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (pow_nonneg nny 3))
  have a3' : (2 * κ * ‖y‖) ^ 3 ≤ (32 * (κ * ℓ)) ^ 3 :=
    pow_le_pow_left₀ nny (by nlinarith [mul_le_mul_of_nonneg_left hy2 κ0]) 3
  have a3'' : 4 * (2 * κ * ‖y‖) ^ 3 * ihitMom d 3 ≤ 4 * (32 * (κ * ℓ)) ^ 3 * ihitMom d 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3' (by norm_num)) (ihitMom_nonneg d 3)
  have a4 : 4 * κ ^ 3 * ∫ b, ‖B.path 1 b‖ ^ 6 ∂B.law ≤ 4 * κ ^ 3 * ihitMom d 6 :=
    mul_le_mul_of_nonneg_left h6 (mul_nonneg (by norm_num) (pow_nonneg κ0 3))
  have b1 : 2 * κ ^ 2 / 3 * (9 / 10 * ‖y‖ ^ 2) ≤ 2 * κ ^ 2 / 3 * (B.rate y : ℝ) :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  have b2 : (ℓ / 4) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by linarith) hy1 2
  have b3 : 2 * κ ^ 2 / 3 * (9 / 10 * (ℓ / 4) ^ 2) ≤ 2 * κ ^ 2 / 3 * (9 / 10 * ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hG1 : 1 ≤ ∫ b, (1 + (2 * κ ^ 2 / 3 * ⟪y, B.path 1 b⟫_ℝ ^ 2 - 2 * κ * ⟪y, B.path 1 b⟫_ℝ) -
      (κ * ‖B.path 1 b‖ ^ 2 + κ ^ 2 / 3 * ‖B.path 1 b‖ ^ 4 +
        4 * (2 * κ * ‖y‖) ^ 3 * ‖B.path 1 b‖ ^ 3 + 4 * κ ^ 3 * ‖B.path 1 b‖ ^ 6)) ∂B.law := by
    rw [eG]
    linarith
  calc ihitF d ℓ y = ihitF d ℓ y * 1 := (mul_one _).symm
    _ ≤ ihitF d ℓ y * ∫ b, (1 + (2 * κ ^ 2 / 3 * ⟪y, B.path 1 b⟫_ℝ ^ 2 -
          2 * κ * ⟪y, B.path 1 b⟫_ℝ) - (κ * ‖B.path 1 b‖ ^ 2 + κ ^ 2 / 3 * ‖B.path 1 b‖ ^ 4 +
          4 * (2 * κ * ‖y‖) ^ 3 * ‖B.path 1 b‖ ^ 3 + 4 * κ ^ 3 * ‖B.path 1 b‖ ^ 6)) ∂B.law :=
        mul_le_mul_of_nonneg_left hG1 (ihitF_pos d ℓ y).le
    _ = ∫ b, ihitF d ℓ y * (1 + (2 * κ ^ 2 / 3 * ⟪y, B.path 1 b⟫_ℝ ^ 2 -
          2 * κ * ⟪y, B.path 1 b⟫_ℝ) - (κ * ‖B.path 1 b‖ ^ 2 + κ ^ 2 / 3 * ‖B.path 1 b‖ ^ 4 +
          4 * (2 * κ * ‖y‖) ^ 3 * ‖B.path 1 b‖ ^ 3 + 4 * κ ^ 3 * ‖B.path 1 b‖ ^ 6)) ∂B.law :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ b, ihitF d ℓ (y + B.path 1 b) ∂B.law := integral_mono (iG.const_mul _) iF point

/-- The same bound for the unit increment `B_{n+1} - B_n`. -/
theorem ihit_one_step_at (B : OccupationBrownian d Ξ) (hd : 1 ≤ d) {ℓ : ℝ}
    (hℓ : ihitScale d ≤ ℓ) (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) (hy1 : ℓ / 4 ≤ ‖y‖)
    (hy2 : ‖y‖ ≤ 16 * ℓ) :
    ihitF d ℓ y ≤
      ∫ b, ihitF d ℓ (y + (B.path ((n + 1 : ℕ) : ℝ) b - B.path (n : ℝ) b)) ∂B.law := by
  have h := ihit_one_step (shiftBM B n) hd hℓ y hy1 hy2
  have e : ∀ b, (shiftBM B n).path 1 b = B.path ((n + 1 : ℕ) : ℝ) b - B.path (n : ℝ) b := by
    intro b
    show B.path ((n : ℝ) + 1) b - B.path (n : ℝ) b = _
    rw [Nat.cast_add, Nat.cast_one]
  simp only [e] at h
  exact h

end Subharmonic

end ORRW.Theorem11.Coupling
