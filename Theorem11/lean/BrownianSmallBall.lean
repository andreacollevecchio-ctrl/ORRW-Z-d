/-
  Task 64, part 2a.  A small-ball bound for the occupation Brownian motion at an integer time.

  `smallBall`: for `n ≥ 1`, `ρ > 0` and every centre `w`,
      `P(‖B_n − w‖ ≤ ρ) ≤ exp(1/2) · (ρ² / (0.9 n))^(d/2)`.
  Only the one-dimensional marginals (`projection_law`) and the spectral bound `rate ≥ 0.9‖·‖²` are used.
  Proof: `1_{‖y‖≤ρ} ≤ e^{1/2} exp(−‖y‖²/(2ρ²))`, the Gaussian Fourier identity on `EuclideanSpace ℝ (Fin d)`
  (`gauss_fourier`, from `GaussianFourier.integral_cexp_neg_mul_sq_norm_add`), Fubini over `volume × law`,
  `E exp(i⟪z,B_n⟫) = exp(−n·rate z/2)` and the Gaussian integral of `exp(−(β + 0.45 n)‖z‖²)`.

  
-/
import OccupationGaussianMoments
import BrownianPathLawIdentification

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace Real

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation

section Fourier

variable {d : ℕ}

/-- The Gaussian weight integral. -/
noncomputable def gK (d : ℕ) (β : ℝ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-β * ‖z‖ ^ 2)

theorem gK_eq (d : ℕ) {β : ℝ} (hβ : 0 < β) : gK d β = (π / β) ^ ((d : ℝ) / 2) := by
  unfold gK
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hβ, finrank_euclideanSpace_fin]

theorem gK_pos (d : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < gK d β := by
  rw [gK_eq d hβ]
  exact Real.rpow_pos_of_pos (div_pos Real.pi_pos hβ) _

theorem integrable_gauss_weight (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-β * ‖z‖ ^ 2)) := by
  have hb : (0 : ℝ) < ((β : ℂ)).re := by simpa using hβ
  have h0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
    hb 0 0
  refine h0.norm.congr (Filter.Eventually.of_forall (fun z => ?_))
  have e : Complex.exp (-(β : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * (((⟪(0 : EuclideanSpace ℝ (Fin d)), z⟫_ℝ : ℝ)) : ℂ)) =
      ((Real.exp (-β * ‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [zero_mul, add_zero, Complex.ofReal_exp]
    push_cast
    ring_nf
  show ‖Complex.exp (-(β : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * (((⟪(0 : EuclideanSpace ℝ (Fin d)), z⟫_ℝ : ℝ)) : ℂ))‖ =
    Real.exp (-β * ‖z‖ ^ 2)
  rw [e, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **Gaussian Fourier identity**: `∫ exp(−β‖z‖² + i⟪x,z⟫) dz = K(β) · exp(−‖x‖²/(4β))`. -/
theorem gauss_fourier (d : ℕ) {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d),
        Complex.exp (-(β : ℂ) * (‖z‖ : ℂ) ^ 2 + Complex.I * (((⟪x, z⟫_ℝ : ℝ)) : ℂ)) =
      ((gK d β * Real.exp (-‖x‖ ^ 2 / (4 * β)) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((β : ℂ)).re := by simpa using hβ
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
    hb Complex.I x
  have h0 := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hb
  have hK : ∫ z : EuclideanSpace ℝ (Fin d), Complex.exp (-(β : ℂ) * (‖z‖ : ℂ) ^ 2) =
      ((gK d β : ℝ) : ℂ) := by
    unfold gK
    rw [← integral_complex_ofReal]
    congr 1
    funext z
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [h1, ← h0, hK, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  rw [Complex.I_sq]
  ring

end Fourier

section SmallBall

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The integrand of the Fubini swap. -/
noncomputable def ballPhi (B : OccupationBrownian d Ξ) (n : ℕ) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (b : Ξ) : ℂ :=
  ((Real.exp (-β * ‖z‖ ^ 2) : ℝ) : ℂ) *
    Complex.exp (((⟪z, B.path (n : ℝ) b⟫_ℝ : ℝ) : ℂ) * Complex.I) *
    Complex.exp (-((⟪z, w⟫_ℝ : ℝ) : ℂ) * Complex.I)

theorem ballPhi_eq (B : OccupationBrownian d Ξ) (n : ℕ) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (b : Ξ) :
    Complex.exp (-(β : ℂ) * (‖z‖ : ℂ) ^ 2 +
        Complex.I * (((⟪B.path (n : ℝ) b - w, z⟫_ℝ : ℝ)) : ℂ)) = ballPhi B n β w z b := by
  unfold ballPhi
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [inner_sub_left, real_inner_comm z (B.path (n : ℝ) b), real_inner_comm z w]
  push_cast
  ring

theorem norm_ballPhi (B : OccupationBrownian d Ξ) (n : ℕ) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) (b : Ξ) :
    ‖ballPhi B n β w z b‖ = Real.exp (-β * ‖z‖ ^ 2) := by
  unfold ballPhi
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I]
  have : ‖Complex.exp (-((⟪z, w⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    have h := Complex.norm_exp_ofReal_mul_I (-(⟪z, w⟫_ℝ))
    simpa using h
  rw [this, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  ring

theorem measurable_ballPhi (B : OccupationBrownian d Ξ) (n : ℕ) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : Ξ × EuclideanSpace ℝ (Fin d) => ballPhi B n β w p.2 p.1) := by
  unfold ballPhi
  have h1 : Measurable (fun p : Ξ × EuclideanSpace ℝ (Fin d) =>
      ((Real.exp (-β * ‖p.2‖ ^ 2) : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_const.mul ((measurable_norm.comp measurable_snd).pow_const 2))))
  have h2 : Measurable (fun p : Ξ × EuclideanSpace ℝ (Fin d) =>
      Complex.exp (((⟪p.2, B.path (n : ℝ) p.1⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
    Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp
        (continuous_inner.measurable.comp (measurable_snd.prodMk ((B.measurablePath (n : ℝ)).comp measurable_fst)))).mul_const _)
  have h3 : Measurable (fun p : Ξ × EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-((⟪p.2, w⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
    Complex.measurable_exp.comp
      (((Complex.measurable_ofReal.comp
        (continuous_inner.measurable.comp (measurable_snd.prodMk measurable_const))).neg).mul_const _)
  exact (h1.mul h2).mul h3

/-- `E exp(i⟪z, B_n⟫) = exp(−n·rate(z)/2)`. -/
theorem integral_exp_inner (B : OccupationBrownian d Ξ) (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    ∫ b, Complex.exp (((⟪z, B.path (n : ℝ) b⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂B.law =
      ((Real.exp (-((n : ℝ) * (B.rate z : ℝ)) / 2) : ℝ) : ℂ) := by
  have hmeas : Measurable (fun w => ⟪z, B.path (n : ℝ) w⟫_ℝ) := measurable_proj B n z
  have hmap := projection_law B n z
  have hc : Continuous (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have h1 : ∫ y : ℝ, Complex.exp ((y : ℂ) * Complex.I) ∂(B.law.map (fun w => ⟪z, B.path (n : ℝ) w⟫_ℝ)) =
      ∫ b, Complex.exp (((⟪z, B.path (n : ℝ) b⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂B.law :=
    integral_map hmeas.aemeasurable hc.aestronglyMeasurable
  rw [← h1, hmap]
  have h2 := ORRW.BrownianPathLaw.charFun_gaussian_one ((n : ℝ≥0) * B.rate z)
  rw [charFun_apply_real] at h2
  simp only [Complex.ofReal_one, one_mul] at h2
  rw [h2]
  have hx : (((n : ℝ≥0) * B.rate z : ℝ≥0) : ℝ) = (n : ℝ) * (B.rate z : ℝ) := by simp
  rw [hx]

/-- The two sides of the Fubini swap. -/
theorem ball_fubini (B : OccupationBrownian d Ξ) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ b, ∫ z : EuclideanSpace ℝ (Fin d), ballPhi B n β w z b ∂volume ∂B.law =
      ∫ z : EuclideanSpace ℝ (Fin d), ∫ b, ballPhi B n β w z b ∂B.law ∂volume := by
  haveI := B.probability
  apply integral_integral_swap
  have hg : Integrable (fun p : Ξ × EuclideanSpace ℝ (Fin d) => (1 : ℝ) * Real.exp (-β * ‖p.2‖ ^ 2))
      (B.law.prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod (integrable_gauss_weight d hβ)
  refine hg.mono' ?_ (Filter.Eventually.of_forall (fun p => ?_))
  · exact (measurable_ballPhi B n β w).aestronglyMeasurable
  · show ‖ballPhi B n β w p.2 p.1‖ ≤ _
    rw [norm_ballPhi, one_mul]

/-- **Small-ball bound at an integer time.** -/
theorem smallBall (B : OccupationBrownian d Ξ) (n : ℕ) (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    (w : EuclideanSpace ℝ (Fin d)) :
    B.law.real {b | ‖B.path (n : ℝ) b - w‖ ≤ ρ} ≤
      Real.exp (1 / 2) * (ρ ^ 2 / (0.9 * (n : ℝ))) ^ ((d : ℝ) / 2) := by
  haveI := B.probability
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set β : ℝ := ρ ^ 2 / 2 with hβdef
  have hβ : 0 < β := by positivity
  have hKpos := gK_pos d hβ
  -- the Gaussian profile
  let g : Ξ → ℝ := fun b => Real.exp (-‖B.path (n : ℝ) b - w‖ ^ 2 / (4 * β))
  have hgmeas : Measurable g := by
    refine Real.measurable_exp.comp ?_
    exact ((measurable_norm.comp ((B.measurablePath (n : ℝ)).sub measurable_const)).pow_const 2).neg.div_const _
  have hgint : Integrable g B.law := by
    refine (integrable_const (μ := B.law) (1 : ℝ)).mono' hgmeas.aestronglyMeasurable (Filter.Eventually.of_forall (fun b => ?_))
    change ‖Real.exp _‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_one_iff.2
    have : 0 ≤ ‖B.path (n : ℝ) b - w‖ ^ 2 / (4 * β) := by positivity
    have e : -‖B.path (n : ℝ) b - w‖ ^ 2 / (4 * β) = -(‖B.path (n : ℝ) b - w‖ ^ 2 / (4 * β)) := by ring
    rw [e]
    linarith
  -- step 1: indicator ≤ e^{1/2} g
  have hS : MeasurableSet {b | ‖B.path (n : ℝ) b - w‖ ≤ ρ} :=
    measurableSet_le (measurable_norm.comp ((B.measurablePath (n : ℝ)).sub measurable_const))
      measurable_const
  have step1 : B.law.real {b | ‖B.path (n : ℝ) b - w‖ ≤ ρ} ≤ Real.exp (1 / 2) * ∫ b, g b ∂B.law := by
    rw [← integral_indicator_one hS, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun b => ?_))
      (hgint.const_mul _) (Filter.Eventually.of_forall (fun b => ?_))
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) b
    · by_cases hb : b ∈ {b | ‖B.path (n : ℝ) b - w‖ ≤ ρ}
      · rw [Set.indicator_of_mem hb]
        have hb' : ‖B.path (n : ℝ) b - w‖ ≤ ρ := hb
        have hsq : ‖B.path (n : ℝ) b - w‖ ^ 2 ≤ ρ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb' 2
        have hexp : Real.exp (-(1 / 2)) ≤ g b := by
          show Real.exp (-(1 / 2)) ≤ Real.exp (-‖B.path (n : ℝ) b - w‖ ^ 2 / (4 * β))
          apply Real.exp_le_exp.2
          have h4 : 4 * β = 2 * ρ ^ 2 := by rw [hβdef]; ring
          rw [h4, le_div_iff₀ (by positivity)]
          nlinarith [hsq]
        have : (1 : ℝ) ≤ Real.exp (1 / 2) * g b := by
          calc (1 : ℝ) = Real.exp (1 / 2) * Real.exp (-(1 / 2)) := by
                rw [← Real.exp_add]; norm_num
            _ ≤ Real.exp (1 / 2) * g b := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
        simpa using this
      · rw [Set.indicator_of_not_mem hb]
        exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  -- step 2: K(β) ∫ g ≤ K(β + 0.45 n)
  have hβ' : 0 < β + 0.45 * n := by positivity
  have step2 : gK d β * ∫ b, g b ∂B.law ≤ gK d (β + 0.45 * n) := by
    have hcomplex : ((gK d β * ∫ b, g b ∂B.law : ℝ) : ℂ) =
        ∫ z : EuclideanSpace ℝ (Fin d), ∫ b, ballPhi B n β w z b ∂B.law ∂volume := by
      rw [← ball_fubini B n hβ w]
      have : ∀ b, ∫ z : EuclideanSpace ℝ (Fin d), ballPhi B n β w z b ∂volume =
          ((gK d β * g b : ℝ) : ℂ) := by
        intro b
        have := gauss_fourier d hβ (B.path (n : ℝ) b - w)
        simp only [ballPhi_eq] at this
        exact this
      simp_rw [this]
      rw [integral_complex_ofReal, integral_const_mul]
    have hnorm : ‖((gK d β * ∫ b, g b ∂B.law : ℝ) : ℂ)‖ ≤ gK d (β + 0.45 * n) := by
      rw [hcomplex]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hbound : ∀ z : EuclideanSpace ℝ (Fin d),
          ‖∫ b, ballPhi B n β w z b ∂B.law‖ ≤ Real.exp (-(β + 0.45 * n) * ‖z‖ ^ 2) := by
        intro z
        have hfac : ∫ b, ballPhi B n β w z b ∂B.law =
            ((Real.exp (-β * ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.exp (-((⟪z, w⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              ∫ b, Complex.exp (((⟪z, B.path (n : ℝ) b⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂B.law := by
          unfold ballPhi
          have : ∀ b, ((Real.exp (-β * ‖z‖ ^ 2) : ℝ) : ℂ) *
              Complex.exp (((⟪z, B.path (n : ℝ) b⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((⟪z, w⟫_ℝ : ℝ) : ℂ) * Complex.I) =
              (((Real.exp (-β * ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.exp (-((⟪z, w⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((⟪z, B.path (n : ℝ) b⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
            intro b; ring
          simp_rw [this]
          rw [integral_const_mul]
        have h2 : ‖Complex.exp (-((⟪z, w⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ = 1 := by
          have h := Complex.norm_exp_ofReal_mul_I (-(⟪z, w⟫_ℝ))
          simpa using h
        rw [hfac, integral_exp_inner, norm_mul, norm_mul, h2]
        simp only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_one]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have hz : 0.9 * ‖z‖ ^ 2 ≤ (B.rate z : ℝ) := (B.spectrum z).1
        have hmul := mul_le_mul_of_nonneg_left hz hnpos.le
        nlinarith [hmul]
      have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
          Real.exp (-(β + 0.45 * n) * ‖z‖ ^ 2)) := integrable_gauss_weight d hβ'
      calc ∫ z : EuclideanSpace ℝ (Fin d), ‖∫ b, ballPhi B n β w z b ∂B.law‖
          ≤ ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(β + 0.45 * n) * ‖z‖ ^ 2) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall (fun z => norm_nonneg _)) hint2
              (Filter.Eventually.of_forall hbound)
        _ = gK d (β + 0.45 * n) := rfl
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hKpos.le (integral_nonneg (fun b => (Real.exp_pos _).le)))] at hnorm
    exact hnorm
  -- step 3: ratio of Gaussian integrals
  have step3 : ∫ b, g b ∂B.law ≤ (β / (β + 0.45 * n)) ^ ((d : ℝ) / 2) := by
    have h := step2
    rw [gK_eq d hβ, gK_eq d hβ'] at h
    have hpos : 0 < (π / β) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (div_pos Real.pi_pos hβ) _
    rw [← le_div_iff₀' hpos, ← Real.div_rpow (div_pos Real.pi_pos hβ').le (div_pos Real.pi_pos hβ).le] at h
    have e : π / (β + 0.45 * n) / (π / β) = β / (β + 0.45 * n) := by
      rw [div_div_div_eq, mul_comm (β + 0.45 * n) π, mul_div_mul_left _ _ Real.pi_pos.ne']
    rw [e] at h
    exact h
  -- step 4: monotonicity in the base
  have step4 : (β / (β + 0.45 * n)) ^ ((d : ℝ) / 2) ≤ (ρ ^ 2 / (0.9 * (n : ℝ))) ^ ((d : ℝ) / 2) := by
    refine Real.rpow_le_rpow (div_pos hβ hβ').le ?_ (by positivity)
    rw [div_le_div_iff₀ hβ' (mul_pos (by norm_num) hnpos)]
    rw [hβdef]
    nlinarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg ρ), hnpos]
  calc B.law.real {b | ‖B.path (n : ℝ) b - w‖ ≤ ρ} ≤ Real.exp (1 / 2) * ∫ b, g b ∂B.law := step1
    _ ≤ Real.exp (1 / 2) * (ρ ^ 2 / (0.9 * (n : ℝ))) ^ ((d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (step3.trans step4) (Real.exp_pos _).le

end SmallBall

end ORRW.Theorem11.Coupling

#print axioms ORRW.Theorem11.Coupling.smallBall
