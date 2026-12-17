import LogRadiusBlockDrift
import GaussianComparison

/-!
# Gaussian block moments for the occupation Brownian motion (Task 50)

From `OccupationBrownian.gaussian` at times `0` and `m` (with `zero`, `spectrum`) this file builds
`BlockMoments B m` and the two moment bounds consumed by `log_block_proxy`.

* `projection_law`: every projection `⟪u, B_m⟫` is `N(0, m · rate u)` (also for `m = 0` and zero
  variance, where `gaussianReal 0 0` is a Dirac mass).
* `blockMoments`: `BlockMoments B m`.
* `integral_norm_sq_le`, `fourth_moment`: `E‖B_m‖² ≤ 1.1 d m`, `E‖B_m‖⁴ ≤ K₄(d) · 1.21 m²`, where
  `K₄(d) = vectorNormalMoment d 4` (existing, `GaussianComparison`); coordinates may be correlated,
  only the one-dimensional marginals (variance `m · rate (e_i) ≤ 1.1 m`) are used.
* `cubic_moment`: `E‖B_m‖³ ≤ m^{3/2} (1.1 d + 1.21 K₄)/2`, via the pointwise AM-GM
  `x³ ≤ (s x² + x⁴/s)/2` (`s = √m`), i.e. Cauchy–Schwarz without square roots of constants.
* `cubic_scaled`: for `ρ > 0`, `m ≤ a₀ ρ²`: `E (‖B_m‖/ρ)³ ≤ C₃(d) a₀ √a₀`, `C₃ = (1.1 d + 1.21 K₄)/2`.
* `pq_abs_le`, `pq_sq_moment`: `|pq| ≤ t + 3t²/2`, `t = ‖h‖/ρ`; for `a₀ ≤ 1`: `E pq² ≤ C_P(d) a₀`,
  `C_P = 2.2 d + 5.445 K₄`, with integrability.
* `log_block_proxy_gaussian` (export): `log_block_proxy` with `hM`, `hcubic`, `hP2`, `P2int`,
  `cubint` discharged (the constants are `blockC3 d`, `blockCP d`; new hypothesis `a₀ ≤ 1`).

All constants depend on `d` only, uniformly over covariance spectra in `[0.9, 1.1]`.

Still assumed (hypotheses of `log_block_proxy`): the hole-hit probability `hzeta`, the Brownian
maximal tail `hε`, the coupling/tracking facts, and the order of the parameter choices
(`hC3`, `hlin`, `hζ`, `hζ'`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Classical

namespace ORRW.Theorem11.Occupation

open ORRW.Theorem11.Coupling

section Moments

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

theorem measurable_proj (B : OccupationBrownian d Ξ) (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun w => ⟪u, B.path m w⟫_ℝ) :=
  (continuous_const.inner continuous_id).measurable.comp (B.measurablePath m)

/-- Every one-dimensional projection of `B_m` is centred Gaussian with variance `m · rate u`. -/
theorem projection_law (B : OccupationBrownian d Ξ) (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    B.law.map (fun w => ⟪u, B.path m w⟫_ℝ) = gaussianReal 0 ((m : ℝ≥0) * B.rate u) := by
  have h := B.gaussian u 0 (m : ℝ) le_rfl (Nat.cast_nonneg m)
  have f : (fun b => ⟪u, B.path (m : ℝ) b - B.path 0 b⟫_ℝ) =
      fun w => ⟪u, B.path (m : ℝ) w⟫_ℝ := by
    funext b
    rw [B.zero, sub_zero]
  have e : (⟨|(m : ℝ) - 0|, abs_nonneg _⟩ : ℝ≥0) = (m : ℝ≥0) := by
    apply NNReal.eq
    change |(m : ℝ) - 0| = ((m : ℝ≥0) : ℝ)
    rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg m), NNReal.coe_natCast]
  rw [f, e] at h
  exact h

/-- **`BlockMoments B m`**: mean `0`, variance `m · rate u`, integrability of each projected
endpoint.  Holds for every `m`, in particular `m = 0` and zero variance. -/
theorem blockMoments (B : OccupationBrownian d Ξ) (m : ℕ) : BlockMoments B m := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · have h := (gaussianAbsMoment B.law (fun w => ⟪u, B.path m w⟫_ℝ) (projection_law B m u) 1).1
    refine (integrable_norm_iff (measurable_proj B m u).aestronglyMeasurable).1 ?_
    simpa only [Real.norm_eq_abs, pow_one] using h
  · simpa only [sq_abs] using
      (gaussianAbsMoment B.law (fun w => ⟪u, B.path m w⟫_ℝ) (projection_law B m u) 2).1
  · exact (gaussianMoments B.law (fun w => ⟪u, B.path m w⟫_ℝ) (projection_law B m u)).1
  · exact (gaussianMoments B.law (fun w => ⟪u, B.path m w⟫_ℝ) (projection_law B m u)).2.trans
      (by rw [NNReal.coe_mul, NNReal.coe_natCast])

/-- `E ‖B_m‖² ≤ 1.1 d m`. -/
theorem integral_norm_sq_le (B : OccupationBrownian d Ξ) (m : ℕ) :
    ∫ w, ‖B.path m w‖ ^ 2 ∂B.law ≤ 1.1 * d * m := by
  have hM := blockMoments B m
  have e1 : ∫ w, ‖B.path m w‖ ^ 2 ∂B.law =
      ∑ i, m * (B.rate (EuclideanSpace.single i (1 : ℝ)) : ℝ) := by
    simp_rw [norm_sq_eq_sum_inner]
    rw [integral_finset_sum _ (fun i _ => hM.int2 _)]
    exact Finset.sum_congr rfl (fun i _ => hM.mean2 _)
  rw [e1]
  have hi : ∀ i : Fin d, (m : ℝ) * (B.rate (EuclideanSpace.single i (1 : ℝ)) : ℝ) ≤ m * 1.1 := by
    intro i
    have h := (B.spectrum (EuclideanSpace.single i (1 : ℝ))).2
    have h' : (B.rate (EuclideanSpace.single i (1 : ℝ)) : ℝ) ≤ 1.1 := by
      simpa [EuclideanSpace.norm_single] using h
    exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg m)
  calc ∑ i, (m : ℝ) * (B.rate (EuclideanSpace.single i (1 : ℝ)) : ℝ)
      ≤ ∑ _i : Fin d, (m : ℝ) * 1.1 := Finset.sum_le_sum (fun i _ => hi i)
    _ = 1.1 * d * m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem vectorNormalMoment_nonneg (d p : ℕ) : 0 ≤ vectorNormalMoment d p := by
  unfold vectorNormalMoment
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
    (integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _))

/-- `E ‖B_m‖⁴ ≤ K₄(d) · 1.21 m²`, with integrability.  Correlated coordinates are allowed: only the
one-dimensional marginals `N(0, m · rate (e_i))`, `rate (e_i) ≤ 1.1`, enter. -/
theorem fourth_moment (B : OccupationBrownian d Ξ) (m : ℕ) :
    Integrable (fun w => ‖B.path m w‖ ^ 4) B.law ∧
      ∫ w, ‖B.path m w‖ ^ 4 ∂B.law ≤ vectorNormalMoment d 4 * (1.21 * (m : ℝ) ^ 2) := by
  letI := B.probability
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have cap : ∀ i, (((m : ℝ≥0) * B.rate (e i) : ℝ≥0) : ℝ) ≤ 1.1 * m := by
    intro i
    have h := (B.spectrum (e i)).2
    have h' : (B.rate (e i) : ℝ) ≤ 1.1 := by
      simpa only [e.norm_eq_one, one_pow, mul_one] using h
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h := gaussianVectorMoment B.law (fun w => B.path m w) (B.measurablePath m) e 4
    (by norm_num) (fun i => (m : ℝ≥0) * B.rate (e i)) (1.1 * m)
    (fun i => projection_law B m (e i)) cap
  simp only [Fintype.card_fin] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  have hs : Real.sqrt (1.1 * (m : ℝ)) ^ 4 = (1.1 * (m : ℝ)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  rw [hs]
  ring

theorem cube_le (x s : ℝ) (hs : 0 < s) : x ^ 3 ≤ (s * x ^ 2 + x ^ 4 / s) / 2 := by
  have hy : x ^ 4 / s * s = x ^ 4 := div_mul_cancel₀ _ hs.ne'
  by_contra hcon
  push_neg at hcon
  nlinarith [mul_pos (sub_pos.2 hcon) hs, sq_nonneg (x * (x - s)), hy]

/-- The cubic moment constant. -/
noncomputable def blockC3 (d : ℕ) : ℝ := (1.1 * d + 1.21 * vectorNormalMoment d 4) / 2

theorem blockC3_nonneg (d : ℕ) : 0 ≤ blockC3 d := by
  unfold blockC3
  have := vectorNormalMoment_nonneg d 4
  positivity

/-- `E ‖B_m‖³ ≤ (√m)³ C₃(d)`, with integrability. -/
theorem cubic_moment (B : OccupationBrownian d Ξ) (m : ℕ) :
    Integrable (fun w => ‖B.path m w‖ ^ 3) B.law ∧
      ∫ w, ‖B.path m w‖ ^ 3 ∂B.law ≤ Real.sqrt m ^ 3 * blockC3 d := by
  letI := B.probability
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨?_, ?_⟩ <;> simp [B.zero, blockC3]
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  set s := Real.sqrt (m : ℝ)
  have hm2 : (m : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg m)).symm
  have h2 := integrable_norm_sq B m (blockMoments B m)
  have h4 := fourth_moment B m
  let g : Ξ → ℝ := fun w => (s * ‖B.path m w‖ ^ 2 + ‖B.path m w‖ ^ 4 / s) / 2
  have ig : Integrable g B.law := ((h2.const_mul s).add (h4.1.div_const s)).div_const 2
  have mc : Measurable (fun w => ‖B.path m w‖ ^ 3) := (B.measurablePath m).norm.pow_const 3
  have ic : Integrable (fun w => ‖B.path m w‖ ^ 3) B.law :=
    ig.mono' mc.aestronglyMeasurable (ae_of_all _ (fun w => by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
      exact cube_le _ s hs))
  refine ⟨ic, ?_⟩
  have hI : ∫ w, g w ∂B.law =
      (s * ∫ w, ‖B.path m w‖ ^ 2 ∂B.law + (∫ w, ‖B.path m w‖ ^ 4 ∂B.law) / s) / 2 := by
    simp only [g]
    rw [integral_div, integral_add (h2.const_mul s) (h4.1.div_const s), integral_const_mul,
      integral_div]
  have hA := integral_norm_sq_le B m
  have hB := h4.2
  have hAm : 1.1 * (d : ℝ) * (m : ℝ) = 1.1 * d * s ^ 2 := by rw [← hm2]
  have hBm : vectorNormalMoment d 4 * (1.21 * (m : ℝ) ^ 2) =
      vectorNormalMoment d 4 * (1.21 * s ^ 4) := by
    rw [hm2]
    ring
  have h1 : s * ∫ w, ‖B.path m w‖ ^ 2 ∂B.law ≤ s * (1.1 * d * s ^ 2) :=
    mul_le_mul_of_nonneg_left (hA.trans_eq hAm) hs.le
  have h2' : (∫ w, ‖B.path m w‖ ^ 4 ∂B.law) / s ≤
      vectorNormalMoment d 4 * (1.21 * s ^ 4) * s⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hB.trans_eq hBm) (inv_nonneg.2 hs.le)
  have hss : s ^ 4 * s⁻¹ = s ^ 3 := by
    rw [show s ^ 4 = s ^ 3 * s by ring, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
  calc ∫ w, ‖B.path m w‖ ^ 3 ∂B.law ≤ ∫ w, g w ∂B.law :=
        integral_mono ic ig (fun w => cube_le _ s hs)
    _ = (s * ∫ w, ‖B.path m w‖ ^ 2 ∂B.law + (∫ w, ‖B.path m w‖ ^ 4 ∂B.law) / s) / 2 := hI
    _ ≤ (s * (1.1 * d * s ^ 2) + vectorNormalMoment d 4 * (1.21 * s ^ 4) * s⁻¹) / 2 := by
        linarith
    _ = s ^ 3 * blockC3 d := by
        unfold blockC3
        have : vectorNormalMoment d 4 * (1.21 * s ^ 4) * s⁻¹ =
            1.21 * vectorNormalMoment d 4 * s ^ 3 := by
          rw [← hss]; ring
        rw [this]
        ring

/-- **The cubic bound of `log_block_proxy`.**  For `ρ > 0`, `m ≤ a₀ ρ²`:
`E (‖B_m‖/ρ)³ ≤ C₃(d) · a₀ √a₀`, with integrability. -/
theorem cubic_scaled (B : OccupationBrownian d Ξ) (m : ℕ) {ρ a₀ : ℝ} (hρ : 0 < ρ) (ha₀ : 0 ≤ a₀)
    (hm : (m : ℝ) ≤ a₀ * ρ ^ 2) :
    Integrable (fun w => (‖B.path m w‖ / ρ) ^ 3) B.law ∧
      ∫ w, (‖B.path m w‖ / ρ) ^ 3 ∂B.law ≤ blockC3 d * (a₀ * Real.sqrt a₀) := by
  obtain ⟨hint, hbd⟩ := cubic_moment B m
  simp_rw [div_pow]
  refine ⟨hint.div_const _, ?_⟩
  rw [integral_div, div_le_iff₀ (pow_pos hρ 3)]
  have hsq : Real.sqrt (m : ℝ) ≤ Real.sqrt a₀ * ρ := by
    calc Real.sqrt (m : ℝ) ≤ Real.sqrt (a₀ * ρ ^ 2) := Real.sqrt_le_sqrt hm
      _ = Real.sqrt a₀ * ρ := by rw [Real.sqrt_mul ha₀, Real.sqrt_sq hρ.le]
  have hc3 := blockC3_nonneg d
  have hcube : Real.sqrt (m : ℝ) ^ 3 ≤ (Real.sqrt a₀ * ρ) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 3
  have hsa : Real.sqrt a₀ ^ 3 = a₀ * Real.sqrt a₀ := by
    rw [show Real.sqrt a₀ ^ 3 = Real.sqrt a₀ ^ 2 * Real.sqrt a₀ by ring, Real.sq_sqrt ha₀]
  calc ∫ w, ‖B.path m w‖ ^ 3 ∂B.law ≤ Real.sqrt m ^ 3 * blockC3 d := hbd
    _ ≤ (Real.sqrt a₀ * ρ) ^ 3 * blockC3 d := mul_le_mul_of_nonneg_right hcube hc3
    _ = blockC3 d * (a₀ * Real.sqrt a₀) * ρ ^ 3 := by rw [mul_pow, hsa]; ring

end Moments

/-! ### The quadratic Taylor term -/

section Pq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pq_real (ρ nh c : ℝ) (hρ : 0 < ρ) (hnh : 0 ≤ nh) (hc : |c| ≤ ρ * nh) :
    |c / ρ ^ 2 + nh ^ 2 / (2 * ρ ^ 2) - c ^ 2 / (ρ ^ 2) ^ 2| ≤ nh / ρ + 3 / 2 * (nh / ρ) ^ 2 := by
  have e1 : nh ^ 2 / (2 * ρ ^ 2) = (nh / ρ) ^ 2 / 2 := by ring
  have e2 : c ^ 2 / (ρ ^ 2) ^ 2 = (c / ρ ^ 2) ^ 2 := by ring
  rw [e1, e2]
  have ht0 : 0 ≤ nh / ρ := div_nonneg hnh hρ.le
  have hcc : |c / ρ ^ 2| ≤ nh / ρ := by
    rw [abs_div, abs_of_pos (pow_pos hρ 2), div_le_iff₀ (pow_pos hρ 2)]
    have : nh / ρ * ρ ^ 2 = ρ * nh := by
      rw [show ρ ^ 2 = ρ * ρ by ring, ← mul_assoc, div_mul_cancel₀ nh hρ.ne']
      ring
    linarith
  obtain ⟨hl, hu⟩ := abs_le.1 hcc
  have hsq : (c / ρ ^ 2) ^ 2 ≤ (nh / ρ) ^ 2 := by nlinarith
  have hn2 := sq_nonneg (c / ρ ^ 2)
  have ht2 := sq_nonneg (nh / ρ)
  rw [abs_le]
  constructor <;> nlinarith

theorem pq_abs_le {b : ℝ} (hb : 0 < b) (z x h : E) :
    |pq b z x h| ≤ ‖h‖ / rr b z x + 3 / 2 * (‖h‖ / rr b z x) ^ 2 := by
  have hv : vr b z x = rr b z x ^ 2 := (rr_sq hb z x).symm
  have hc : |⟪x - z, h⟫_ℝ| ≤ rr b z x * ‖h‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_le_rr (b := b) z x) (norm_nonneg h))
  unfold pq
  rw [hv]
  exact pq_real (rr b z x) ‖h‖ ⟪x - z, h⟫_ℝ (rr_pos hb z x) (norm_nonneg h) hc

theorem pq_sq_le {b : ℝ} (hb : 0 < b) (z x h : E) :
    (pq b z x h) ^ 2 ≤ 2 * (‖h‖ ^ 2 / rr b z x ^ 2) + 9 / 2 * (‖h‖ ^ 4 / rr b z x ^ 4) := by
  have h1 := pq_abs_le hb z x h
  set t := ‖h‖ / rr b z x
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) (rr_pos hb z x).le
  have e2 : ‖h‖ ^ 2 / rr b z x ^ 2 = t ^ 2 := (div_pow _ _ 2).symm
  have e4 : ‖h‖ ^ 4 / rr b z x ^ 4 = t ^ 4 := (div_pow _ _ 4).symm
  rw [e2, e4]
  calc (pq b z x h) ^ 2 = |pq b z x h| ^ 2 := (sq_abs _).symm
    _ ≤ (t + 3 / 2 * t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ 2 * t ^ 2 + 9 / 2 * t ^ 4 := by nlinarith [sq_nonneg (t - 3 / 2 * t ^ 2)]

end Pq

section PqMoment

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The `P²` constant. -/
noncomputable def blockCP (d : ℕ) : ℝ := 2.2 * d + 5.445 * vectorNormalMoment d 4

theorem blockCP_pos {d : ℕ} (hd : 4 ≤ d) : 0 < blockCP d := by
  unfold blockCP
  have h := vectorNormalMoment_nonneg d 4
  have : (4 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

theorem continuous_pq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℝ) (z x : E) :
    Continuous (fun h : E => pq b z x h) := by
  unfold pq
  fun_prop

/-- **The `P²` bound of `log_block_proxy`.**  With `ρ = rr b z x`, `m ≤ a₀ ρ²`, `a₀ ≤ 1`:
`E (pq B_m)² ≤ C_P(d) a₀`, with integrability. -/
theorem pq_sq_moment (B : OccupationBrownian d Ξ) (m : ℕ) {b : ℝ} (hb : 0 < b)
    (z x : EuclideanSpace ℝ (Fin d)) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₀ ≤ 1)
    (hm : (m : ℝ) ≤ a₀ * rr b z x ^ 2) :
    Integrable (fun w => (pq b z x (B.path m w)) ^ 2) B.law ∧
      ∫ w, (pq b z x (B.path m w)) ^ 2 ∂B.law ≤ blockCP d * a₀ := by
  letI := B.probability
  have hρ := rr_pos hb z x
  set ρ := rr b z x
  have h2 := integrable_norm_sq B m (blockMoments B m)
  have h4 := fourth_moment B m
  let G : Ξ → ℝ := fun w =>
    2 * (‖B.path m w‖ ^ 2 / ρ ^ 2) + 9 / 2 * (‖B.path m w‖ ^ 4 / ρ ^ 4)
  have iG : Integrable G B.law :=
    ((h2.div_const (ρ ^ 2)).const_mul 2).add ((h4.1.div_const (ρ ^ 4)).const_mul (9 / 2))
  have mP : Measurable (fun w => (pq b z x (B.path m w)) ^ 2) :=
    ((continuous_pq b z x).measurable.comp (B.measurablePath m)).pow_const 2
  have iP : Integrable (fun w => (pq b z x (B.path m w)) ^ 2) B.law :=
    iG.mono' mP.aestronglyMeasurable (ae_of_all _ (fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pq_sq_le hb z x _))
  refine ⟨iP, ?_⟩
  have hK := vectorNormalMoment_nonneg d 4
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have hρ4 : 0 < ρ ^ 4 := pow_pos hρ 4
  have hA : (∫ w, ‖B.path m w‖ ^ 2 ∂B.law) / ρ ^ 2 ≤ 1.1 * d * a₀ := by
    rw [div_le_iff₀ hρ2]
    calc ∫ w, ‖B.path m w‖ ^ 2 ∂B.law ≤ 1.1 * d * m := integral_norm_sq_le B m
      _ ≤ 1.1 * d * (a₀ * ρ ^ 2) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 1.1 * d * a₀ * ρ ^ 2 := by ring
  have hB : (∫ w, ‖B.path m w‖ ^ 4 ∂B.law) / ρ ^ 4 ≤ 1.21 * vectorNormalMoment d 4 * a₀ := by
    rw [div_le_iff₀ hρ4]
    have hm2 : (m : ℝ) ^ 2 ≤ (a₀ * ρ ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
    have ha2 : a₀ ^ 2 ≤ a₀ := by nlinarith
    calc ∫ w, ‖B.path m w‖ ^ 4 ∂B.law ≤ vectorNormalMoment d 4 * (1.21 * (m : ℝ) ^ 2) := h4.2
      _ ≤ vectorNormalMoment d 4 * (1.21 * (a₀ * ρ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm2 (by norm_num)) hK
      _ = vectorNormalMoment d 4 * 1.21 * a₀ ^ 2 * ρ ^ 4 := by ring
      _ ≤ vectorNormalMoment d 4 * 1.21 * a₀ * ρ ^ 4 := by
          have : 0 ≤ vectorNormalMoment d 4 * 1.21 * ρ ^ 4 := by positivity
          nlinarith
      _ = 1.21 * vectorNormalMoment d 4 * a₀ * ρ ^ 4 := by ring
  have hI : ∫ w, G w ∂B.law =
      2 * ((∫ w, ‖B.path m w‖ ^ 2 ∂B.law) / ρ ^ 2) +
        9 / 2 * ((∫ w, ‖B.path m w‖ ^ 4 ∂B.law) / ρ ^ 4) := by
    simp only [G]
    rw [integral_add ((h2.div_const (ρ ^ 2)).const_mul 2) ((h4.1.div_const (ρ ^ 4)).const_mul (9 / 2)),
      integral_const_mul, integral_const_mul, integral_div, integral_div]
  calc ∫ w, (pq b z x (B.path m w)) ^ 2 ∂B.law ≤ ∫ w, G w ∂B.law :=
        integral_mono iP iG (fun w => pq_sq_le hb z x _)
    _ = _ := hI
    _ ≤ 2 * (1.1 * d * a₀) + 9 / 2 * (1.21 * vectorNormalMoment d 4 * a₀) := by linarith
    _ = blockCP d * a₀ := by unfold blockCP; ring

end PqMoment

/-! ### Export -/

section Export

variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- **`log_block_proxy` with the Gaussian moment hypotheses discharged** (export).  The inputs
`hM`, `hcubic`, `hP2`, `P2int`, `cubint` of `log_block_proxy` are proved from the Brownian law of
`B`, with `C₃ = blockC3 d`, `C_P = blockCP d` depending on `d` only (uniform over covariance spectra
in `[0.9, 1.1]`).  New hypothesis: `a₀ ≤ 1`.  Still hypotheses: the hole-hit mass `hzeta`, the
Brownian maximal tail `hε`, the coupling facts, and the order of choices `hC3`, `hlin`, `hζ`, `hζ'`. -/
theorem log_block_proxy_gaussian [Nonempty (EuclideanSpace ℝ (Fin d))] (hd : 4 ≤ d)
    (B : OccupationBrownian d Ξ) (ν : Measure Ω) (E D : Set Ω)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (region : Set (EuclideanSpace ℝ (Fin d))) (s m : ℕ)
    (cfg : Ω → Cfg (EuclideanSpace ℝ (Fin d))) (hY : ∀ v, (cfg v).Y = Y v)
    (b a₀ : ℝ) (z x₀ : EuclideanSpace ℝ (Fin d)) (hb : 0 < b) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1)
    (hab : 1 ≤ a₀ * b ^ 2) (hpar : ∀ v ∈ E, (cfg v).b = b ∧ (cfg v).z = z ∧ (cfg v).a = a₀)
    (hstart : ∀ v ∈ E, Y v s = x₀) (hm : m = ⌊a₀ * vr b z x₀⌋₊) (h2 : 2 ≤ a₀ * vr b z x₀)
    (H : Finset (EuclideanSpace ℝ (Fin d))) (Lr J : ℝ) (hLr : 0 ≤ Lr) (hJ : 0 ≤ J)
    (hUL : ∀ v ∈ E, ∀ x ∈ (cfg v).UL, ∃ h ∈ H, dist x h ≤ Lr)
    (hjump : ∀ v ∈ E, ∀ j, j < (cfg v).e → dist (Y v j) (Y v (j + 1)) ≤ J)
    (hDb : 4 * (J + skipB Lr J H.card) ≤ b)
    (hend : ∀ v ∈ E, (cfg v).e ≤ T v)
    (hreg : ∀ v ∈ E, ∀ i, s ≤ i → i < (cfg v).e → Y v i ∈ region)
    (hhit : ∀ v ∈ E, v ∉ D → ∀ j, s ≤ j → j ≤ s + m → j < (cfg v).e → Y v j ∉ (cfg v).U5)
    (hcoup : (m : ℝ) ^ (0.492 : ℝ) ≤ rr b z x₀ / 16)
    (ζ₀ : ℝ)
    (hC3 : 15 * blockC3 d * Real.sqrt a₀ ≤ 1 / 20)
    (hlin : 3 * ((m : ℝ) ^ (0.492 : ℝ) + skipB Lr J H.card) / rr b z x₀ ≤ 4 / 100 * a₀)
    (hε : B.law.real {w | ∀ j ≤ m, ‖B.path j w‖ ≤ rr b z x₀ / 8}ᶜ ≤ ζ₀ * a₀)
    (hζ : ζ₀ ≤ 1 / (400 * blockCP d)) (hζ' : ζ₀ ≤ 1 / 100)
    (hzeta : (m : ℝ) ^ (-6 : ℝ) + ν.real D ≤ ζ₀ * a₀) :
    HasScoreProxy B ν E Y T region s m (fun v => blockScore (cfg v) s) (a₀ / 10) := by
  have hmle : (m : ℝ) ≤ a₀ * rr b z x₀ ^ 2 := by
    have h := Nat.floor_le (mul_nonneg ha₀.le (vr_pos hb z x₀).le)
    rw [← hm] at h
    rw [rr_sq hb z x₀]
    exact h
  have hcs := cubic_scaled B m (rr_pos hb z x₀) ha₀.le hmle
  have hps := pq_sq_moment B m hb z x₀ ha₀.le ha₁ hmle
  exact log_block_proxy hd B ν E D Y T region s m cfg hY b a₀ z x₀ hb ha₀ hab hpar hstart hm h2
    H Lr J hLr hJ hUL hjump hDb hend hreg hhit hcoup (blockMoments B m) (blockC3 d) (blockCP d) ζ₀
    (blockCP_pos hd) hcs.2 hC3 hlin hps.1 hcs.1 hps.2 hε hζ hζ' hzeta

end Export

#print axioms projection_law
#print axioms blockMoments
#print axioms fourth_moment
#print axioms cubic_moment
#print axioms cubic_scaled
#print axioms pq_sq_moment
#print axioms log_block_proxy_gaussian

end ORRW.Theorem11.Occupation
