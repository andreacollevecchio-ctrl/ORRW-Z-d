import OccupationBlockRecord
import StoppedOccupation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Complex.Exponential

/-!
Task 37: the local log-radius drift of Lemma "log" (`ORRW.tex`, block step of the proof).

For `ρ_x² = b² + ‖x - z‖²` (`b = D r`) and `f = log ρ`:
 * `hasFDerivAt_fl`: the gradient of `f` is `(x - z)/ρ²`.
 * The quadratic Taylor term is `P = ⟨∇f, h⟩ + ½ ⟨h, ∇²f h⟩` with
   `∇²f = I/ρ² - 2 (x-z)(x-z)ᵀ/ρ⁴` (`pq_eq`).
 * `fl_taylor`: for `‖h‖ ≤ ρ/4`, `|f(x+h) - f(x) - P(h)| ≤ 15 (‖h‖/ρ)³` (cubic remainder; the proof
   uses the logarithm series of mathlib, `Real.abs_log_sub_add_sum_range_le`, not smoothness).
 * `fl_sub_le`: relative Lipschitz bound `|f x' - f x| ≤ 2‖x'-x‖/ρ_x` for `‖x'-x‖ ≤ ρ_x/2`.

The block score `Z` (`blockScore`) is `f(x') - f(x)` at the next start `x'` of the actual block record
`OccupationBlockRecord.Cfg` (`nextT`, the resumption tick), and `Z = 2` when the excursion ends.
 * `blockScore_abs_le`: `|Z| ≤ 2`.
 * `block_taylor`: on the good coupling event the pathwise bound
   `Z ≥ P(B_m) - 15(‖B_m‖/ρ)³ - 3(m^.492 + skip)/ρ` holds through the resumption tick, including the
   final step out of a hole (`record_skip_endpoint`).
 * `log_block_proxy` (export): `HasScoreProxy B ν E Y T region s m Z (a₀/10)`, via
   `StoppedOccupation.scoreProxyOfTaylor`, `quadraticLogGain` and `exceptionalFirstMoment`
   (inside `scoreProxyOfTaylor`).
 * `lin_small`, `m6_small`: the order of choices.  `a₀` is fixed first (it enters the margin and `ζ₀`),
   then `L` (hence the cover size and `skipB`), then `D` (`hDb`, and `skipB/ρ` small), finally `R`/`r`
   (`m^{.492}/ρ ≤ a₀^{.492} ρ^{-.016}` and `m^{-6}` small).  With no holes (`ν D = 0`, `H = ∅`) only a
   large fixed `r` is needed.

Mathematical inputs that remain (explicit hypotheses): the hole-hit probability (`hzeta`), the Brownian
maximal tail (`hε`), Gaussian moments of the endpoint (`BlockMoments`: mean 0 and variance `m·rate u` of
every one-dimensional marginal), the third and fourth moment bounds (`hcubic`, `hP2`), the integrability
of `P²` and `L`, and the facts that the start and parameters are fixed on the conditioning event `E`.
`empty_hole_scales` below gives a single lower cutoff for the numerical errors when there are no holes.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Classical Topology

namespace ORRW.Theorem11.Occupation

/-! ### A real Taylor estimate for the logarithm -/

/-- `½ log (1 + 2a + s²)` is `a + s²/2 - a²` up to `15 s³` when `|a| ≤ s ≤ 1/4`. -/
theorem log_taylor_core (a s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) (ha : |a| ≤ s) :
    |(1 / 2) * Real.log (1 + 2 * a + s ^ 2) - (a + s ^ 2 / 2 - a ^ 2)| ≤ 15 * s ^ 3 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 * a + s ^ 2 := ⟨_, rfl⟩
  have hu1 : |u| ≤ 9 / 4 * s := by
    have h1 : |u| ≤ 2 * |a| + s ^ 2 := by
      calc |u| = |2 * a + s ^ 2| := by rw [hu]
        _ ≤ |2 * a| + |s ^ 2| := abs_add _ _
        _ = 2 * |a| + s ^ 2 := by rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg s)]
    nlinarith
  have hu2 : |u| ≤ 9 / 16 := by nlinarith
  have hser : |-u + u ^ 2 / 2 + Real.log (1 + u)| ≤ |u| ^ 3 / (1 - |u|) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
    have key : |-u + u ^ 2 / 2 + Real.log (1 + u)| =
        |(∑ i ∈ Finset.range 2, (-u) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -u)| := by
      congr 1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      push_cast
      ring_nf
    rw [key]
    exact h.trans_eq (by simp [abs_neg])
  have hb3 : |u| ^ 3 / (1 - |u|) ≤ 261 / 10 * s ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : |u| ^ 3 ≤ (9 / 4 * s) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu1 3
    have h2 : (7 : ℝ) / 16 ≤ 1 - |u| := by linarith
    have h3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hX := abs_le.1 (hser.trans hb3)
  have hlog : (1 / 2) * Real.log (1 + 2 * a + s ^ 2) - (a + s ^ 2 / 2 - a ^ 2) =
      (1 / 2) * (-u + u ^ 2 / 2 + Real.log (1 + u)) - (a * s ^ 2 + s ^ 4 / 4) := by
    have h1 : (1 : ℝ) + 2 * a + s ^ 2 = 1 + u := by rw [hu]; ring
    rw [h1, hu]
    ring
  rw [hlog]
  have hY1 : a * s ^ 2 ≤ s ^ 3 := by
    calc a * s ^ 2 ≤ |a| * s ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg s)
      _ ≤ s * s ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg s)
      _ = s ^ 3 := by ring
  have hY2 : -(s ^ 3) ≤ a * s ^ 2 := by
    calc -(s ^ 3) = -(s * s ^ 2) := by ring
      _ ≤ -(|a| * s ^ 2) := neg_le_neg (mul_le_mul_of_nonneg_right ha (sq_nonneg s))
      _ ≤ a * s ^ 2 := by
        have := mul_le_mul_of_nonneg_right (neg_abs_le a) (sq_nonneg s)
        linarith
  have hs4 : s ^ 4 / 4 ≤ s ^ 3 / 16 := by nlinarith [pow_nonneg hs0 3]
  have h4 : 0 ≤ s ^ 4 := pow_nonneg hs0 4
  have h3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  rw [abs_le]
  constructor <;> nlinarith [hX.1, hX.2]

/-! ### The radial function `f = log ρ` -/

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `ρ_x² = b² + ‖x - z‖²`. -/
noncomputable def vr (b : ℝ) (z x : E) : ℝ := b ^ 2 + ‖x - z‖ ^ 2

/-- `ρ_x`. -/
noncomputable def rr (b : ℝ) (z x : E) : ℝ := Real.sqrt (vr b z x)

/-- `f = log ρ`. -/
noncomputable def fl (b : ℝ) (z x : E) : ℝ := Real.log (rr b z x)

/-- The second-order Taylor polynomial `⟨∇f, h⟩ + ½ ⟨h, ∇²f h⟩`, written out. -/
noncomputable def pq (b : ℝ) (z x h : E) : ℝ :=
  ⟪x - z, h⟫_ℝ / vr b z x + ‖h‖ ^ 2 / (2 * vr b z x) - ⟪x - z, h⟫_ℝ ^ 2 / vr b z x ^ 2

omit [InnerProductSpace ℝ E] in
theorem vr_pos {b : ℝ} (hb : 0 < b) (z x : E) : 0 < vr b z x := by
  unfold vr; positivity

omit [InnerProductSpace ℝ E] in
theorem rr_pos {b : ℝ} (hb : 0 < b) (z x : E) : 0 < rr b z x :=
  Real.sqrt_pos.2 (vr_pos hb z x)

omit [InnerProductSpace ℝ E] in
theorem rr_sq {b : ℝ} (hb : 0 < b) (z x : E) : rr b z x ^ 2 = vr b z x :=
  Real.sq_sqrt (vr_pos hb z x).le

omit [InnerProductSpace ℝ E] in
theorem le_rr {b : ℝ} (hb : 0 < b) (z x : E) : b ≤ rr b z x := by
  calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
    _ ≤ rr b z x := Real.sqrt_le_sqrt (by unfold vr; nlinarith [sq_nonneg ‖x - z‖])

omit [InnerProductSpace ℝ E] in
theorem norm_le_rr {b : ℝ} (z x : E) : ‖x - z‖ ≤ rr b z x :=
  (le_abs_self _).trans (Real.abs_le_sqrt (by unfold vr; nlinarith [sq_nonneg b]))

omit [InnerProductSpace ℝ E] in
/-- `ρ` is `1`-Lipschitz. -/
theorem rr_lip {b : ℝ} (hb : 0 < b) (z x x' : E) : rr b z x' ≤ rr b z x + ‖x' - x‖ := by
  have h1 : ‖x' - z‖ ≤ ‖x - z‖ + ‖x' - x‖ := by
    calc ‖x' - z‖ = ‖(x' - x) + (x - z)‖ := by congr 1; abel
      _ ≤ ‖x' - x‖ + ‖x - z‖ := norm_add_le _ _
      _ = ‖x - z‖ + ‖x' - x‖ := add_comm _ _
  have h2 := norm_le_rr (b := b) z x
  have h3 := rr_sq hb z x
  have h4 := norm_nonneg (x' - x)
  change √(vr b z x') ≤ rr b z x + ‖x' - x‖
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith [rr_pos hb z x], ?_⟩
  unfold vr at h3 ⊢
  nlinarith [mul_le_mul_of_nonneg_right h2 h4, pow_le_pow_left₀ (norm_nonneg _) h1 2,
    rr_sq hb z x, sq_nonneg ‖x - z‖]

omit [InnerProductSpace ℝ E] in
/-- Relative Lipschitz bound for `f`. -/
theorem fl_sub_le {b : ℝ} (hb : 0 < b) (z x x' : E) (hδ : ‖x' - x‖ ≤ rr b z x / 2) :
    |fl b z x' - fl b z x| ≤ 2 * ‖x' - x‖ / rr b z x := by
  have hρ := rr_pos hb z x
  have hρ' := rr_pos hb z x'
  have hδ0 := norm_nonneg (x' - x)
  have h1 := rr_lip hb z x x'
  have h2 := rr_lip hb z x' x
  rw [norm_sub_rev] at h2
  have hlb : rr b z x / 2 ≤ rr b z x' := by linarith
  have hu := Real.log_le_sub_one_of_pos (div_pos hρ' hρ)
  have hd := Real.log_le_sub_one_of_pos (div_pos hρ hρ')
  rw [Real.log_div hρ'.ne' hρ.ne'] at hu
  rw [Real.log_div hρ.ne' hρ'.ne'] at hd
  rw [div_sub_one hρ.ne'] at hu
  rw [div_sub_one hρ'.ne'] at hd
  have e1 : (rr b z x' - rr b z x) / rr b z x ≤ 2 * ‖x' - x‖ / rr b z x :=
    div_le_div_of_nonneg_right (by linarith) hρ.le
  have e2 : (rr b z x - rr b z x') / rr b z x' ≤ 2 * ‖x' - x‖ / rr b z x := by
    calc (rr b z x - rr b z x') / rr b z x' ≤ ‖x' - x‖ / rr b z x' :=
          div_le_div_of_nonneg_right (by linarith) hρ'.le
      _ ≤ ‖x' - x‖ / (rr b z x / 2) :=
          div_le_div_of_nonneg_left hδ0 (by linarith) hlb
      _ = 2 * ‖x' - x‖ / rr b z x := by rw [div_div_eq_mul_div, mul_comm]
  unfold fl
  rw [abs_le]
  constructor <;> linarith

/-- The quadratic form of the Hessian `∇²f = I/ρ² - 2 (x-z)(x-z)ᵀ/ρ⁴`. -/
noncomputable def hessForm (b : ℝ) (z x h : E) : ℝ :=
  ‖h‖ ^ 2 / vr b z x - 2 * ⟪x - z, h⟫_ℝ ^ 2 / vr b z x ^ 2

/-- The quadratic Taylor term is `⟨∇f, h⟩ + ½ ⟨h, ∇²f h⟩`. -/
theorem pq_eq (b : ℝ) (z x h : E) :
    pq b z x h = ⟪(vr b z x)⁻¹ • (x - z), h⟫_ℝ + hessForm b z x h / 2 := by
  unfold pq hessForm
  rw [real_inner_smul_left]
  ring

/-- **Gradient.** `∇f(x) = (x - z)/ρ_x²`. -/
theorem hasFDerivAt_fl {b : ℝ} (hb : 0 < b) (z x : E) :
    HasFDerivAt (fl b z) ((vr b z x)⁻¹ • innerSL ℝ (x - z)) x := by
  have hn : HasFDerivAt (fun y : E => ‖y - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x := by
    have h1 := (hasStrictFDerivAt_norm_sq (x - z)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : E => y - z) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const z
    simpa using h1.comp x h2
  have hv : HasFDerivAt (fun y : E => vr b z y) (2 • innerSL ℝ (x - z)) x := by
    simpa [vr] using hn.const_add (b ^ 2)
  have hl := (hv.log (vr_pos hb z x).ne').const_mul (1 / 2)
  have hfl : fl b z = fun y => (1 / 2) * Real.log (vr b z y) := by
    funext y
    unfold fl rr
    rw [Real.log_sqrt (vr_pos hb z y).le]
    ring
  rw [hfl]
  convert hl using 1
  ext h
  simp
  ring

theorem abs_inner_div_le {b : ℝ} (hb : 0 < b) (z x h : E) :
    |⟪x - z, h⟫_ℝ / vr b z x| ≤ ‖h‖ / rr b z x := by
  have hρ := rr_pos hb z x
  have hV := rr_sq hb z x
  have hVp := vr_pos hb z x
  have hw : |⟪x - z, h⟫_ℝ| ≤ rr b z x * ‖h‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_le_rr z x) (norm_nonneg _))
  rw [abs_div, abs_of_pos hVp, div_le_div_iff₀ hVp hρ, ← hV]
  nlinarith [norm_nonneg h]

/-- Normal form of the quadratic Taylor term: `P = a + s²/2 - a²`, `a = ⟨x-z,h⟩/ρ²`, `s = ‖h‖/ρ`. -/
theorem pq_normal_form {b : ℝ} (hb : 0 < b) (z x h : E) :
    pq b z x h = ⟪x - z, h⟫_ℝ / vr b z x + (‖h‖ / rr b z x) ^ 2 / 2 -
      (⟪x - z, h⟫_ℝ / vr b z x) ^ 2 := by
  unfold pq
  have : (‖h‖ / rr b z x) ^ 2 = ‖h‖ ^ 2 / vr b z x := by
    rw [div_pow, rr_sq hb]
  rw [this, div_pow]
  ring

theorem pq_le {b : ℝ} (hb : 0 < b) (z x h : E) (hh : ‖h‖ ≤ rr b z x / 8) : pq b z x h ≤ 1 / 4 := by
  have hρ := rr_pos hb z x
  have hs : ‖h‖ / rr b z x ≤ 1 / 8 := by rw [div_le_iff₀ hρ]; linarith
  have hs0 : 0 ≤ ‖h‖ / rr b z x := div_nonneg (norm_nonneg _) hρ.le
  have ha := (abs_le.1 ((abs_inner_div_le hb z x h).trans hs)).2
  rw [pq_normal_form hb]
  nlinarith [sq_nonneg (⟪x - z, h⟫_ℝ / vr b z x)]

/-- **Cubic Taylor remainder** for `f = log ρ`. -/
theorem fl_taylor {b : ℝ} (hb : 0 < b) (z x h : E) (hh : ‖h‖ ≤ rr b z x / 4) :
    |fl b z (x + h) - fl b z x - pq b z x h| ≤ 15 * (‖h‖ / rr b z x) ^ 3 := by
  have hρ := rr_pos hb z x
  have hV := rr_sq hb z x
  have hVp := vr_pos hb z x
  have hn : ‖x + h - z‖ ^ 2 = ‖x - z‖ ^ 2 + 2 * ⟪x - z, h⟫_ℝ + ‖h‖ ^ 2 := by
    rw [show x + h - z = (x - z) + h by abel, norm_add_sq_real]
  have hs0 : 0 ≤ ‖h‖ / rr b z x := div_nonneg (norm_nonneg _) hρ.le
  have hs : ‖h‖ / rr b z x ≤ 1 / 4 := by
    rw [div_le_iff₀ hρ]; linarith
  have ha := abs_inner_div_le hb z x h
  have hs2 : vr b z x * (‖h‖ / rr b z x) ^ 2 = ‖h‖ ^ 2 := by
    rw [← hV]; field_simp
  have hV' : vr b z (x + h) = vr b z x * (1 + 2 * (⟪x - z, h⟫_ℝ / vr b z x) +
      (‖h‖ / rr b z x) ^ 2) := by
    have e : vr b z x * (2 * (⟪x - z, h⟫_ℝ / vr b z x)) = 2 * ⟪x - z, h⟫_ℝ := by
      field_simp
    calc vr b z (x + h) = b ^ 2 + (‖x - z‖ ^ 2 + 2 * ⟪x - z, h⟫_ℝ + ‖h‖ ^ 2) := by
          unfold vr; rw [hn]
      _ = vr b z x + vr b z x * (2 * (⟪x - z, h⟫_ℝ / vr b z x)) +
            vr b z x * (‖h‖ / rr b z x) ^ 2 := by
          rw [e, hs2]; unfold vr; ring
      _ = _ := by ring
  have e1 : fl b z (x + h) - fl b z x =
      (1 / 2) * Real.log (1 + 2 * (⟪x - z, h⟫_ℝ / vr b z x) + (‖h‖ / rr b z x) ^ 2) := by
    have hpos : 0 < 1 + 2 * (⟪x - z, h⟫_ℝ / vr b z x) + (‖h‖ / rr b z x) ^ 2 := by
      have := vr_pos hb z (x + h)
      rw [hV'] at this
      exact pos_of_mul_pos_right this hVp.le
    unfold fl rr
    rw [Real.log_sqrt (vr_pos hb z (x + h)).le, Real.log_sqrt hVp.le, hV',
      Real.log_mul hVp.ne' hpos.ne']
    unfold rr
    ring
  rw [e1, pq_normal_form hb]
  exact log_taylor_core _ _ hs0 hs ha

end Radial

/-! ### The score of one block of the record -/

section Block

variable {E : Type*} [NormedAddCommGroup E]

/-- `Z = f(x') - f(x)` at the next start `x'` (the resumption tick), and `Z = 2` when the
excursion ends. -/
noncomputable def blockScore (c : Cfg E) (s : ℕ) : ℝ :=
  if c.nextT s < c.e then fl c.b c.z (c.Y (c.nextT s)) - fl c.b c.z (c.Y s) else 2

/-- The skip allowance of `record_skip_endpoint`. -/
noncomputable def skipB (Lr J : ℝ) (k : ℕ) : ℝ := 2 * Lr + ((k : ℝ) - 1) * (2 * Lr + J) + J

theorem skipB_nonneg {Lr J : ℝ} (hLr : 0 ≤ Lr) (hJ : 0 ≤ J) (k : ℕ) : 0 ≤ skipB Lr J k := by
  unfold skipB
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

theorem rho2_eq (c : Cfg E) (x : E) : c.rho2 x = vr c.b c.z x := by
  simp [Cfg.rho2, vr, dist_eq_norm]

theorem sqrt_rho2_eq (c : Cfg E) (x : E) : Real.sqrt (c.rho2 x) = rr c.b c.z x := by
  rw [rho2_eq]; rfl

/-- Displacement from the end of the running part to the next start. -/
theorem skip_dist [Nonempty E] (c : Cfg E) (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2)
    (H : Finset E) (Lr J : ℝ) (hLr : 0 ≤ Lr) (hJ : 0 ≤ J)
    (hUL : ∀ x ∈ c.UL, ∃ h ∈ H, dist x h ≤ Lr)
    (hjump : ∀ j, j < c.e → dist (c.Y j) (c.Y (j + 1)) ≤ J) {s : ℕ} (hs : s < c.e) :
    dist (c.Y (c.stopTime s)) (c.Y (c.nextT s)) ≤ skipB Lr J H.card := by
  have hnext : c.nextT s = c.startT s 1 := by
    rw [startT_succ, startT_zero]
  rcases (ge_resumeTime c (stopTime_le c ha hab hs).2).eq_or_lt with h | h
  · have : c.nextT s = c.stopTime s := by
      unfold Cfg.nextT; rw [if_pos hs]; exact h.symm
    rw [this, dist_self]
    exact skipB_nonneg hLr hJ _
  · have hlt : c.nextT s = c.resumeTime (c.stopTime s) := by
      unfold Cfg.nextT; rw [if_pos hs]
    have hskip : c.stopTime (c.startT s 0) < c.startT s (0 + 1) := by
      rw [startT_zero, zero_add, ← hnext, hlt]; exact h
    have := record_skip_endpoint c ha hab H Lr J hLr hJ hUL hjump (s := s) (i := 0) hs hskip
    rw [startT_zero, zero_add, ← hnext] at this
    exact this

/-- Total displacement of a block from its start to its next start. -/
theorem block_displacement [Nonempty E] (c : Cfg E) (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2)
    (H : Finset E) (Lr J : ℝ) (hLr : 0 ≤ Lr) (hJ : 0 ≤ J)
    (hUL : ∀ x ∈ c.UL, ∃ h ∈ H, dist x h ≤ Lr)
    (hjump : ∀ j, j < c.e → dist (c.Y j) (c.Y (j + 1)) ≤ J) {s : ℕ} (hs : s < c.e) :
    dist (c.Y s) (c.Y (c.nextT s)) ≤ rr c.b c.z (c.Y s) / 4 + J + skipB Lr J H.card := by
  have hu := lt_stopTime c ha hab hs
  have hue := (stopTime_le c ha hab hs).2
  have hj := displacement_before_stop c (t := s) (j := c.stopTime s - 1) (by omega) (by omega)
  have hstep := hjump (c.stopTime s - 1) (by omega)
  rw [show c.stopTime s - 1 + 1 = c.stopTime s by omega] at hstep
  rw [sqrt_rho2_eq] at hj
  have h1 : dist (c.Y s) (c.Y (c.stopTime s)) ≤ rr c.b c.z (c.Y s) / 4 + J :=
    (dist_triangle _ (c.Y (c.stopTime s - 1)) _).trans (add_le_add hj hstep)
  have h2 := skip_dist c ha hab H Lr J hLr hJ hUL hjump hs
  calc dist (c.Y s) (c.Y (c.nextT s)) ≤ dist (c.Y s) (c.Y (c.stopTime s)) +
        dist (c.Y (c.stopTime s)) (c.Y (c.nextT s)) := dist_triangle _ _ _
    _ ≤ _ := by linarith

/-- **The score is bounded by 2**, with `Z = 2` on termination. -/
theorem blockScore_abs_le [Nonempty E] (c : Cfg E) (hb : 0 < c.b) (ha : 0 ≤ c.a)
    (hab : 1 ≤ c.a * c.b ^ 2) (H : Finset E) (Lr J : ℝ) (hLr : 0 ≤ Lr) (hJ : 0 ≤ J)
    (hUL : ∀ x ∈ c.UL, ∃ h ∈ H, dist x h ≤ Lr)
    (hjump : ∀ j, j < c.e → dist (c.Y j) (c.Y (j + 1)) ≤ J)
    (hD : 4 * (J + skipB Lr J H.card) ≤ c.b) (s : ℕ) : |blockScore c s| ≤ 2 := by
  unfold blockScore
  split_ifs with h
  · have hs : s < c.e := by
      by_contra hn
      have : c.nextT s = c.e := by unfold Cfg.nextT; rw [if_neg hn]
      omega
    have hd := block_displacement c ha hab H Lr J hLr hJ hUL hjump hs
    have hρ := rr_pos hb c.z (c.Y s)
    have hbρ := le_rr hb c.z (c.Y s)
    have hδ : ‖c.Y (c.nextT s) - c.Y s‖ ≤ rr c.b c.z (c.Y s) / 2 := by
      rw [← dist_eq_norm, dist_comm]; linarith
    have := fl_sub_le hb c.z (c.Y s) (c.Y (c.nextT s)) hδ
    refine this.trans ?_
    rw [div_le_iff₀ hρ]
    nlinarith [norm_nonneg (c.Y (c.nextT s) - c.Y s)]
  · simp

variable [InnerProductSpace ℝ E]

/-- **Pathwise Taylor lower bound through the resumption tick.**  On the good coupling event (the
Brownian path stays within `ρ/8`, the coupling error `cerr ≤ ρ/16`, no hole is hit while the running
part lasts) the running part lasts exactly `m` ticks and the next start is within `cerr + skip` of
`x + B_m`, including the final step out of the holes. -/
theorem block_taylor [Nonempty E] (c : Cfg E) (hb : 0 < c.b) (ha : 0 ≤ c.a)
    (hab : 1 ≤ c.a * c.b ^ 2) (H : Finset E) (Lr J : ℝ) (hLr : 0 ≤ Lr) (hJ : 0 ≤ J)
    (hUL : ∀ x ∈ c.UL, ∃ h ∈ H, dist x h ≤ Lr)
    (hjump : ∀ j, j < c.e → dist (c.Y j) (c.Y (j + 1)) ≤ J)
    (hD : 4 * (J + skipB Lr J H.card) ≤ c.b) {s m : ℕ}
    (hm : c.runLen (c.Y s) = m) (Bp : ℕ → E)
    (hBmax : ∀ j ≤ m, ‖Bp j‖ ≤ rr c.b c.z (c.Y s) / 8) (cerr : ℝ)
    (hcerr : cerr ≤ rr c.b c.z (c.Y s) / 16)
    (htrack : ∀ j ≤ m, s + j ≤ c.e → dist (c.Y (s + j)) (c.Y s + Bp j) ≤ cerr)
    (hnoU5 : ∀ j, s ≤ j → j ≤ s + m → j < c.e → c.Y j ∉ c.U5)
    (hlt : c.nextT s < c.e) :
    pq c.b c.z (c.Y s) (Bp m) - 15 * (‖Bp m‖ / rr c.b c.z (c.Y s)) ^ 3 -
        3 * (cerr + skipB Lr J H.card) / rr c.b c.z (c.Y s) ≤ blockScore c s := by
  have hs : s < c.e := by
    by_contra hn
    have : c.nextT s = c.e := by unfold Cfg.nextT; rw [if_neg hn]
    omega
  have hρ := rr_pos hb c.z (c.Y s)
  have hbρ := le_rr hb c.z (c.Y s)
  have hsk := skipB_nonneg (J := J) hLr hJ H.card
  -- the running part lasts `m` ticks
  have hnext_ge := ge_resumeTime c (stopTime_le c ha hab hs).2
  have hnext : c.nextT s = c.resumeTime (c.stopTime s) := by unfold Cfg.nextT; rw [if_pos hs]
  have hue : c.stopTime s < c.e := lt_of_le_of_lt (hnext ▸ hnext_ge) hlt
  have hum : c.stopTime s ≤ s + m := by have := (stopTime_le c ha hab hs).1; rwa [hm] at this
  have hstop : c.stopTime s = s + m := by
    by_contra hne
    have hlt' : c.stopTime s < s + m := lt_of_le_of_ne hum hne
    have hmem := stopTime_mem c ha hab hs
    obtain ⟨hs1, hcase⟩ := hmem
    rcases hcase with h | h | h | h
    · rw [hm] at h; exact hne h
    · omega
    · exact hnoU5 _ hs1.le hum hue h
    · rw [sqrt_rho2_eq] at h
      have hj : c.stopTime s - s ≤ m := by omega
      have htr := htrack (c.stopTime s - s) hj (by omega)
      rw [show s + (c.stopTime s - s) = c.stopTime s by omega] at htr
      have hB := hBmax (c.stopTime s - s) hj
      have : dist (c.Y s) (c.Y (c.stopTime s)) ≤ ‖Bp (c.stopTime s - s)‖ + cerr := by
        calc dist (c.Y s) (c.Y (c.stopTime s)) ≤ dist (c.Y s) (c.Y s + Bp (c.stopTime s - s)) +
              dist (c.Y s + Bp (c.stopTime s - s)) (c.Y (c.stopTime s)) := dist_triangle _ _ _
          _ ≤ ‖Bp (c.stopTime s - s)‖ + cerr := by
            rw [dist_comm (c.Y s + _) _, dist_eq_norm, dist_eq_norm]
            have : c.Y s - (c.Y s + Bp (c.stopTime s - s)) = -Bp (c.stopTime s - s) := by abel
            rw [this, norm_neg]
            exact add_le_add le_rfl (by simpa only [dist_eq_norm] using htr)
      linarith
  -- position of the next start
  have hskip := skip_dist c ha hab H Lr J hLr hJ hUL hjump hs
  have hmtrack := htrack m le_rfl (by rw [← hstop]; exact hue.le)
  rw [← hstop] at hmtrack
  set x' := c.Y (c.nextT s) with hx'
  set y := c.Y s + Bp m with hy
  have hδ : ‖x' - y‖ ≤ cerr + skipB Lr J H.card := by
    rw [← dist_eq_norm]
    calc dist x' y ≤ dist x' (c.Y (c.stopTime s)) + dist (c.Y (c.stopTime s)) y := dist_triangle _ _ _
      _ ≤ _ := by
        rw [add_comm cerr]
        exact add_le_add (le_trans (le_of_eq (dist_comm _ _)) hskip) hmtrack
  have hBm := hBmax m le_rfl
  have hry : rr c.b c.z (c.Y s) - ‖Bp m‖ ≤ rr c.b c.z y := by
    have := rr_lip hb c.z y (c.Y s)
    have e : ‖c.Y s - y‖ = ‖Bp m‖ := by
      rw [hy, show c.Y s - (c.Y s + Bp m) = -Bp m by abel, norm_neg]
    rw [e] at this; linarith
  have hδρ : ‖x' - y‖ ≤ rr c.b c.z y / 2 := by linarith
  have hfl := fl_sub_le hb c.z y x' hδρ
  have hrel : 2 * ‖x' - y‖ / rr c.b c.z y ≤ 3 * (cerr + skipB Lr J H.card) / rr c.b c.z (c.Y s) := by
    have hrypos : 0 < rr c.b c.z y := rr_pos hb c.z y
    rw [div_le_div_iff₀ hrypos hρ]
    nlinarith [norm_nonneg (x' - y), mul_le_mul_of_nonneg_left hδ (by positivity : (0:ℝ) ≤ 2 * rr c.b c.z (c.Y s))]
  have hT := fl_taylor hb c.z (c.Y s) (Bp m) (by linarith)
  have hscore : blockScore c s = fl c.b c.z x' - fl c.b c.z (c.Y s) := by
    unfold blockScore; rw [if_pos hlt]
  rw [hscore]
  have := (abs_le.1 hT).1
  have := (abs_le.1 hfl).1
  linarith

end Block

/-! ### Transfer to the Brownian comparison -/

section Transfer

variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Gaussian moments of the one-dimensional marginals of the Brownian endpoint `B_m`. -/
structure BlockMoments (B : OccupationBrownian d Ξ) (m : ℕ) : Prop where
  int1 : ∀ u : EuclideanSpace ℝ (Fin d), Integrable (fun b => ⟪u, B.path m b⟫_ℝ) B.law
  int2 : ∀ u : EuclideanSpace ℝ (Fin d), Integrable (fun b => ⟪u, B.path m b⟫_ℝ ^ 2) B.law
  mean1 : ∀ u : EuclideanSpace ℝ (Fin d), ∫ b, ⟪u, B.path m b⟫_ℝ ∂B.law = 0
  mean2 : ∀ u : EuclideanSpace ℝ (Fin d), ∫ b, ⟪u, B.path m b⟫_ℝ ^ 2 ∂B.law = m * (B.rate u : ℝ)

theorem norm_sq_eq_sum_inner (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ^ 2 = ∑ i, ⟪EuclideanSpace.single i (1 : ℝ), y⟫_ℝ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [EuclideanSpace.inner_single_left]

theorem integrable_norm_sq (B : OccupationBrownian d Ξ) (m : ℕ) (hM : BlockMoments B m) :
    Integrable (fun w => ‖B.path m w‖ ^ 2) B.law := by
  simp_rw [norm_sq_eq_sum_inner]
  exact integrable_finset_sum _ (fun i _ => hM.int2 _)

theorem integrable_pq (B : OccupationBrownian d Ξ) (m : ℕ) (hM : BlockMoments B m) (b : ℝ)
    (z x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w => pq b z x (B.path m w)) B.law := by
  unfold pq
  exact (((hM.int1 (x - z)).div_const _).add ((integrable_norm_sq B m hM).div_const _)).sub
    ((hM.int2 (x - z)).div_const _)

/-- **The mean of the quadratic Taylor term.** `E P = (m/2)(tr Q/ρ² - 2 (x-z)ᵀQ(x-z)/ρ⁴)`. -/
theorem integral_pq (B : OccupationBrownian d Ξ) (m : ℕ) (hM : BlockMoments B m) (b : ℝ)
    (hb : 0 < b) (z x : EuclideanSpace ℝ (Fin d)) :
    ∫ w, pq b z x (B.path m w) ∂B.law =
      (m / 2) * ((∑ i, (B.rate (EuclideanSpace.single i (1 : ℝ)) : ℝ)) / vr b z x -
        2 * (B.rate (x - z) : ℝ) / vr b z x ^ 2) := by
  letI := B.probability
  have hV := (vr_pos hb z x).ne'
  have hn := integrable_norm_sq B m hM
  have e1 : ∫ w, ‖B.path m w‖ ^ 2 ∂B.law = ∑ i, m * (B.rate (EuclideanSpace.single i (1 : ℝ)) : ℝ) := by
    simp_rw [norm_sq_eq_sum_inner]
    rw [integral_finset_sum _ (fun i _ => hM.int2 _)]
    exact Finset.sum_congr rfl (fun i _ => hM.mean2 _)
  unfold pq
  rw [integral_sub (f := fun w => ⟪x-z, B.path m w⟫_ℝ / vr b z x + ‖B.path m w‖ ^ 2 / (2 * vr b z x)) (g := fun w => ⟪x-z, B.path m w⟫_ℝ ^ 2 / vr b z x ^ 2) (((hM.int1 (x - z)).div_const _).add (hn.div_const _)) ((hM.int2 (x - z)).div_const _),
    integral_add ((hM.int1 (x - z)).div_const _) (hn.div_const _),
    integral_div, integral_div, integral_div, hM.mean1, hM.mean2, e1, ← Finset.mul_sum]
  field_simp
  ring

/-- The numerical core of the margin: with `k = 20 C_P`, the losses add up to at most `0.2 a₀`. -/
theorem margin_arith (a₀ CP C3 EP IL IP2 ε qD lin ζ₀ : ℝ) (ha₀ : 0 < a₀) (hCP : 0 < CP)
    (hEP : 7 / 20 * a₀ ≤ EP) (hL : IL ≤ 15 * C3 * (a₀ * Real.sqrt a₀) + lin)
    (hC3 : 15 * C3 * Real.sqrt a₀ ≤ 1 / 20) (hlin : lin ≤ 4 / 100 * a₀)
    (hP2 : IP2 ≤ CP * a₀) (hε : ε ≤ ζ₀ * a₀) (hζ : ζ₀ ≤ 1 / (400 * CP))
    (hζ' : ζ₀ ≤ 1 / 100) (hq : qD ≤ ζ₀ * a₀) :
    a₀ / 10 + 4 * qD ≤ EP - IL - (IP2 + (20 * CP) ^ 2 * ε) / (2 * (20 * CP)) - 2 * ε := by
  have hsq := Real.sqrt_nonneg a₀
  have hk : 0 < 2 * (20 * CP) := by positivity
  have h1 : (IP2 + (20 * CP) ^ 2 * ε) / (2 * (20 * CP)) ≤ a₀ / 20 := by
    rw [div_le_iff₀ hk]
    have hz : (20 * CP) ^ 2 * ε ≤ CP * a₀ := by
      have h2 : ζ₀ * (400 * CP) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hζ (by positivity : (0:ℝ) ≤ 400 * CP)
        rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
      calc (20 * CP) ^ 2 * ε ≤ (20 * CP) ^ 2 * (ζ₀ * a₀) :=
            mul_le_mul_of_nonneg_left hε (by positivity)
        _ = CP * a₀ * (ζ₀ * (400 * CP)) := by ring
        _ ≤ CP * a₀ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = CP * a₀ := by ring
    nlinarith
  have h2 : 15 * C3 * (a₀ * Real.sqrt a₀) ≤ a₀ / 20 := by
    have := mul_le_mul_of_nonneg_left hC3 ha₀.le
    nlinarith
  have hz1 : ζ₀ * a₀ ≤ a₀ / 100 := by nlinarith
  linarith

/-- **Drift of the log-radius at a block start** (export).  Let `B` be the comparison Brownian
motion; on the conditioning event `E` the start `x₀`, the parameters `b = D r`, `z`, `a₀` are fixed,
and `m = ⌊a₀ ρ²⌋`.  Hole avoidance is encoded by `D` (the exceptional set), whose mass `hzeta` and the
Brownian maximal tail `hε` are explicit inputs.  Then the block score has a bounded Brownian proxy
with mean at least `a₀/10 + 4(m^{-6} + ν(D))`. -/
theorem log_block_proxy [Nonempty (EuclideanSpace ℝ (Fin d))] (hd : 4 ≤ d)
    (B : OccupationBrownian d Ξ) (ν : Measure Ω) (E D : Set Ω)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (region : Set (EuclideanSpace ℝ (Fin d))) (s m : ℕ)
    (cfg : Ω → Cfg (EuclideanSpace ℝ (Fin d))) (hY : ∀ v, (cfg v).Y = Y v)
    (b a₀ : ℝ) (z x₀ : EuclideanSpace ℝ (Fin d)) (hb : 0 < b) (ha₀ : 0 < a₀)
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
    (hM : BlockMoments B m)
    (C3 CP ζ₀ : ℝ) (hCP : 0 < CP)
    (hcubic : ∫ w, (‖B.path m w‖ / rr b z x₀) ^ 3 ∂B.law ≤ C3 * (a₀ * Real.sqrt a₀))
    (hC3 : 15 * C3 * Real.sqrt a₀ ≤ 1 / 20)
    (hlin : 3 * ((m : ℝ) ^ (0.492 : ℝ) + skipB Lr J H.card) / rr b z x₀ ≤ 4 / 100 * a₀)
    (P2int : Integrable (fun w => (pq b z x₀ (B.path m w)) ^ 2) B.law)
    (cubint : Integrable (fun w => (‖B.path m w‖ / rr b z x₀) ^ 3) B.law)
    (hP2 : ∫ w, (pq b z x₀ (B.path m w)) ^ 2 ∂B.law ≤ CP * a₀)
    (hε : B.law.real {w | ∀ j ≤ m, ‖B.path j w‖ ≤ rr b z x₀ / 8}ᶜ ≤ ζ₀ * a₀)
    (hζ : ζ₀ ≤ 1 / (400 * CP)) (hζ' : ζ₀ ≤ 1 / 100)
    (hzeta : (m : ℝ) ^ (-6 : ℝ) + ν.real D ≤ ζ₀ * a₀) :
    HasScoreProxy B ν E Y T region s m (fun v => blockScore (cfg v) s) (a₀ / 10) := by
  letI := B.probability
  have hρ := rr_pos hb z x₀
  have hsk := skipB_nonneg (J := J) hLr hJ H.card
  have hcerr0 : (0 : ℝ) ≤ (m : ℝ) ^ (0.492 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set ρ := rr b z x₀ with hρdef
  set good : Set Ξ := {w | ∀ j ≤ m, ‖B.path j w‖ ≤ ρ / 8} with hgood
  have mg : MeasurableSet good := by
    have : good = ⋂ j ∈ Finset.range (m + 1), {w | ‖B.path j w‖ ≤ ρ / 8} := by
      ext w; simp [hgood, Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ (fun j _ =>
      measurableSet_le (B.measurablePath j).norm measurable_const)
  let P : Ξ → ℝ := fun w => pq b z x₀ (B.path m w)
  let L : Ξ → ℝ := fun w =>
    15 * (‖B.path m w‖ / ρ) ^ 3 + 3 * ((m : ℝ) ^ (0.492 : ℝ) + skipB Lr J H.card) / ρ
  have hLconst : 0 ≤ 3 * ((m : ℝ) ^ (0.492 : ℝ) + skipB Lr J H.card) / ρ :=
    div_nonneg (mul_nonneg (by norm_num) (add_nonneg hcerr0 hsk)) hρ.le
  have mp : Measurable P := by
    have : Continuous (fun h : EuclideanSpace ℝ (Fin d) => pq b z x₀ h) := by
      unfold pq; fun_prop
    exact this.measurable.comp (B.measurablePath m)
  have ml : Measurable L :=
    (measurable_const.mul (((B.measurablePath m).norm.div_const ρ).pow_const 3)).add measurable_const
  have il : Integrable L B.law := (cubint.const_mul 15).add (integrable_const _)
  have loss : ∀ w, 0 ≤ L w := fun w =>
    add_nonneg (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg (norm_nonneg _) hρ.le) 3)) hLconst
  have hupper : ∀ w ∈ good, P w - L w ≤ 2 := by
    intro w hw
    have := pq_le hb z x₀ (B.path m w) (hw m le_rfl)
    have := loss w
    show pq b z x₀ (B.path m w) - L w ≤ 2
    linarith
  -- the mean
  have hEP : 7 / 20 * a₀ ≤ ∫ w, P w ∂B.law := by
    have hV := vr_pos hb z x₀
    have htr : 0.9 * (d : ℝ) ≤ ∑ i, (B.rate (EuclideanSpace.single i (1 : ℝ)) : ℝ) := by
      have : ∀ i : Fin d, (0.9 : ℝ) ≤ (B.rate (EuclideanSpace.single i (1 : ℝ)) : ℝ) := by
        intro i
        have := (B.spectrum (EuclideanSpace.single i (1 : ℝ))).1
        simpa [EuclideanSpace.norm_single] using this
      calc 0.9 * (d : ℝ) = ∑ _i : Fin d, (0.9 : ℝ) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => this i)
    have hdir : (B.rate (x₀ - z) : ℝ) ≤ 1.1 * ‖x₀ - z‖ ^ 2 := (B.spectrum (x₀ - z)).2
    have hgain := quadraticLogGain d hd (m : ℝ) (vr b z x₀) (‖x₀ - z‖ ^ 2)
      (∑ i, (B.rate (EuclideanSpace.single i (1 : ℝ)) : ℝ)) (B.rate (x₀ - z) : ℝ)
      (Nat.cast_nonneg _) hV (by unfold vr; nlinarith [sq_nonneg b]) htr hdir
    have hmean := integral_pq B m hM b hb z x₀
    have hmlow : a₀ * vr b z x₀ / 2 ≤ (m : ℝ) := by
      have := Nat.lt_floor_add_one (a₀ * vr b z x₀)
      rw [← hm] at this
      linarith
    have : 7 / 20 * a₀ ≤ 0.7 * (m : ℝ) / vr b z x₀ := by
      rw [le_div_iff₀ hV]; nlinarith
    show 7 / 20 * a₀ ≤ ∫ w, pq b z x₀ (B.path m w) ∂B.law
    rw [hmean]
    linarith
  have hIL : ∫ w, L w ∂B.law ≤ 15 * C3 * (a₀ * Real.sqrt a₀) +
      3 * ((m : ℝ) ^ (0.492 : ℝ) + skipB Lr J H.card) / ρ := by
    show ∫ w, (15 * (‖B.path m w‖ / ρ) ^ 3 +
      3 * ((m : ℝ) ^ (0.492 : ℝ) + skipB Lr J H.card) / ρ) ∂B.law ≤ _
    rw [integral_add (cubint.const_mul 15) (integrable_const _), integral_const_mul, integral_const,
      measureReal_univ_eq_one, one_smul]
    nlinarith [hcubic]
  have margin := margin_arith a₀ CP C3 (∫ w, P w ∂B.law) (∫ w, L w ∂B.law)
    (∫ w, (P w) ^ 2 ∂B.law) (B.law.real goodᶜ) ((m : ℝ) ^ (-6 : ℝ) + ν.real D)
    (3 * ((m : ℝ) ^ (0.492 : ℝ) + skipB Lr J H.card) / ρ) ζ₀ ha₀ hCP hEP hIL hC3 hlin hP2 hε hζ
    hζ' hzeta
  refine scoreProxyOfTaylor B ν E D Y T region s m (fun v => blockScore (cfg v) s) (a₀ / 10) good mg
    P L mp ml (integrable_pq B m hM b z x₀) il P2int loss hupper (20 * CP) (by positivity)
    margin ?_ ?_
  · intro v hv
    obtain ⟨hb', hz', ha'⟩ := hpar v hv
    have := blockScore_abs_le (cfg v) (by rw [hb']; exact hb) (by rw [ha']; exact ha₀.le)
      (by rw [ha', hb']; exact hab) H Lr J hLr hJ (hUL v hv)
      (fun j hj => by rw [hY v]; exact hjump v hv j hj) (by rw [hb']; exact hDb) s
    exact (abs_le.1 this).1
  · intro v hv hvD w hw track
    obtain ⟨hb', hz', ha'⟩ := hpar v hv
    have hYs : (cfg v).Y s = x₀ := by rw [hY v]; exact hstart v hv
    by_cases hlt : (cfg v).nextT s < (cfg v).e
    · have hrun : (cfg v).runLen ((cfg v).Y s) = m := by
        unfold Cfg.runLen
        rw [rho2_eq, hYs, hb', hz', ha', hm]
      have key := block_taylor (cfg v) (by rw [hb']; exact hb) (by rw [ha']; exact ha₀.le)
        (by rw [ha', hb']; exact hab) H Lr J hLr hJ (hUL v hv)
        (fun j hj => by rw [hY v]; exact hjump v hv j hj) (by rw [hb']; exact hDb)
        hrun (fun j => B.path j w)
        (fun j hj => by rw [hb', hz', hYs]; exact hw j hj) ((m : ℝ) ^ (0.492 : ℝ))
        (by rw [hb', hz', hYs]; exact hcoup)
        (fun j hj hje => by
          have h1 := track j hj (hje.trans (hend v hv)) (fun i hi =>
            hreg v hv (s + i) (by omega) (by omega))
          rw [hY v]; exact h1)
        (fun j hj1 hj2 hj3 => by rw [hY v]; exact hhit v hv hvD j hj1 hj2 hj3) hlt
      rw [hb', hz', hYs] at key
      change pq b z x₀ (B.path m w) - L w ≤ blockScore (cfg v) s
      have : L w = 15 * (‖B.path m w‖ / rr b z x₀) ^ 3 +
          3 * ((m : ℝ) ^ (0.492 : ℝ) + skipB Lr J H.card) / rr b z x₀ := rfl
      rw [this, sub_add_eq_sub_sub]
      exact key
    · have : blockScore (cfg v) s = 2 := by unfold blockScore; rw [if_neg hlt]
      change P w - L w ≤ blockScore (cfg v) s
      rw [this]
      exact hupper w hw

/-! ### Order of choices -/

/-- The linear loss `3 (m^{.492} + K)/ρ` is eventually below any `η`, uniformly in `m ≤ a₀ ρ²`. -/
theorem lin_small (a₀ K η : ℝ) (ha₀ : 0 < a₀) (_hK : 0 ≤ K) (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ m : ℝ, 0 ≤ m → m ≤ a₀ * ρ ^ 2 →
      3 * (m ^ (0.492 : ℝ) + K) / ρ ≤ η := by
  have hlim : Tendsto (fun ρ : ℝ => 3 * (a₀ ^ (0.492 : ℝ) * ρ ^ (-(0.016 : ℝ)) + K * ρ⁻¹)) atTop
      (nhds (3 * (a₀ ^ (0.492 : ℝ) * 0 + K * 0))) :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.016)).const_mul _).add
      (tendsto_inv_atTop_zero.const_mul K)).const_mul 3
  have hev := (hlim.eventually (gt_mem_nhds (by linarith : 3 * (a₀ ^ (0.492 : ℝ) * 0 + K * 0) < η)))
  obtain ⟨ρ₁, hρ₁⟩ := eventually_atTop.1 hev
  refine ⟨max ρ₁ 1, by positivity, fun ρ hρ m hm0 hm => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans hρ
  have hρpos : 0 < ρ := by linarith
  have h1 : m ^ (0.492 : ℝ) ≤ a₀ ^ (0.492 : ℝ) * ρ ^ (0.984 : ℝ) := by
    calc m ^ (0.492 : ℝ) ≤ (a₀ * ρ ^ 2) ^ (0.492 : ℝ) :=
          Real.rpow_le_rpow hm0 hm (by norm_num)
      _ = a₀ ^ (0.492 : ℝ) * ρ ^ (0.984 : ℝ) := by
          rw [Real.mul_rpow ha₀.le (by positivity), ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρpos.le]
          norm_num
  have h2 : ρ ^ (0.984 : ℝ) / ρ = ρ ^ (-(0.016 : ℝ)) := by
    rw [show (-(0.016 : ℝ)) = 0.984 - 1 by norm_num, Real.rpow_sub hρpos, Real.rpow_one]
  have h3 := hρ₁ ρ ((le_max_left _ _).trans hρ)
  have h4 : 3 * (m ^ (0.492 : ℝ) + K) / ρ ≤
      3 * (a₀ ^ (0.492 : ℝ) * ρ ^ (-(0.016 : ℝ)) + K * ρ⁻¹) := by
    rw [← h2, div_eq_mul_inv, div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hρpos.le)
    nlinarith
  linarith

/-- `m^{-6}` is eventually below any positive number. -/
theorem m6_small (δ : ℝ) (hδ : 0 < δ) : ∃ m₀ : ℝ, ∀ m : ℝ, m₀ ≤ m → (m : ℝ) ^ (-6 : ℝ) ≤ δ := by
  have hev := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6)).eventually
    (ge_mem_nhds hδ)
  obtain ⟨m₀, h⟩ := eventually_atTop.1 hev
  exact ⟨m₀, h⟩

/-- With an empty hole list one cutoff suffices for every block at distance parameter
`ρ ≥ b`. Here `b = D r` can be fixed independently of the outer radius. -/
theorem empty_hole_scales (a₀ J η δ : ℝ) (ha : 0 < a₀) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ρ : ℝ, b₀ ≤ b → b ≤ ρ →
      4 * J ≤ b ∧ 2 ≤ a₀ * ρ^2 ∧
      3 * ((⌊a₀ * ρ^2⌋₊ : ℝ) ^ (0.492 : ℝ)) / ρ ≤ η ∧
      (⌊a₀ * ρ^2⌋₊ : ℝ) ^ (-6 : ℝ) ≤ δ := by
  obtain ⟨s, hs, hlin⟩ := lin_small a₀ 0 η ha le_rfl hη
  obtain ⟨u, hu⟩ := m6_small δ hδ
  let b₀ := max (max s (4 * J)) (max 1 (max 2 (u + 1) / a₀))
  refine ⟨b₀, hs.trans_le ((le_max_left s _).trans (le_max_left _ _)), ?_⟩
  intro b ρ hb hρ
  have hbase : b₀ ≤ ρ := hb.trans hρ
  have h1 : 1 ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hbase)
  have hcut : max 2 (u + 1) ≤ ρ * a₀ :=
    (div_le_iff₀ ha).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hbase))
  have hsq : ρ * a₀ ≤ a₀ * ρ^2 := by
    nlinarith [mul_nonneg ha.le (mul_nonneg (show 0 ≤ ρ by linarith) (sub_nonneg.mpr h1))]
  have hlarge := hcut.trans hsq
  have htwo := (le_max_left (2 : ℝ) _).trans hlarge
  have htime := Nat.lt_floor_add_one (a₀ * ρ^2)
  have hfloor := Nat.floor_le (le_trans (by norm_num : (0 : ℝ) ≤ 2) htwo)
  refine ⟨(le_max_right _ _).trans ((le_max_left _ _).trans hb), htwo, ?_, hu _ ?_⟩
  · simpa using hlin ρ ((le_max_left _ _).trans ((le_max_left _ _).trans hbase))
      _ (Nat.cast_nonneg _) hfloor
  · linarith [(le_max_right (2 : ℝ) (u + 1)).trans hlarge]

end Transfer

#print axioms log_taylor_core
#print axioms fl_taylor
#print axioms fl_sub_le
#print axioms hasFDerivAt_fl
#print axioms blockScore_abs_le
#print axioms block_taylor
#print axioms integral_pq
#print axioms margin_arith
#print axioms lin_small
#print axioms m6_small
#print axioms empty_hole_scales
#print axioms log_block_proxy

end ORRW.Theorem11.Occupation
