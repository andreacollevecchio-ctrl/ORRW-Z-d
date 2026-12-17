/-
  Task 63.  The uniform Brownian tube probability `TubeMass B t ξ R p`, proved.

  UNCHECKED: this file has not been compiled by its author (no built mathlib was available).

  Statement.  For `1 ≤ d`, `0 ≤ t`, `0 < ξ` there are explicit constants
      `tubeP d t ξ > 0`  and  `tubeR0 d t ξ : ℕ`,
  depending on `(d, t, ξ)` only, such that for EVERY `OccupationBrownian d Ξ` (every covariance with spectrum in
  `[0.9, 1.1]`, every probability space, in particular every realization `occupationBrownianOf` of any horizon)
  and every `R ≥ tubeR0 d t ξ`:
      `TubeMass B t ξ R (tubeP d t ξ)`,
  i.e. `tubeP ≤ P(∀ j ≤ 2R², ‖B_j − lineTo R x j‖ ≤ ξR/8)` for all `‖x‖ ≤ tR`.

  Route (no Brownian support theorem, no small-ball theorem, no compactness):
  * The event concerns the integer times only.  The path `B` has independent Gaussian increments with
    one-dimensional marginals `N(0, |t − s| · rate u)`, `0.9 ≤ rate u ≤ 1.1` for `‖u‖ = 1`.
  * `Blocks`: `L = ⌊κ₀R²⌋` ticks, `N = ⌈4/κ₀⌉` blocks, `N·L ≥ 2R²`.  `κ₀` depends on `(d,t,ξ)` only.
  * One block (`block_event_prob`).  If the error `e = B_a − (f_a − f_0)` at a block start has `‖e‖ ≤ δ/2`
    (`δ = ξR/8`), then with probability `≥ c₀/2` (`c₀ = e^{-20/9}/3`) the block increments `W_k` satisfy
    `⟨e, W_L⟩ ≤ −‖e‖√L` ("steer back") and `‖W_k‖ ≤ A√L` for all `k ≤ L`.  The first event is the lower
    Gaussian tail of the one-dimensional marginal `⟨u, W_L⟩`, `u = e/‖e‖` (`gaussian_left_tail`, a pdf
    lower bound on `[−2√L, −√L]`), the second has failure probability `≤ 2d·exp(−5A²/(11d)) ≤ c₀/2` by
    `good_event_compl_le` applied to the shifted motion `shiftBM B a` (this is the exponential maximal tail of
    `BrownianMaximalTail`).  `A` depends on `d` only (`tubeA`).
  * Deterministic step (`step_arith`, `within_arith`): on that event, the error stays `≤ δ` inside the block and
    is `≤ δ/2` at its end (`‖e‖ > δ/4` contracts, `‖e‖ ≤ δ/4` cannot escape), provided the target moves by
    at most `√L/2` per block (`lineTo_step`) and `(A+½)²√L ≤ δ/4` (choice of `κ₀`).
  * Chain (`good_chain`): induction over the number of blocks, independence of the past path
    `(B_j)_{j ≤ a}` and the next block `(B_{a+k} − B_a)_{k ≤ L}` (`indep_past_block`, from the independence of
    the unit increments), and the Markov step `markov_step` (Fubini over the product law).  Probability
    `≥ (c₀/2)^n` for `n` blocks; here `n = N` is a constant, so `p = (c₀/2)^N` does not depend on `R`.

  Nothing here is assumed beyond the fields of `OccupationBrownian`.
-/
import BrownianMaximalTail
import PolicyExcursionTrials

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace Real

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation

/-! ## 0. Constants -/

/-- The constant of the one-dimensional Gaussian left tail: `e^{-20/9}/3`. -/
noncomputable def tubeC0 : ℝ := Real.exp (-(20 / 9)) / 3

theorem tubeC0_pos : 0 < tubeC0 := by
  unfold tubeC0
  positivity

theorem tubeC0_le_one : tubeC0 ≤ 1 := by
  unfold tubeC0
  have h : Real.exp (-(20 / 9)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    norm_num
  linarith

/-- The maximal-tail constant `A`: `A ≥ 1` and `2d e^{-5A²/(11d)} ≤ c₀/2`. -/
noncomputable def tubeA (d : ℕ) : ℝ :=
  1 + Real.sqrt (11 * d * (4 * d / tubeC0) / 5)

theorem tubeA_ge_one (d : ℕ) : 1 ≤ tubeA d := by
  unfold tubeA
  have := Real.sqrt_nonneg (11 * (d : ℝ) * (4 * d / tubeC0) / 5)
  linarith

theorem tubeA_tail (d : ℕ) (hd : 1 ≤ d) :
    2 * d * Real.exp (-((5 / (11 * d)) * tubeA d ^ 2)) ≤ tubeC0 / 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hc := tubeC0_pos
  have hy : (0 : ℝ) < 4 * d / tubeC0 := div_pos (mul_pos (by norm_num) hd0) hc
  have hs2 : Real.sqrt (11 * d * (4 * d / tubeC0) / 5) ^ 2 = 11 * d * (4 * d / tubeC0) / 5 :=
    Real.sq_sqrt (by positivity)
  have hA2 : 11 * (d : ℝ) * (4 * d / tubeC0) / 5 ≤ tubeA d ^ 2 := by
    unfold tubeA
    nlinarith [Real.sqrt_nonneg (11 * (d : ℝ) * (4 * d / tubeC0) / 5)]
  have hexp : 4 * (d : ℝ) / tubeC0 ≤ (5 / (11 * d)) * tubeA d ^ 2 := by
    have h1 : (5 / (11 * (d : ℝ))) * (11 * d * (4 * d / tubeC0) / 5) = 4 * d / tubeC0 := by
      have : (11 * (d : ℝ)) ≠ 0 := (mul_pos (by norm_num) hd0).ne'
      calc (5 / (11 * (d : ℝ))) * (11 * d * (4 * d / tubeC0) / 5)
          = ((5 / (11 * (d : ℝ))) * (11 * d)) * (4 * d / tubeC0) / 5 := by ring
        _ = 4 * d / tubeC0 := by
          rw [div_mul_cancel₀ _ this]
          ring
    calc 4 * (d : ℝ) / tubeC0 = (5 / (11 * (d : ℝ))) * (11 * d * (4 * d / tubeC0) / 5) := h1.symm
      _ ≤ (5 / (11 * (d : ℝ))) * tubeA d ^ 2 :=
        mul_le_mul_of_nonneg_left hA2 (by positivity)
  have hexp1 : Real.exp (-((5 / (11 * (d : ℝ))) * tubeA d ^ 2)) ≤ Real.exp (-(4 * d / tubeC0)) :=
    Real.exp_le_exp.2 (by linarith)
  have hge : 4 * (d : ℝ) / tubeC0 ≤ Real.exp (4 * d / tubeC0) := by
    linarith [Real.add_one_le_exp (4 * (d : ℝ) / tubeC0)]
  have hexp2 : Real.exp (-(4 * d / tubeC0)) ≤ (4 * (d : ℝ) / tubeC0)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hy hge
  have hinv : (4 * (d : ℝ) / tubeC0)⁻¹ = tubeC0 / (4 * d) := inv_div _ _
  have h4d : (4 * (d : ℝ)) ≠ 0 := (mul_pos (by norm_num) hd0).ne'
  have h12 : (2 * (d : ℝ)) / (4 * d) = 1 / 2 := by
    rw [div_eq_iff h4d]
    ring
  calc 2 * (d : ℝ) * Real.exp (-((5 / (11 * (d : ℝ))) * tubeA d ^ 2))
      ≤ 2 * d * (tubeC0 / (4 * d)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hexp1.trans (hexp2.trans hinv.le)
    _ = (2 * (d : ℝ)) / (4 * d) * tubeC0 := by ring
    _ = tubeC0 / 2 := by
        rw [h12]
        ring

/-! ## 1. The shifted Brownian motion -/

section Shift

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- `B` restarted at the integer time `a`: same law, same covariance, again an `OccupationBrownian`. -/
noncomputable def shiftBM (B : OccupationBrownian d Ξ) (a : ℕ) : OccupationBrownian d Ξ where
  law := B.law
  probability := B.probability
  path := fun t b => B.path ((a : ℝ) + t) b - B.path (a : ℝ) b
  rate := B.rate
  spectrum := B.spectrum
  zero := by
    intro b
    simp
  continuousPath := by
    intro b
    exact ((B.continuousPath b).comp (continuous_const.add continuous_id)).sub continuous_const
  measurablePath := by
    intro t
    exact (B.measurablePath _).sub (B.measurablePath _)
  independent := by
    intro n t ht ht0
    have hmono : Monotone (fun j => (a : ℝ) + t j) := fun i j hij => by
      show (a : ℝ) + t i ≤ (a : ℝ) + t j
      linarith [ht hij]
    have h0 : 0 ≤ (a : ℝ) + t 0 := by
      have := (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
      linarith
    have h := B.independent n (fun j => (a : ℝ) + t j) hmono h0
    have e : (fun (j : Fin n) (b : Ξ) =>
        (B.path ((a : ℝ) + t (j.val + 1)) b - B.path (a : ℝ) b) -
          (B.path ((a : ℝ) + t j.val) b - B.path (a : ℝ) b)) =
        (fun (j : Fin n) (b : Ξ) =>
          B.path ((a : ℝ) + t (j.val + 1)) b - B.path ((a : ℝ) + t j.val) b) := by
      funext j b
      exact sub_sub_sub_cancel_right _ _ _
    show iIndepFun (fun (j : Fin n) (b : Ξ) =>
        (B.path ((a : ℝ) + t (j.val + 1)) b - B.path (a : ℝ) b) -
          (B.path ((a : ℝ) + t j.val) b - B.path (a : ℝ) b)) B.law
    rw [e]
    exact h
  gaussian := by
    intro u s t hs ht
    have hs' : 0 ≤ (a : ℝ) + s := add_nonneg (Nat.cast_nonneg a) hs
    have ht' : 0 ≤ (a : ℝ) + t := add_nonneg (Nat.cast_nonneg a) ht
    have h := B.gaussian u ((a : ℝ) + s) ((a : ℝ) + t) hs' ht'
    have f : (fun b => ⟪u, (B.path ((a : ℝ) + t) b - B.path (a : ℝ) b) -
        (B.path ((a : ℝ) + s) b - B.path (a : ℝ) b)⟫_ℝ) =
        fun b => ⟪u, B.path ((a : ℝ) + t) b - B.path ((a : ℝ) + s) b⟫_ℝ := by
      funext b
      rw [sub_sub_sub_cancel_right]
    have e : (⟨|t - s|, abs_nonneg _⟩ : ℝ≥0) =
        ⟨|((a : ℝ) + t) - ((a : ℝ) + s)|, abs_nonneg _⟩ := by
      apply NNReal.eq
      show |t - s| = |((a : ℝ) + t) - ((a : ℝ) + s)|
      rw [add_sub_add_left_eq_sub]
    show B.law.map (fun b => ⟪u, (B.path ((a : ℝ) + t) b - B.path (a : ℝ) b) -
        (B.path ((a : ℝ) + s) b - B.path (a : ℝ) b)⟫_ℝ) =
      gaussianReal 0 (⟨|t - s|, abs_nonneg _⟩ * B.rate u)
    rw [f, e]
    exact h

theorem shiftBM_path (B : OccupationBrownian d Ξ) (a j : ℕ) (b : Ξ) :
    (shiftBM B a).path (j : ℝ) b = B.path ((a + j : ℕ) : ℝ) b - B.path (a : ℝ) b := by
  show B.path ((a : ℝ) + (j : ℝ)) b - B.path (a : ℝ) b = _
  rw [Nat.cast_add]

/-- **Exponential maximal tail of a block**: `B_{a+k} − B_a`, `k ≤ L`. -/
theorem block_max_good (B : OccupationBrownian d Ξ) (hd : 1 ≤ d) (a L : ℕ) {s : ℝ} (hs : 0 < s) :
    B.law.real {b | ∀ k ≤ L, ‖B.path ((a + k : ℕ) : ℝ) b - B.path (a : ℝ) b‖ ≤ s}ᶜ ≤
      (2 * d) * Real.exp (-((5 / (11 * d)) * (s ^ 2 / L))) := by
  have h := good_event_compl_le (shiftBM B a) hd L s hs
  have e : {b | ∀ k ≤ L, ‖B.path ((a + k : ℕ) : ℝ) b - B.path (a : ℝ) b‖ ≤ s} =
      {w | ∀ j ≤ L, ‖(shiftBM B a).path (j : ℝ) w‖ ≤ s} := by
    ext b
    simp only [Set.mem_setOf_eq, shiftBM_path]
  rw [e]
  exact h

end Shift

/-! ## 2. The one-dimensional Gaussian left tail -/

theorem gaussian_left_tail (v : ℝ≥0) (L : ℕ) (hL : 1 ≤ L) (hv1 : 0.9 * (L : ℝ) ≤ (v : ℝ))
    (hv2 : (v : ℝ) ≤ 1.1 * (L : ℝ)) :
    tubeC0 ≤ (gaussianReal 0 v).real (Set.Iic (-Real.sqrt L)) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hvpos : (0 : ℝ) < (v : ℝ) := by linarith
  have hv0 : v ≠ 0 := by
    intro h
    rw [h] at hvpos
    simp at hvpos
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hsq2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
  have hnn : 0 ≤ ∫ x in Set.Iic (-Real.sqrt L), gaussianPDFReal 0 v x :=
    setIntegral_nonneg measurableSet_Iic (fun x _ => gaussianPDFReal_nonneg 0 v x)
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv0, ENNReal.toReal_ofReal hnn]
  have hpt : ∀ x ∈ Set.Icc (-(2 * Real.sqrt L)) (-Real.sqrt L),
      (3 * Real.sqrt L)⁻¹ * Real.exp (-(20 / 9)) ≤ gaussianPDFReal 0 v x := by
    intro x hx
    show (3 * Real.sqrt L)⁻¹ * Real.exp (-(20 / 9)) ≤
      (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * v))
    have hpi : 2 * π * (v : ℝ) ≤ 2 * 3.15 * (1.1 * (L : ℝ)) :=
      mul_le_mul (by linarith [Real.pi_lt_d2]) hv2 hvpos.le (by norm_num)
    have h9 : Real.sqrt (9 * (L : ℝ)) = 3 * Real.sqrt L := by
      have h3 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 9 by norm_num), h3]
    have hsqrt : Real.sqrt (2 * π * v) ≤ 3 * Real.sqrt L := by
      rw [← h9]
      exact Real.sqrt_le_sqrt (by linarith)
    have hpos2 : 0 < Real.sqrt (2 * π * v) :=
      Real.sqrt_pos.2 (mul_pos (mul_pos two_pos Real.pi_pos) hvpos)
    have f1 : (3 * Real.sqrt L)⁻¹ ≤ (Real.sqrt (2 * π * v))⁻¹ := inv_anti₀ hpos2 hsqrt
    have hx2 : (x - 0) ^ 2 ≤ 4 * (L : ℝ) := by
      have h1 : 0 ≤ x + 2 * Real.sqrt L := by linarith [hx.1]
      have h2 : 0 ≤ 2 * Real.sqrt L - x := by linarith [hx.2]
      nlinarith [mul_nonneg h1 h2]
    have hdiv : (x - 0) ^ 2 / (2 * (v : ℝ)) ≤ 20 / 9 := by
      rw [div_le_iff₀ (show (0 : ℝ) < 2 * (v : ℝ) by linarith)]
      nlinarith
    have f2 : Real.exp (-(20 / 9)) ≤ Real.exp (-(x - 0) ^ 2 / (2 * v)) := by
      apply Real.exp_le_exp.2
      rw [neg_div]
      linarith
    exact mul_le_mul f1 f2 (Real.exp_pos _).le (inv_nonneg.2 hpos2.le)
  have hint : IntegrableOn (gaussianPDFReal 0 v) (Set.Icc (-(2 * Real.sqrt L)) (-Real.sqrt L)) :=
    (integrable_gaussianPDFReal 0 v).integrableOn
  have h1 : ∫ x in Set.Icc (-(2 * Real.sqrt L)) (-Real.sqrt L), gaussianPDFReal 0 v x ≤
      ∫ x in Set.Iic (-Real.sqrt L), gaussianPDFReal 0 v x :=
    setIntegral_mono_set (integrable_gaussianPDFReal 0 v).integrableOn
      (Filter.Eventually.of_forall (fun x => gaussianPDFReal_nonneg 0 v x))
      (Filter.Eventually.of_forall (fun x hx => hx.2))
  have h2 := setIntegral_ge_of_const_le (μ := volume)
    (s := Set.Icc (-(2 * Real.sqrt L)) (-Real.sqrt L)) (f := gaussianPDFReal 0 v)
    (c := (3 * Real.sqrt L)⁻¹ * Real.exp (-(20 / 9))) measurableSet_Icc
    (by simp) hpt hint
  rw [Real.volume_real_Icc_of_le (show -(2 * Real.sqrt L) ≤ -Real.sqrt L by linarith)] at h2
  have e1 : (3 * Real.sqrt L)⁻¹ * Real.sqrt L = 3⁻¹ := by
    rw [mul_inv]
    exact inv_mul_cancel_right₀ hsq.ne' _
  have key : (3 * Real.sqrt L)⁻¹ * Real.exp (-(20 / 9)) * (-Real.sqrt L - -(2 * Real.sqrt L)) =
      tubeC0 := by
    unfold tubeC0
    calc (3 * Real.sqrt L)⁻¹ * Real.exp (-(20 / 9)) * (-Real.sqrt L - -(2 * Real.sqrt L))
        = ((3 * Real.sqrt L)⁻¹ * Real.sqrt L) * Real.exp (-(20 / 9)) := by ring
      _ = Real.exp (-(20 / 9)) / 3 := by
        rw [e1]
        ring
  rw [key] at h2
  exact h2.trans h1

/-! ## 3. One block -/

section Block

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

theorem steer_tail (B : OccupationBrownian d Ξ) (a L : ℕ) (hL : 1 ≤ L)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    tubeC0 ≤ B.law.real
      {b | ⟪u, B.path ((a + L : ℕ) : ℝ) b - B.path (a : ℝ) b⟫_ℝ ≤ -Real.sqrt L} := by
  haveI := B.probability
  have hlaw := B.gaussian u (a : ℝ) ((a + L : ℕ) : ℝ) (Nat.cast_nonneg a) (Nat.cast_nonneg _)
  have hrate := B.spectrum u
  simp only [hu, one_pow, mul_one] at hrate
  have hX : Measurable (fun b => ⟪u, B.path ((a + L : ℕ) : ℝ) b - B.path (a : ℝ) b⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable.comp
      ((B.measurablePath _).sub (B.measurablePath _))
  have habs : |((a + L : ℕ) : ℝ) - (a : ℝ)| = (L : ℝ) := by
    rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg L)]
  have htime : (⟨|((a + L : ℕ) : ℝ) - (a : ℝ)|, abs_nonneg _⟩ : NNReal) = (L : NNReal) :=
    NNReal.eq (habs.trans (NNReal.coe_natCast L).symm)
  rw [htime] at hlaw
  have h1 : 0.9 * (L : ℝ) ≤ (((L : NNReal) * B.rate u : NNReal) : ℝ) := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hrate.1 (Nat.cast_nonneg (α := ℝ) L)
  have h2 : (((L : NNReal) * B.rate u : NNReal) : ℝ) ≤ 1.1 * (L : ℝ) := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hrate.2 (Nat.cast_nonneg (α := ℝ) L)
  have hg := gaussian_left_tail ((L : NNReal) * B.rate u) L hL h1 h2
  rw [measureReal_def] at hg
  have e : {b | ⟪u, B.path ((a + L : ℕ) : ℝ) b - B.path (a : ℝ) b⟫_ℝ ≤ -Real.sqrt L} =
      (fun b => ⟪u, B.path ((a + L : ℕ) : ℝ) b - B.path (a : ℝ) b⟫_ℝ) ⁻¹'
        Set.Iic (-Real.sqrt L) := rfl
  rw [e, measureReal_def, ← Measure.map_apply hX measurableSet_Iic, hlaw]
  exact hg

/-- **One block succeeds with probability `≥ c₀/2`**: the projected endpoint is `≤ −√L` and the block stays
in the ball of radius `A√L`. -/
theorem block_event_prob (B : OccupationBrownian d Ξ) (hd : 1 ≤ d) (a L : ℕ) (hL : 1 ≤ L)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    tubeC0 / 2 ≤ B.law.real
      {b | ⟪u, B.path ((a + L : ℕ) : ℝ) b - B.path (a : ℝ) b⟫_ℝ ≤ -Real.sqrt L ∧
        ∀ k ≤ L, ‖B.path ((a + k : ℕ) : ℝ) b - B.path (a : ℝ) b‖ ≤ tubeA d * Real.sqrt L} := by
  haveI := B.probability
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hA1 := tubeA_ge_one d
  have hs : 0 < tubeA d * Real.sqrt L := mul_pos (by linarith) hsq
  have hM := block_max_good B hd a L hs
  have hexp : (tubeA d * Real.sqrt L) ^ 2 / L = tubeA d ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hLpos.le]
    exact mul_div_cancel_right₀ _ hLpos.ne'
  rw [hexp] at hM
  have hM' := hM.trans (tubeA_tail d hd)
  have hS := steer_tail B a L hL u hu
  have hsub : {b | ⟪u, B.path ((a + L : ℕ) : ℝ) b - B.path (a : ℝ) b⟫_ℝ ≤ -Real.sqrt L} ⊆
      {b | ⟪u, B.path ((a + L : ℕ) : ℝ) b - B.path (a : ℝ) b⟫_ℝ ≤ -Real.sqrt L ∧
        ∀ k ≤ L, ‖B.path ((a + k : ℕ) : ℝ) b - B.path (a : ℝ) b‖ ≤ tubeA d * Real.sqrt L} ∪
      {b | ∀ k ≤ L, ‖B.path ((a + k : ℕ) : ℝ) b - B.path (a : ℝ) b‖ ≤
        tubeA d * Real.sqrt L}ᶜ := by
    intro b hb
    by_cases hM2 : ∀ k ≤ L, ‖B.path ((a + k : ℕ) : ℝ) b - B.path (a : ℝ) b‖ ≤
        tubeA d * Real.sqrt L
    · exact Or.inl ⟨hb, hM2⟩
    · exact Or.inr hM2
  have h1 := measureReal_mono (μ := B.law) hsub
  have h2 := measureReal_union_le (μ := B.law)
    {b | ⟪u, B.path ((a + L : ℕ) : ℝ) b - B.path (a : ℝ) b⟫_ℝ ≤ -Real.sqrt L ∧
      ∀ k ≤ L, ‖B.path ((a + k : ℕ) : ℝ) b - B.path (a : ℝ) b‖ ≤ tubeA d * Real.sqrt L}
    {b | ∀ k ≤ L, ‖B.path ((a + k : ℕ) : ℝ) b - B.path (a : ℝ) b‖ ≤ tubeA d * Real.sqrt L}ᶜ
  linarith

end Block

/-! ## 4. The deterministic step -/

theorem within_arith {V : Type*} [NormedAddCommGroup V] (e W Δ : V) {δ σ A θ : ℝ}
    (he : ‖e‖ ≤ δ / 2) (hA : 1 ≤ A) (hσ : 0 ≤ σ) (hθ : θ ≤ σ / 2) (hΔ : ‖Δ‖ ≤ θ)
    (hδ : (A + 1 / 2) ^ 2 * σ ≤ δ / 4) (hW : ‖W‖ ≤ A * σ) : ‖e + W - Δ‖ ≤ δ := by
  have h1 := norm_add_le e W
  have h2 := norm_sub_le (e + W) Δ
  have h3 : (A + 1 / 2) ≤ (A + 1 / 2) ^ 2 := by nlinarith
  have h4 : (A + 1 / 2) * σ ≤ (A + 1 / 2) ^ 2 * σ := mul_le_mul_of_nonneg_right h3 hσ
  have hδ0 : 0 ≤ δ := by nlinarith [mul_nonneg (sq_nonneg (A + 1 / 2)) hσ]
  nlinarith

theorem step_arith {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e W Δ : V)
    {δ σ A θ : ℝ} (he : ‖e‖ ≤ δ / 2) (hA : 1 ≤ A) (hσ : 0 ≤ σ) (hθ : θ ≤ σ / 2)
    (hΔ : ‖Δ‖ ≤ θ) (hδ : (A + 1 / 2) ^ 2 * σ ≤ δ / 4) (hW : ‖W‖ ≤ A * σ)
    (hs : ⟪e, W⟫_ℝ ≤ -(‖e‖ * σ)) : ‖e + W - Δ‖ ≤ δ / 2 := by
  have h3 : (A + 1 / 2) ≤ (A + 1 / 2) ^ 2 := by nlinarith
  have h4 : (A + 1 / 2) * σ ≤ (A + 1 / 2) ^ 2 * σ := mul_le_mul_of_nonneg_right h3 hσ
  have hWΔ : ‖W - Δ‖ ≤ (A + 1 / 2) * σ := by
    have := norm_sub_le W Δ
    nlinarith
  have hy : e + W - Δ = e + (W - Δ) := add_sub_assoc e W Δ
  rw [hy]
  by_cases hcase : ‖e‖ ≤ δ / 4
  · have := norm_add_le e (W - Δ)
    linarith
  · have hcase' : δ / 4 < ‖e‖ := not_le.1 hcase
    have hexp := norm_add_sq_real e (W - Δ)
    rw [inner_sub_right] at hexp
    have hin : -(‖e‖ * ‖Δ‖) ≤ ⟪e, Δ⟫_ℝ := by
      have := abs_real_inner_le_norm e Δ
      linarith [neg_abs_le ⟪e, Δ⟫_ℝ]
    have hen : ‖e‖ * ‖Δ‖ ≤ ‖e‖ * (σ / 2) :=
      mul_le_mul_of_nonneg_left (hΔ.trans hθ) (norm_nonneg e)
    have hsq : ‖W - Δ‖ ^ 2 ≤ ((A + 1 / 2) * σ) ^ 2 := by
      have := mul_self_le_mul_self (norm_nonneg _) hWΔ
      nlinarith
    have hc1 : (A + 1 / 2) ^ 2 * σ * σ ≤ δ / 4 * σ := mul_le_mul_of_nonneg_right hδ hσ
    have hc2 : δ / 4 * σ ≤ ‖e‖ * σ := mul_le_mul_of_nonneg_right hcase'.le hσ
    have hc3 : ((A + 1 / 2) * σ) ^ 2 = (A + 1 / 2) ^ 2 * σ * σ := by ring
    have hnorm : ‖e + (W - Δ)‖ ^ 2 ≤ ‖e‖ ^ 2 := by
      nlinarith
    by_contra hcon
    have hlt : ‖e‖ < ‖e + (W - Δ)‖ := by
      have : δ / 2 < ‖e + (W - Δ)‖ := not_le.1 hcon
      linarith
    have := mul_self_lt_mul_self (norm_nonneg e) hlt
    nlinarith

/-! ## 5. The target line -/

section Line

variable {d : ℕ}

theorem lineTo_step (R : ℕ) (hR : 1 ≤ R) (x : EuclideanSpace ℝ (Fin d)) (a k : ℕ) :
    ‖lineTo R x (a + k) - lineTo R x a‖ ≤ (k : ℝ) * ‖x‖ / (R : ℝ) ^ 2 := by
  have hR' : (0 : ℝ) < (R : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    exact pow_pos (by linarith) 2
  have e : lineTo R x (a + k) - lineTo R x a =
      ((min (a : ℝ) ((R : ℝ) ^ 2) / (R : ℝ) ^ 2) -
        (min ((a + k : ℕ) : ℝ) ((R : ℝ) ^ 2) / (R : ℝ) ^ 2)) • x := by
    unfold lineTo
    rw [sub_smul]
    abel
  rw [e, norm_smul, Real.norm_eq_abs]
  have hm0 : min (a : ℝ) ((R : ℝ) ^ 2) ≤ min ((a + k : ℕ) : ℝ) ((R : ℝ) ^ 2) :=
    min_le_min_right _ (by exact_mod_cast Nat.le_add_right a k)
  have hm1 : min ((a + k : ℕ) : ℝ) ((R : ℝ) ^ 2) ≤ min (a : ℝ) ((R : ℝ) ^ 2) + k := by
    rcases le_total (a : ℝ) ((R : ℝ) ^ 2) with h | h
    · rw [min_eq_left h]
      have := min_le_left (((a + k : ℕ) : ℝ)) ((R : ℝ) ^ 2)
      simpa only [Nat.cast_add] using this
    · rw [min_eq_right h]
      have := min_le_right (((a + k : ℕ) : ℝ)) ((R : ℝ) ^ 2)
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have habs : |min (a : ℝ) ((R : ℝ) ^ 2) / (R : ℝ) ^ 2 -
      min ((a + k : ℕ) : ℝ) ((R : ℝ) ^ 2) / (R : ℝ) ^ 2| ≤ (k : ℝ) / (R : ℝ) ^ 2 := by
    rw [← sub_div, abs_div, abs_of_pos hR']
    apply div_le_div_of_nonneg_right _ hR'.le
    rw [abs_le]
    constructor <;> linarith
  calc |min (a : ℝ) ((R : ℝ) ^ 2) / (R : ℝ) ^ 2 -
        min ((a + k : ℕ) : ℝ) ((R : ℝ) ^ 2) / (R : ℝ) ^ 2| * ‖x‖
      ≤ (k : ℝ) / (R : ℝ) ^ 2 * ‖x‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg x)
    _ = (k : ℝ) * ‖x‖ / (R : ℝ) ^ 2 := by ring

theorem lineTo_zero (R : ℕ) (x : EuclideanSpace ℝ (Fin d)) : lineTo R x 0 = 0 := by
  have h : min ((0 : ℕ) : ℝ) ((R : ℝ) ^ 2) = 0 := by
    rw [Nat.cast_zero]
    exact min_eq_left (sq_nonneg _)
  unfold lineTo
  rw [h]
  simp

end Line

/-! ## 6. Independence of the past path and the next block -/

section Indep

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The unit increment. -/
noncomputable def unitInc (B : OccupationBrownian d Ξ) {N : ℕ} (i : Fin N) (b : Ξ) :
    EuclideanSpace ℝ (Fin d) :=
  B.path (((i.val + 1 : ℕ)) : ℝ) b - B.path ((i.val : ℕ) : ℝ) b

/-- Extension by zero from a finset of indices. -/
noncomputable def extZero {ι : Type*} (U : Finset ι) {V : Type*} [Zero V] (s : U → V) (i : ι) : V :=
  if h : i ∈ U then s ⟨i, h⟩ else 0

theorem measurable_extZero {ι : Type*} (U : Finset ι) {V : Type*} [Zero V] [MeasurableSpace V] :
    Measurable (fun (s : U → V) (i : ι) => extZero U s i) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases h : i ∈ U
  · have e : (fun s : U → V => extZero U s i) = fun s => s ⟨i, h⟩ := by
      funext s
      simp [extZero, h]
    rw [e]
    exact measurable_pi_apply _
  · have e : (fun s : U → V => extZero U s i) = fun _ => 0 := by
      funext s
      simp [extZero, h]
    rw [e]
    exact measurable_const

/-- Past path from the unit increments. -/
noncomputable def pastMap (a N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    Fin (a + 1) → EuclideanSpace ℝ (Fin d) :=
  fun j => ∑ i : Fin N, if i.val < j.val then u i else 0

/-- Block path from the unit increments. -/
noncomputable def blockMap (a L N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    Fin (L + 1) → EuclideanSpace ℝ (Fin d) :=
  fun k => ∑ i : Fin N, if a ≤ i.val ∧ i.val < a + k.val then u i else 0

theorem measurable_pastMap (a N : ℕ) : Measurable (pastMap (d := d) a N) := by
  refine measurable_pi_lambda _ (fun j => Finset.measurable_sum _ (fun i _ => ?_))
  by_cases h : i.val < j.val
  · simp only [if_pos h]
    exact measurable_pi_apply i
  · simp only [if_neg h]
    exact measurable_const

theorem measurable_blockMap (a L N : ℕ) : Measurable (blockMap (d := d) a L N) := by
  refine measurable_pi_lambda _ (fun k => Finset.measurable_sum _ (fun i _ => ?_))
  by_cases h : a ≤ i.val ∧ i.val < a + k.val
  · simp only [if_pos h]
    exact measurable_pi_apply i
  · simp only [if_neg h]
    exact measurable_const

theorem path_eq_sum (B : OccupationBrownian d Ξ) (N : ℕ) (b : Ξ) :
    ∀ j, j ≤ N → B.path (j : ℝ) b = ∑ i : Fin N, if i.val < j then unitInc B i b else 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [B.zero]
  | succ j ih =>
    intro hj
    have hjN : j < N := hj
    have ih' := ih (Nat.le_of_lt hjN)
    have split : ∀ i : Fin N, (if i.val < j + 1 then unitInc B i b else 0) =
        (if i.val < j then unitInc B i b else 0) + (if i.val = j then unitInc B i b else 0) := by
      intro i
      by_cases h1 : i.val < j
      · have h2 : i.val < j + 1 := by omega
        have h3 : i.val ≠ j := by omega
        simp [h1, h2, h3]
      · by_cases h2 : i.val = j
        · have h3 : i.val < j + 1 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ i.val < j + 1 := by omega
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl (fun i _ => split i), Finset.sum_add_distrib, ← ih']
    have hsingle : ∑ i : Fin N, (if i.val = j then unitInc B i b else 0) =
        unitInc B ⟨j, hjN⟩ b := by
      rw [Finset.sum_eq_single (⟨j, hjN⟩ : Fin N)]
      · simp
      · intro i _ hne
        have : i.val ≠ j := fun h => hne (Fin.ext h)
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsingle]
    show B.path ((j + 1 : ℕ) : ℝ) b = B.path (j : ℝ) b +
      (B.path ((j + 1 : ℕ) : ℝ) b - B.path (j : ℝ) b)
    abel

/-- Unit increments before time `a`. -/
noncomputable def idxS (a L : ℕ) : Finset (Fin (a + L)) := Finset.univ.filter (fun i => i.val < a)

/-- Unit increments from time `a` on. -/
noncomputable def idxT (a L : ℕ) : Finset (Fin (a + L)) := Finset.univ.filter (fun i => a ≤ i.val)

/-- **The past path and the next block are independent.** -/
theorem indep_past_block (B : OccupationBrownian d Ξ) (a L : ℕ) :
    IndepFun (fun b (j : Fin (a + 1)) => B.path ((j.val : ℕ) : ℝ) b)
      (fun b (k : Fin (L + 1)) => B.path ((a + k.val : ℕ) : ℝ) b - B.path (a : ℝ) b) B.law := by
  haveI := B.probability
  have hind : iIndepFun (fun (i : Fin (a + L)) (b : Ξ) => unitInc B i b) B.law :=
    B.independent (a + L) (fun j : ℕ => (j : ℝ)) (fun _ _ h => Nat.cast_le.mpr h) (by simp)
  have hmeas : ∀ i : Fin (a + L), Measurable (fun b : Ξ => unitInc B i b) :=
    fun i => (B.measurablePath _).sub (B.measurablePath _)
  have hSd : Disjoint (idxS a L) (idxT a L) := by
    unfold idxS idxT
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have h := hind.indepFun_finset _ _ hSd hmeas
  have hφ : Measurable (fun s : (idxS a L) → EuclideanSpace ℝ (Fin d) =>
      pastMap a (a + L) (fun i => extZero (idxS a L) s i)) :=
    (measurable_pastMap a (a + L)).comp (measurable_extZero _)
  have hψ : Measurable (fun s : (idxT a L) → EuclideanSpace ℝ (Fin d) =>
      blockMap a L (a + L) (fun i => extZero (idxT a L) s i)) :=
    (measurable_blockMap a L (a + L)).comp (measurable_extZero _)
  have h2 := h.comp hφ hψ
  refine h2.congr (Filter.Eventually.of_forall (fun b => ?_))
    (Filter.Eventually.of_forall (fun b => ?_))
  · funext j
    have hj : j.val ≤ a := Nat.lt_succ_iff.1 j.2
    show pastMap a (a + L) (fun i => extZero (idxS a L) (fun i' => unitInc B i'.1 b) i) j =
      B.path ((j.val : ℕ) : ℝ) b
    rw [path_eq_sum B (a + L) b j.val (by omega)]
    unfold pastMap
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i.val < j.val
    · have hS : i ∈ idxS a L := by
        simp only [idxS, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      simp [hi, extZero, hS]
    · simp [hi]
  · funext k
    have hk : k.val ≤ L := Nat.lt_succ_iff.1 k.2
    show blockMap a L (a + L) (fun i => extZero (idxT a L) (fun i' => unitInc B i'.1 b) i) k =
      B.path ((a + k.val : ℕ) : ℝ) b - B.path (a : ℝ) b
    rw [path_eq_sum B (a + L) b (a + k.val) (by omega), path_eq_sum B (a + L) b a (by omega),
      ← Finset.sum_sub_distrib]
    unfold blockMap
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h1 : i.val < a
    · have h2 : i.val < a + k.val := by omega
      have h3 : ¬ (a ≤ i.val ∧ i.val < a + k.val) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i.val < a + k.val
      · have h3 : a ≤ i.val ∧ i.val < a + k.val := ⟨by omega, h2⟩
        have hT : i ∈ idxT a L := by
          simp only [idxT, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        simp [h1, h2, h3, extZero, hT]
      · have h3 : ¬ (a ≤ i.val ∧ i.val < a + k.val) := by omega
        simp [h1, h2, h3]

end Indep

/-! ## 7. The Markov step -/

theorem markov_step {Ξ X Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Z : Ξ → X) (W : Ξ → Y) (hZ : Measurable Z)
    (hW : Measurable W) (hind : IndepFun Z W μ) (G : Set X) (H : Set (X × Y))
    (hG : MeasurableSet G) (hH : MeasurableSet H) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ x ∈ G, c ≤ μ.real {b | (x, W b) ∈ H}) :
    c * μ.real (Z ⁻¹' G) ≤ μ.real {b | Z b ∈ G ∧ (Z b, W b) ∈ H} := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hind
  have hZW : Measurable (fun b => (Z b, W b)) := hZ.prodMk hW
  have hHG : MeasurableSet (H ∩ G ×ˢ (Set.univ : Set Y)) := hH.inter (hG.prod MeasurableSet.univ)
  have hS : {b | Z b ∈ G ∧ (Z b, W b) ∈ H} = (fun b => (Z b, W b)) ⁻¹' (H ∩ G ×ˢ Set.univ) := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      and_true]
    exact and_comm
  have h1 : μ {b | Z b ∈ G ∧ (Z b, W b) ∈ H} =
      ∫⁻ x, (μ.map W) (Prod.mk x ⁻¹' (H ∩ G ×ˢ Set.univ)) ∂(μ.map Z) := by
    rw [hS, ← Measure.map_apply hZW hHG, hmap, Measure.prod_apply hHG]
  have h2 : ∀ x, G.indicator (fun _ => ENNReal.ofReal c) x ≤
      (μ.map W) (Prod.mk x ⁻¹' (H ∩ G ×ˢ Set.univ)) := by
    intro x
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      have hsl : Prod.mk x ⁻¹' (H ∩ G ×ˢ (Set.univ : Set Y)) = Prod.mk x ⁻¹' H := by
        ext y
        simp [hx]
      rw [hsl, Measure.map_apply hW (measurable_prodMk_left hH)]
      have hcx := hc x hx
      calc ENNReal.ofReal c ≤ ENNReal.ofReal (μ.real {b | (x, W b) ∈ H}) :=
            ENNReal.ofReal_le_ofReal hcx
        _ = μ {b | (x, W b) ∈ H} := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ = μ (W ⁻¹' (Prod.mk x ⁻¹' H)) := rfl
    · rw [Set.indicator_of_not_mem hx]
      exact zero_le _
  have h3 : ENNReal.ofReal c * μ (Z ⁻¹' G) ≤ μ {b | Z b ∈ G ∧ (Z b, W b) ∈ H} := by
    calc ENNReal.ofReal c * μ (Z ⁻¹' G)
        = ∫⁻ x, G.indicator (fun _ => ENNReal.ofReal c) x ∂(μ.map Z) := by
          rw [lintegral_indicator_const hG, Measure.map_apply hZ hG]
      _ ≤ ∫⁻ x, (μ.map W) (Prod.mk x ⁻¹' (H ∩ G ×ˢ Set.univ)) ∂(μ.map Z) := lintegral_mono h2
      _ = _ := h1.symm
  have h4 := ENNReal.toReal_mono (measure_ne_top _ _) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at h4
  simpa only [measureReal_def] using h4

/-! ## 8. The chain of blocks -/

section Chain

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The error at tick `j` against the target `f` (started at `0`). -/
noncomputable def errAt (B : OccupationBrownian d Ξ) (f : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ)
    (b : Ξ) : EuclideanSpace ℝ (Fin d) :=
  B.path (j : ℝ) b - (f j - f 0)

/-- `n` successful blocks: the error is `≤ δ` at all ticks `≤ nL` and `≤ δ/2` at tick `nL`. -/
def GoodUpTo (B : OccupationBrownian d Ξ) (f : ℕ → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (L n : ℕ) :
    Set Ξ :=
  {b | (∀ j ≤ n * L, ‖errAt B f j b‖ ≤ δ) ∧ ‖errAt B f (n * L) b‖ ≤ δ / 2}

theorem exists_steer_dir (hd : 1 ≤ d) (e : EuclideanSpace ℝ (Fin d)) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ ∀ w, ⟪e, w⟫_ℝ = ‖e‖ * ⟪u, w⟫_ℝ := by
  by_cases he : e = 0
  · refine ⟨dirVec (⟨0, hd⟩, true), norm_dirVec _, fun w => ?_⟩
    simp [he]
  · have hn : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
    refine ⟨‖e‖⁻¹ • e, ?_, fun w => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hn
    · rw [real_inner_smul_left, mul_inv_cancel_left₀ hn]

theorem good_chain (B : OccupationBrownian d Ξ) (hd : 1 ≤ d) (f : ℕ → EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (L : ℕ) (hL : 1 ≤ L)
    (hδ : (tubeA d + 1 / 2) ^ 2 * Real.sqrt L ≤ δ / 4)
    (hf : ∀ a k, k ≤ L → ‖f (a + k) - f a‖ ≤ Real.sqrt L / 2) (n : ℕ) :
    (tubeC0 / 2) ^ n ≤ B.law.real (GoodUpTo B f δ L n) := by
  haveI := B.probability
  have hc0 : 0 ≤ tubeC0 / 2 := by linarith [tubeC0_pos]
  have hA1 := tubeA_ge_one d
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hσ : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hδ0 : 0 ≤ δ := by nlinarith [mul_nonneg (sq_nonneg (tubeA d + 1 / 2)) hσ.le]
  induction n with
  | zero =>
    have e : GoodUpTo B f δ L 0 = Set.univ := by
      ext b
      simp only [GoodUpTo, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      have hz : errAt B f 0 b = 0 := by simp [errAt, B.zero]
      refine ⟨fun j hj => ?_, ?_⟩
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [hz, norm_zero]
        exact hδ0
      · simp only [zero_mul]
        rw [hz, norm_zero]
        linarith
    rw [e, pow_zero]
    exact measureReal_univ_eq_one.ge
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a, a = n * L := ⟨_, rfl⟩
    have hnL : (n + 1) * L = a + L := by rw [Nat.succ_mul, ha]
    let Z : Ξ → (Fin (a + 1) → EuclideanSpace ℝ (Fin d)) := fun b j => B.path ((j.val : ℕ) : ℝ) b
    let W : Ξ → (Fin (L + 1) → EuclideanSpace ℝ (Fin d)) :=
      fun b k => B.path ((a + k.val : ℕ) : ℝ) b - B.path (a : ℝ) b
    have hZ : Measurable Z := measurable_pi_lambda _ (fun j => B.measurablePath _)
    have hW : Measurable W :=
      measurable_pi_lambda _ (fun k => (B.measurablePath _).sub (B.measurablePath _))
    have hind : IndepFun Z W B.law := indep_past_block B a L
    let G : Set (Fin (a + 1) → EuclideanSpace ℝ (Fin d)) :=
      {z | (∀ j : Fin (a + 1), ‖z j - (f j.val - f 0)‖ ≤ δ) ∧
        ‖z (Fin.last a) - (f a - f 0)‖ ≤ δ / 2}
    let H : Set ((Fin (a + 1) → EuclideanSpace ℝ (Fin d)) × (Fin (L + 1) → EuclideanSpace ℝ (Fin d))) :=
      {p | ⟪p.1 (Fin.last a) - (f a - f 0), p.2 (Fin.last L)⟫_ℝ ≤
          -(‖p.1 (Fin.last a) - (f a - f 0)‖ * Real.sqrt L) ∧
        ∀ k : Fin (L + 1), ‖p.2 k‖ ≤ tubeA d * Real.sqrt L}
    have hG : MeasurableSet G := by
      have h1 : MeasurableSet {z : Fin (a + 1) → EuclideanSpace ℝ (Fin d) |
          ∀ j : Fin (a + 1), ‖z j - (f j.val - f 0)‖ ≤ δ} := by
        have e : {z : Fin (a + 1) → EuclideanSpace ℝ (Fin d) |
            ∀ j : Fin (a + 1), ‖z j - (f j.val - f 0)‖ ≤ δ} =
            ⋂ j : Fin (a + 1), {z | ‖z j - (f j.val - f 0)‖ ≤ δ} := by
          ext z
          simp
        rw [e]
        exact MeasurableSet.iInter (fun j =>
          measurableSet_le (((measurable_pi_apply j).sub_const _).norm) measurable_const)
      have h2 : MeasurableSet {z : Fin (a + 1) → EuclideanSpace ℝ (Fin d) |
          ‖z (Fin.last a) - (f a - f 0)‖ ≤ δ / 2} :=
        measurableSet_le (((measurable_pi_apply _).sub_const _).norm) measurable_const
      exact h1.inter h2
    have hH : MeasurableSet H := by
      have hc1 : Measurable (fun p : (Fin (a + 1) → EuclideanSpace ℝ (Fin d)) ×
          (Fin (L + 1) → EuclideanSpace ℝ (Fin d)) => p.1 (Fin.last a) - (f a - f 0)) :=
        ((measurable_pi_apply _).comp measurable_fst).sub_const _
      have hc2 : Measurable (fun p : (Fin (a + 1) → EuclideanSpace ℝ (Fin d)) ×
          (Fin (L + 1) → EuclideanSpace ℝ (Fin d)) => p.2 (Fin.last L)) :=
        (measurable_pi_apply _).comp measurable_snd
      have h1 : MeasurableSet {p : (Fin (a + 1) → EuclideanSpace ℝ (Fin d)) ×
          (Fin (L + 1) → EuclideanSpace ℝ (Fin d)) |
          ⟪p.1 (Fin.last a) - (f a - f 0), p.2 (Fin.last L)⟫_ℝ ≤
            -(‖p.1 (Fin.last a) - (f a - f 0)‖ * Real.sqrt L)} :=
        measurableSet_le (continuous_inner.measurable.comp (hc1.prodMk hc2)) ((hc1.norm.mul_const _).neg)
      have h2 : MeasurableSet {p : (Fin (a + 1) → EuclideanSpace ℝ (Fin d)) ×
          (Fin (L + 1) → EuclideanSpace ℝ (Fin d)) |
          ∀ k : Fin (L + 1), ‖p.2 k‖ ≤ tubeA d * Real.sqrt L} := by
        have e : {p : (Fin (a + 1) → EuclideanSpace ℝ (Fin d)) ×
            (Fin (L + 1) → EuclideanSpace ℝ (Fin d)) |
            ∀ k : Fin (L + 1), ‖p.2 k‖ ≤ tubeA d * Real.sqrt L} =
            ⋂ k : Fin (L + 1), {p | ‖p.2 k‖ ≤ tubeA d * Real.sqrt L} := by
          ext p
          simp
        rw [e]
        exact MeasurableSet.iInter (fun k =>
          measurableSet_le (((measurable_pi_apply k).comp measurable_snd).norm) measurable_const)
      exact h1.inter h2
    have hpre : Z ⁻¹' G = GoodUpTo B f δ L n := by
      ext b
      subst ha
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun j hj => h1 ⟨j, by omega⟩, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun j => h1 j.val (by have := j.2; omega), h2⟩
    have hslice : ∀ z ∈ G, tubeC0 / 2 ≤ B.law.real {b | (z, W b) ∈ H} := by
      intro z _
      obtain ⟨u, hu, hdir⟩ := exists_steer_dir hd (z (Fin.last a) - (f a - f 0))
      refine (block_event_prob B hd a L hL u hu).trans (measureReal_mono ?_)
      rintro b ⟨hb1, hb2⟩
      refine ⟨?_, fun k => hb2 k.val (Nat.lt_succ_iff.1 k.2)⟩
      show ⟪z (Fin.last a) - (f a - f 0),
        B.path ((a + L : ℕ) : ℝ) b - B.path (a : ℝ) b⟫_ℝ ≤
          -(‖z (Fin.last a) - (f a - f 0)‖ * Real.sqrt L)
      rw [hdir]
      have := mul_le_mul_of_nonneg_left hb1 (norm_nonneg (z (Fin.last a) - (f a - f 0)))
      linarith
    have hmark := markov_step B.law Z W hZ hW hind G H hG hH (tubeC0 / 2) hc0 hslice
    have hincl : {b | Z b ∈ G ∧ (Z b, W b) ∈ H} ⊆ GoodUpTo B f δ L (n + 1) := by
      rintro b ⟨⟨hG1, hG2⟩, hH1, hH2⟩
      have he0 : ‖errAt B f a b‖ ≤ δ / 2 := hG2
      have key : ∀ k, errAt B f (a + k) b = errAt B f a b +
          (B.path ((a + k : ℕ) : ℝ) b - B.path (a : ℝ) b) - (f (a + k) - f a) := by
        intro k
        unfold errAt
        abel
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hnL] at hj
        by_cases hja : j ≤ a
        · exact hG1 ⟨j, by omega⟩
        · obtain ⟨k, rfl⟩ : ∃ k, j = a + k := ⟨j - a, by omega⟩
          rw [key k]
          exact within_arith (errAt B f a b) _ _ he0 hA1 hσ.le le_rfl (hf a k (by omega)) hδ
            (hH2 ⟨k, by omega⟩)
      · rw [hnL, key L]
        exact step_arith (errAt B f a b) _ _ he0 hA1 hσ.le le_rfl (hf a L le_rfl) hδ
          (hH2 (Fin.last L)) hH1
    calc (tubeC0 / 2) ^ (n + 1) = tubeC0 / 2 * (tubeC0 / 2) ^ n := pow_succ' _ _
      _ ≤ tubeC0 / 2 * B.law.real (Z ⁻¹' G) := by
          rw [hpre]
          exact mul_le_mul_of_nonneg_left ih hc0
      _ ≤ B.law.real {b | Z b ∈ G ∧ (Z b, W b) ∈ H} := hmark
      _ ≤ B.law.real (GoodUpTo B f δ L (n + 1)) := measureReal_mono hincl

end Chain

/-! ## 9. The uniform tube probability -/

theorem kappa_aux (K ξ R L κ : ℝ) (hK : 0 < K) (hκ : κ ≤ ξ ^ 2 / (1024 * K)) (hL : L ≤ κ * R ^ 2) :
    K * L ≤ (ξ * R / 32) ^ 2 := by
  have hc : ξ ^ 2 / (1024 * K) * (1024 * K) = ξ ^ 2 := div_mul_cancel₀ _ (by positivity)
  have h1 : κ * (1024 * K) ≤ ξ ^ 2 := by
    calc κ * (1024 * K) ≤ ξ ^ 2 / (1024 * K) * (1024 * K) :=
          mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = ξ ^ 2 := hc
  have h2 : K * L ≤ K * (κ * R ^ 2) := mul_le_mul_of_nonneg_left hL hK.le
  have h3 : κ * (1024 * K) * R ^ 2 ≤ ξ ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg R)
  nlinarith

/-- The block length scale `κ₀` (depends on `d, t, ξ` only). -/
noncomputable def tubeKappa (d : ℕ) (t ξ : ℝ) : ℝ :=
  min (ξ ^ 2 / (1024 * (tubeA d + 1 / 2) ^ 4)) (1 / (4 * (t ^ 2 + 1)))

theorem tubeKappa_pos (d : ℕ) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : 0 < tubeKappa d t ξ := by
  have hA : 0 < tubeA d + 1 / 2 := by linarith [tubeA_ge_one d]
  unfold tubeKappa
  apply lt_min
  · exact div_pos (pow_pos hξ 2) (mul_pos (by norm_num) (pow_pos hA 4))
  · positivity

/-- The number of blocks. -/
noncomputable def tubeN (d : ℕ) (t ξ : ℝ) : ℕ := ⌈4 / tubeKappa d t ξ⌉₊

/-- **The probability** `p`, depending on `(d, t, ξ)` only. -/
noncomputable def tubeP (d : ℕ) (t ξ : ℝ) : ℝ := (tubeC0 / 2) ^ tubeN d t ξ

/-- The scale threshold `R₀`, depending on `(d, t, ξ)` only. -/
noncomputable def tubeR0 (d : ℕ) (t ξ : ℝ) : ℕ := ⌈2 / tubeKappa d t ξ⌉₊

theorem tubeP_pos (d : ℕ) (t ξ : ℝ) : 0 < tubeP d t ξ := by
  unfold tubeP
  exact pow_pos (half_pos tubeC0_pos) _

theorem tubeR0_ge_one (d : ℕ) (t : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : 1 ≤ tubeR0 d t ξ := by
  have hκ := tubeKappa_pos d t hξ
  have hκ2 : tubeKappa d t ξ ≤ 1 / (4 * (t ^ 2 + 1)) := min_le_right _ _
  have h5 : 1 / (4 * (t ^ 2 + 1)) ≤ 1 / 4 := by
    refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
    nlinarith [sq_nonneg t]
  have h2 : (1 : ℝ) ≤ 2 / tubeKappa d t ξ := by
    rw [le_div_iff₀ hκ]
    linarith
  have h3 : (1 : ℝ) ≤ (tubeR0 d t ξ : ℝ) := h2.trans (Nat.le_ceil _)
  exact_mod_cast h3

set_option maxHeartbeats 1800000 in
/-- **`TubeMass`, proved**: uniform in the covariance, the probability space and the start `x`. -/
theorem tubeMass_uniform {d : ℕ} (hd : 1 ≤ d) {t ξ : ℝ} (hξ : 0 < ξ)
    {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ) {R : ℕ}
    (hR : tubeR0 d t ξ ≤ R) : TubeMass B t ξ R (tubeP d t ξ) := by
  intro x hx
  haveI := B.probability
  have hκ := tubeKappa_pos d t hξ
  have hA := tubeA_ge_one d
  have hκ1 : tubeKappa d t ξ ≤ ξ ^ 2 / (1024 * (tubeA d + 1 / 2) ^ 4) := min_le_left _ _
  have hκ2 : tubeKappa d t ξ ≤ 1 / (4 * (t ^ 2 + 1)) := min_le_right _ _
  -- the scale
  have hRreal : 2 / tubeKappa d t ξ ≤ (R : ℝ) := by
    have h1 : 2 / tubeKappa d t ξ ≤ (tubeR0 d t ξ : ℝ) := Nat.le_ceil _
    exact h1.trans (by exact_mod_cast hR)
  have hRn : 1 ≤ R := (tubeR0_ge_one d t hξ).trans hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hRn
  have hRpos : (0 : ℝ) < R := by linarith
  have hκR : 2 ≤ tubeKappa d t ξ * (R : ℝ) ^ 2 := by
    have h1 : 2 ≤ tubeKappa d t ξ * (R : ℝ) := by
      rw [div_le_iff₀ hκ] at hRreal
      linarith
    nlinarith
  -- the block length
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = ⌊tubeKappa d t ξ * (R : ℝ) ^ 2⌋₊ := ⟨_, rfl⟩
  have hLle : (L : ℝ) ≤ tubeKappa d t ξ * (R : ℝ) ^ 2 := by
    rw [hLdef]
    exact Nat.floor_le (mul_pos hκ (pow_pos hRpos 2)).le
  have hLlt : tubeKappa d t ξ * (R : ℝ) ^ 2 < L + 1 := by
    rw [hLdef]
    exact Nat.lt_floor_add_one _
  have hLge : tubeKappa d t ξ * (R : ℝ) ^ 2 / 2 ≤ L := by linarith
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hLpos : (0 : ℝ) < L := by linarith
  have hσ : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hσ2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
  -- (C1)
  have hApos : 0 < tubeA d + 1 / 2 := by linarith
  have hC1 : (tubeA d + 1 / 2) ^ 2 * Real.sqrt L ≤ (ξ * R / 8) / 4 := by
    have hsqr : ((tubeA d + 1 / 2) ^ 2 * Real.sqrt L) ^ 2 ≤ (ξ * R / 32) ^ 2 := by
      have e1 : ((tubeA d + 1 / 2) ^ 2 * Real.sqrt L) ^ 2 = (tubeA d + 1 / 2) ^ 4 * L := by
        rw [mul_pow, hσ2]
        ring
      rw [e1]
      exact kappa_aux _ ξ R L _ (pow_pos hApos 4) hκ1 hLle
    have hnn : 0 ≤ ξ * R / 32 := by positivity
    by_contra hcon
    have hlt : ξ * R / 32 < (tubeA d + 1 / 2) ^ 2 * Real.sqrt L := by linarith
    have := mul_self_lt_mul_self hnn hlt
    nlinarith
  -- (C2)
  have hC2 : ∀ a k, k ≤ L → ‖lineTo R x (a + k) - lineTo R x a‖ ≤ Real.sqrt L / 2 := by
    intro a k hk
    refine (lineTo_step R hRn x a k).trans ?_
    have hkL : (k : ℝ) ≤ L := by exact_mod_cast hk
    have hxn : ‖x‖ ≤ t * R := hx
    have hR2 : (0 : ℝ) < (R : ℝ) ^ 2 := pow_pos hRpos 2
    have h1 : (k : ℝ) * ‖x‖ / (R : ℝ) ^ 2 ≤ (L : ℝ) * (t * R) / (R : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ hR2.le
      exact mul_le_mul hkL hxn (norm_nonneg _) hLpos.le
    refine h1.trans ?_
    rw [div_le_iff₀ hR2]
    have h3 : (L : ℝ) * t ^ 2 ≤ 1 / 4 * (R : ℝ) ^ 2 := by
      have h4 : (L : ℝ) * t ^ 2 ≤ tubeKappa d t ξ * (R : ℝ) ^ 2 * t ^ 2 :=
        mul_le_mul_of_nonneg_right hLle (sq_nonneg t)
      have h6 : tubeKappa d t ξ * (4 * (t ^ 2 + 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hκ2 (show (0 : ℝ) ≤ 4 * (t ^ 2 + 1) by positivity)
        rwa [one_div, inv_mul_cancel₀ (show (4 * (t ^ 2 + 1)) ≠ 0 by positivity)] at this
      have h5 : tubeKappa d t ξ * t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg t]
      have h7 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (R : ℝ))
      nlinarith
    have hnn : 0 ≤ Real.sqrt L / 2 * (R : ℝ) ^ 2 := by positivity
    by_contra hcon
    have hlt : Real.sqrt L / 2 * (R : ℝ) ^ 2 < (L : ℝ) * (t * R) := not_le.1 hcon
    have hms := mul_self_lt_mul_self hnn hlt
    have e5 : (Real.sqrt L / 2 * (R : ℝ) ^ 2) * (Real.sqrt L / 2 * (R : ℝ) ^ 2) =
        (L : ℝ) * (R : ℝ) ^ 4 / 4 := by
      linear_combination ((R : ℝ) ^ 4 / 4) * hσ2
    have h8 : (L : ℝ) * (L * t ^ 2) * (R : ℝ) ^ 2 ≤ (L : ℝ) * (1 / 4 * (R : ℝ) ^ 2) * (R : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hLpos.le) (sq_nonneg _)
    nlinarith
  -- the number of blocks
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = tubeN d t ξ := ⟨_, rfl⟩
  have hNge : 4 / tubeKappa d t ξ ≤ (N : ℝ) := by
    rw [hNdef]
    exact Nat.le_ceil _
  have hNL : 2 * (R : ℝ) ^ 2 ≤ (N : ℝ) * L := by
    have h1 : (4 / tubeKappa d t ξ) * (tubeKappa d t ξ * (R : ℝ) ^ 2 / 2) = 2 * (R : ℝ) ^ 2 := by
      have h4 : 4 / tubeKappa d t ξ * tubeKappa d t ξ = 4 := div_mul_cancel₀ _ hκ.ne'
      calc (4 / tubeKappa d t ξ) * (tubeKappa d t ξ * (R : ℝ) ^ 2 / 2)
          = (4 / tubeKappa d t ξ * tubeKappa d t ξ) * (R : ℝ) ^ 2 / 2 := by ring
        _ = 2 * (R : ℝ) ^ 2 := by
          rw [h4]
          ring
    calc 2 * (R : ℝ) ^ 2 = (4 / tubeKappa d t ξ) * (tubeKappa d t ξ * (R : ℝ) ^ 2 / 2) := h1.symm
      _ ≤ (N : ℝ) * L :=
        mul_le_mul hNge hLge (by have := mul_pos hκ (pow_pos hRpos 2); linarith) (Nat.cast_nonneg N)
  have hNL' : 2 * R ^ 2 ≤ N * L := by exact_mod_cast hNL
  -- apply the chain
  have hchain := good_chain B hd (lineTo R x) (δ := ξ * R / 8) L hL1 hC1 hC2 N
  have hsub : GoodUpTo B (lineTo R x) (ξ * R / 8) L N ⊆ excTube B (ξ * R / 8) R (2 * R ^ 2) x := by
    rintro b ⟨h1, _⟩ j hj
    have := h1 j (hj.trans hNL')
    unfold errAt at this
    rw [lineTo_zero, sub_zero] at this
    exact this
  calc tubeP d t ξ = (tubeC0 / 2) ^ N := by
        unfold tubeP
        rw [hNdef]
    _ ≤ B.law.real (GoodUpTo B (lineTo R x) (ξ * R / 8) L N) := hchain
    _ ≤ B.law.real (excTube B (ξ * R / 8) R (2 * R ^ 2) x) := measureReal_mono hsub

#print axioms tubeA_tail
#print axioms shiftBM
#print axioms block_max_good
#print axioms gaussian_left_tail
#print axioms block_event_prob
#print axioms step_arith
#print axioms indep_past_block
#print axioms markov_step
#print axioms good_chain
#print axioms tubeMass_uniform

end ORRW.Theorem11.Coupling
