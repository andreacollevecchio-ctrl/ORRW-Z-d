import BrownianAnnulusLaw
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Task 51, analytic part: a smooth compactly supported cutoff of `hrad d y = ‖y‖^(2-d)`

Everything here is deterministic.  `Cell d` and `hrad` are the project's.  The results:

* `taylor_step`: for `f ∈ C^∞` with `‖D³ f‖ ≤ K`,
  `|f (y+v) - (f y + Df(y)v + ½ D²f(y)(v,v))| ≤ K ‖v‖³/6`
  (derivatives are the nested `fderiv ℝ`; the proof is three monotone integrations along the segment).
* `radialCutoff d a b ha hb`: `(1 - β₁) β₂ · hrad d`, `β₁` an `a/4 .. a/2` bump about `0`, `β₂` a
  `2b .. 3b` bump about `0`.  It is `C^∞` on all of `Cell d`, has compact support, and equals
  `hrad d` on `{a/2 ≤ ‖y‖ ≤ 2b}`, hence on a neighbourhood of the closed annulus `{a ≤ ‖y‖ ≤ b}`.
* `lapl f y = Σ_i D²f(y)(e_i, e_i)` and `lapl_radialCutoff_eq_zero`: the Laplacian vanishes on
  `{a/2 < ‖y‖ < 2b}` (for `d ≥ 3`), through the exact second derivative of `hrad` along coordinate lines.
* `exists_derivative_bounds`: `f`, `Df`, `D²f`, `D³f` are uniformly bounded.
* `exists_harmonicCutoff`: all of the above in one statement.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical BigOperators InnerProductSpace ContDiff


namespace ORRW.Theorem11.Coupling
open PathMaximum

/-! ## 1. A one-dimensional third-order Taylor bound -/

theorem le_zero_of_deriv_le {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (h0 : g 0 ≤ 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, g' t ≤ 0) : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ 0 := by
  intro t ht
  have hcont : ContinuousOn g (Icc (0 : ℝ) 1) := fun s _ => (hg s).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Icc (0 : ℝ) 1)) :=
    fun s _ => (hg s).differentiableAt.differentiableWithinAt
  have hnp : ∀ s ∈ interior (Icc (0 : ℝ) 1), deriv g s ≤ 0 := by
    intro s hs
    rw [(hg s).deriv]
    exact hd s (interior_subset hs)
  have anti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hcont hdiff hnp
  exact (anti (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩) ht ht.1).trans h0

theorem taylor3_upper {φ φ1 φ2 φ3 : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ t, HasDerivAt φ (φ1 t) t) (h2 : ∀ t, HasDerivAt φ1 (φ2 t) t)
    (h3 : ∀ t, HasDerivAt φ2 (φ3 t) t) (hM : ∀ t ∈ Icc (0 : ℝ) 1, φ3 t ≤ M) :
    φ 1 ≤ φ 0 + φ1 0 + φ2 0 / 2 + M / 6 := by
  have d2 : ∀ t, HasDerivAt (fun s => φ2 s - (φ2 0 + M * s)) (φ3 t - M) t := by
    intro t
    exact ((h3 t).sub (((hasDerivAt_id' t).const_mul M).const_add (φ2 0))).congr_deriv (by ring)
  have s2 : ∀ t ∈ Icc (0 : ℝ) 1, φ2 t - (φ2 0 + M * t) ≤ 0 :=
    le_zero_of_deriv_le (g := fun s => φ2 s - (φ2 0 + M * s)) (g' := fun t => φ3 t - M) d2
      (by simp) (fun t ht => by
        show φ3 t - M ≤ 0
        linarith [hM t ht])
  have d1 : ∀ t, HasDerivAt (fun s => φ1 s - (φ1 0 + s * φ2 0 + M * (s * s) / 2))
      (φ2 t - (φ2 0 + M * t)) t := by
    intro t
    have hq : HasDerivAt (fun s : ℝ => M * (s * s) / 2) (M * (1 * t + t * 1) / 2) t :=
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul M).div_const 2
    have hl : HasDerivAt (fun s : ℝ => φ1 0 + s * φ2 0) (1 * φ2 0) t :=
      ((hasDerivAt_id' t).mul_const (φ2 0)).const_add (φ1 0)
    exact ((h2 t).sub (hl.add hq)).congr_deriv (by ring)
  have s1 : ∀ t ∈ Icc (0 : ℝ) 1, φ1 t - (φ1 0 + t * φ2 0 + M * (t * t) / 2) ≤ 0 :=
    le_zero_of_deriv_le (g := fun s => φ1 s - (φ1 0 + s * φ2 0 + M * (s * s) / 2))
      (g' := fun t => φ2 t - (φ2 0 + M * t)) d1 (by simp) (fun t ht => s2 t ht)
  have d0 : ∀ t, HasDerivAt
      (fun s => φ s - (φ 0 + s * φ1 0 + (s * s) * φ2 0 / 2 + M * (s * s * s) / 6))
      (φ1 t - (φ1 0 + t * φ2 0 + M * (t * t) / 2)) t := by
    intro t
    have hl : HasDerivAt (fun s : ℝ => φ 0 + s * φ1 0) (1 * φ1 0) t :=
      ((hasDerivAt_id' t).mul_const (φ1 0)).const_add (φ 0)
    have hq : HasDerivAt (fun s : ℝ => (s * s) * φ2 0 / 2) ((1 * t + t * 1) * φ2 0 / 2) t :=
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const (φ2 0)).div_const 2
    have hc : HasDerivAt (fun s : ℝ => M * (s * s * s) / 6)
        (M * ((1 * t + t * 1) * t + t * t * 1) / 6) t :=
      ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul (hasDerivAt_id' t)).const_mul M).div_const 6
    exact ((h1 t).sub ((hl.add hq).add hc)).congr_deriv (by ring)
  have s0 := le_zero_of_deriv_le
    (g := fun s => φ s - (φ 0 + s * φ1 0 + (s * s) * φ2 0 / 2 + M * (s * s * s) / 6))
    (g' := fun t => φ1 t - (φ1 0 + t * φ2 0 + M * (t * t) / 2)) d0 (by simp)
    (fun t ht => s1 t ht) 1 ⟨zero_le_one, le_rfl⟩
  have s0' : φ 1 - (φ 0 + 1 * φ1 0 + (1 * 1) * φ2 0 / 2 + M * (1 * 1 * 1) / 6) ≤ 0 := s0
  linarith

theorem taylor3_abs {φ φ1 φ2 φ3 : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ t, HasDerivAt φ (φ1 t) t) (h2 : ∀ t, HasDerivAt φ1 (φ2 t) t)
    (h3 : ∀ t, HasDerivAt φ2 (φ3 t) t) (hM : ∀ t ∈ Icc (0 : ℝ) 1, |φ3 t| ≤ M) :
    |φ 1 - (φ 0 + φ1 0 + φ2 0 / 2)| ≤ M / 6 := by
  have up := taylor3_upper h1 h2 h3 (fun t ht => (le_abs_self _).trans (hM t ht))
  have lo := taylor3_upper (φ := fun s => -φ s) (φ1 := fun s => -φ1 s) (φ2 := fun s => -φ2 s)
    (φ3 := fun s => -φ3 s) (M := M) (fun t => (h1 t).neg) (fun t => (h2 t).neg)
    (fun t => (h3 t).neg) (fun t ht => (neg_le_abs (φ3 t)).trans (hM t ht))
  have lo' : -φ 1 ≤ -φ 0 + -φ1 0 + -φ2 0 / 2 + M / 6 := lo
  rw [abs_le]
  constructor <;> linarith

/-! ## 2. Taylor's step in a normed space, along a segment -/

section Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_line_aux (y v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => y + s • v) v t :=
  (((hasDerivAt_id' t).smul_const v).const_add y).congr_deriv (one_smul ℝ v)

theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : Differentiable ℝ g) (y v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (y + s • v)) (fderiv ℝ g (y + t • v) v) t :=
  (hg (y + t • v)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line_aux y v t)

theorem hasDerivAt_line_two {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (y v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (y + s • v) v) (fderiv ℝ (fderiv ℝ f) (y + t • v) v v) t := by
  obtain ⟨_, c1⟩ := contDiff_infty_iff_fderiv.1 hf
  obtain ⟨d1, _⟩ := contDiff_infty_iff_fderiv.1 c1
  have a1 : HasDerivAt (fun s : ℝ => fderiv ℝ f (y + s • v))
      (fderiv ℝ (fderiv ℝ f) (y + t • v) v) t := hasDerivAt_line d1 y v t
  exact (a1.clm_apply (hasDerivAt_const t v)).congr_deriv (by simp)

theorem hasDerivAt_line_three {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (y v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (y + s • v) v v)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (y + t • v) v v v) t := by
  obtain ⟨_, c1⟩ := contDiff_infty_iff_fderiv.1 hf
  obtain ⟨_, c2⟩ := contDiff_infty_iff_fderiv.1 c1
  obtain ⟨d2, _⟩ := contDiff_infty_iff_fderiv.1 c2
  have a2 : HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (y + s • v))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (y + t • v) v) t := hasDerivAt_line d2 y v t
  have b0 : HasDerivAt (fun s : ℝ => fderiv ℝ (fderiv ℝ f) (y + s • v) v)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (y + t • v) v v) t :=
    (a2.clm_apply (hasDerivAt_const t v)).congr_deriv (by simp)
  exact (b0.clm_apply (hasDerivAt_const t v)).congr_deriv (by simp)

/-- The standard operator norm on a triply nested derivative, with its codomain
specified so type-class search on the pinned toolchain can identify it. -/
noncomputable abbrev thirdDerivativeNorm : Norm (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.hasOpNorm (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)

attribute [local instance] thirdDerivativeNorm

private theorem triple_bound {a b c t r : ℝ} (h1 : a ≤ b*r) (h2 : b ≤ c*r)
    (h3 : c ≤ t*r) (hr : 0 ≤ r) : a ≤ t*r^3 := by
  calc a ≤ b*r := h1
    _ ≤ (c*r)*r := mul_le_mul_of_nonneg_right h2 hr
    _ ≤ ((t*r)*r)*r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hr) hr
    _ = _ := by ring

theorem opNorm_three (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (v : E) : ‖T v v v‖ ≤ ‖T‖ * ‖v‖ ^ 3 := by
  have outer := ContinuousLinearMap.le_opNorm (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (σ₁₂ := RingHom.id ℝ) T v
  exact triple_bound ((T v v).le_opNorm v) ((T v).le_opNorm v) outer (norm_nonneg v)

/-- **Taylor step.**  `D f`, `D² f`, `D³ f` are the nested Fréchet derivatives. -/
theorem taylor_step {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {K : ℝ}
    (hK : ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ K) (y v : E) :
    |f (y + v) - (f y + fderiv ℝ f y v + fderiv ℝ (fderiv ℝ f) y v v / 2)| ≤ K * ‖v‖ ^ 3 / 6 := by
  obtain ⟨d0, _⟩ := contDiff_infty_iff_fderiv.1 hf
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (y + s • v)) (fderiv ℝ f (y + t • v) v) t :=
    fun t => hasDerivAt_line d0 y v t
  have hb : ∀ t ∈ Icc (0 : ℝ) 1,
      |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (y + t • v) v v v| ≤ K * ‖v‖ ^ 3 := by
    intro t _
    rw [← Real.norm_eq_abs]
    exact (opNorm_three _ v).trans
      (mul_le_mul_of_nonneg_right (hK _) (pow_nonneg (norm_nonneg v) 3))
  have key := taylor3_abs h1 (hasDerivAt_line_two hf y v) (hasDerivAt_line_three hf y v) hb
  have key' : |f (y + (1 : ℝ) • v) - (f (y + (0 : ℝ) • v) + fderiv ℝ f (y + (0 : ℝ) • v) v +
      fderiv ℝ (fderiv ℝ f) (y + (0 : ℝ) • v) v v / 2)| ≤ K * ‖v‖ ^ 3 / 6 := key
  simpa only [one_smul, zero_smul, add_zero] using key'

/-- The line second derivative is the Hessian on `(v, v)`. -/
theorem line_second {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (y v : E) :
    deriv (deriv (fun s : ℝ => f (y + s • v))) 0 = fderiv ℝ (fderiv ℝ f) y v v := by
  obtain ⟨d0, _⟩ := contDiff_infty_iff_fderiv.1 hf
  have h1 : deriv (fun s : ℝ => f (y + s • v)) = fun s => fderiv ℝ f (y + s • v) v :=
    funext fun s => (hasDerivAt_line d0 y v s).deriv
  rw [h1, (hasDerivAt_line_two hf y v 0).deriv, zero_smul, add_zero]

/-- A smooth compactly supported function has uniformly bounded derivatives up to order three. -/
theorem exists_derivative_bounds {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ z, ‖f z‖ ≤ K) ∧ (∀ z, ‖fderiv ℝ f z‖ ≤ K) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ K) := by
  obtain ⟨_, c1⟩ := contDiff_infty_iff_fderiv.1 hf
  obtain ⟨_, c2⟩ := contDiff_infty_iff_fderiv.1 c1
  obtain ⟨_, c3⟩ := contDiff_infty_iff_fderiv.1 c2
  obtain ⟨C0, h0⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨C1, h1⟩ := c1.continuous.bounded_above_of_compact_support (hc.fderiv ℝ)
  obtain ⟨C2, h2⟩ := c2.continuous.bounded_above_of_compact_support ((hc.fderiv ℝ).fderiv ℝ)
  obtain ⟨C3, h3⟩ := c3.continuous.bounded_above_of_compact_support
    (((hc.fderiv ℝ).fderiv ℝ).fderiv ℝ)
  refine ⟨max (max C0 C1) (max C2 C3), ?_, fun z => (h0 z).trans ?_, fun z => (h1 z).trans ?_,
    fun z => (h2 z).trans ?_, fun z => (h3 z).trans ?_⟩
  · exact ((norm_nonneg _).trans (h0 0)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end Step

attribute [local instance] thirdDerivativeNorm

/-! ## 3. Algebra and calculus for `hrad` -/

theorem hrad_eq_rpow (d : ℕ) (z : Cell d) :
    hrad d z = (‖z‖ ^ 2) ^ (-((d - 2 : ℕ) : ℝ) / 2) := by
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  rw [← Real.rpow_two, ← Real.rpow_mul h0,
    show (2 : ℝ) * (-((d - 2 : ℕ) : ℝ) / 2) = -((d - 2 : ℕ) : ℝ) by ring,
    Real.rpow_neg h0, Real.rpow_natCast]
  exact inv_pow _ _

theorem contDiffAt_hrad (d : ℕ) {y : Cell d} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (hrad d) y := by
  show ContDiffAt ℝ ∞ (fun z : Cell d => (‖z‖⁻¹) ^ (d - 2)) y
  exact ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).pow (d - 2)

/-- Second derivative of `s ↦ (ρ + 2cs + s²)^q` at `0`. -/
theorem second_deriv_rpow_quad (ρ c q : ℝ) (hρ : ρ ≠ 0)
    (hne : ∀ᶠ s in 𝓝 (0 : ℝ), ρ + 2 * c * s + s * s ≠ 0) :
    deriv (deriv (fun s : ℝ => (ρ + 2 * c * s + s * s) ^ q)) 0 =
      2 * q * ρ ^ (q - 1) + 2 * c * q * (2 * c * (q - 1) * ρ ^ (q - 1 - 1)) := by
  have hP : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ρ + 2 * c * s + s * s) (2 * c + 2 * s) s := by
    intro s
    exact ((((hasDerivAt_id' s).const_mul (2 * c)).const_add ρ).add
      ((hasDerivAt_id' s).mul (hasDerivAt_id' s))).congr_deriv (by ring)
  have h1 : deriv (fun s : ℝ => (ρ + 2 * c * s + s * s) ^ q) =ᶠ[𝓝 0]
      fun s : ℝ => (2 * c + 2 * s) * q * (ρ + 2 * c * s + s * s) ^ (q - 1) := by
    filter_upwards [hne] with s hs
    exact ((hP s).rpow_const (Or.inl hs)).deriv
  rw [h1.deriv_eq]
  have hs0 : ρ + 2 * c * 0 + 0 * 0 ≠ 0 := by
    simpa using hρ
  have hA : HasDerivAt (fun s : ℝ => (ρ + 2 * c * s + s * s) ^ (q - 1))
      ((2 * c + 2 * 0) * (q - 1) * (ρ + 2 * c * 0 + 0 * 0) ^ (q - 1 - 1)) 0 :=
    (hP 0).rpow_const (Or.inl hs0)
  have hB : HasDerivAt (fun s : ℝ => (2 * c + 2 * s) * q) (2 * q) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (2 * c)).mul_const q).congr_deriv (by ring)
  have hG : HasDerivAt (fun s : ℝ => (2 * c + 2 * s) * q * (ρ + 2 * c * s + s * s) ^ (q - 1))
      (2 * q * ρ ^ (q - 1) + 2 * c * q * (2 * c * (q - 1) * ρ ^ (q - 1 - 1))) 0 :=
    (hB.mul hA).congr_deriv (by simp only [mul_zero, add_zero, zero_mul])
  exact hG.deriv

theorem second_deriv_hrad_line {d : ℕ} {y e : Cell d} (hy : y ≠ 0) (he : ‖e‖ = 1) {q : ℝ}
    (hq : q = -((d - 2 : ℕ) : ℝ) / 2) :
    deriv (deriv (fun s : ℝ => hrad d (y + s • e))) 0 =
      2 * q * (‖y‖ ^ 2) ^ (q - 1) +
        2 * ⟪y, e⟫_ℝ * q * (2 * ⟪y, e⟫_ℝ * (q - 1) * (‖y‖ ^ 2) ^ (q - 1 - 1)) := by
  have hQ : ∀ s : ℝ, ‖y + s • e‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, e⟫_ℝ * s + s * s := by
    intro s
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hfun : (fun s : ℝ => hrad d (y + s • e)) =
      fun s : ℝ => (‖y‖ ^ 2 + 2 * ⟪y, e⟫_ℝ * s + s * s) ^ q := by
    funext s
    rw [hrad_eq_rpow d (y + s • e), hQ s, hq]
  have hcont : Continuous (fun s : ℝ => y + s • e) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hne0 : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • e ≠ 0 :=
    hcont.continuousAt.eventually_ne (by simpa using hy)
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), ‖y‖ ^ 2 + 2 * ⟪y, e⟫_ℝ * s + s * s ≠ 0 := by
    filter_upwards [hne0] with s hs
    rw [← hQ s]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hs)
  rw [hfun]
  exact second_deriv_rpow_quad (‖y‖ ^ 2) ⟪y, e⟫_ℝ q (pow_ne_zero 2 (norm_ne_zero_iff.2 hy)) hne

theorem lap_algebra (n : ℕ) (c : Fin n → ℝ) (ρ q A B : ℝ) (hsum : ∑ i, c i ^ 2 = ρ)
    (hBA : B * ρ = A) (hq : 2 * q = -((n : ℝ) - 2)) :
    ∑ i, (2 * q * A + 2 * c i * q * (2 * c i * (q - 1) * B)) = 0 := by
  calc ∑ i, (2 * q * A + 2 * c i * q * (2 * c i * (q - 1) * B))
      = ∑ i, (2 * q * A + (4 * q * (q - 1) * B) * c i ^ 2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = (n : ℝ) * (2 * q * A) + (4 * q * (q - 1) * B) * ∑ i, c i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
    _ = 0 := by
        rw [hsum]
        linear_combination (4 * q * (q - 1)) * hBA + (2 * q * A) * hq

/-! ## 4. The coordinate Laplacian -/

/-- The standard orthonormal basis of `Cell d`. -/
noncomputable abbrev stdBasis (d : ℕ) : OrthonormalBasis (Fin d) ℝ (Cell d) :=
  EuclideanSpace.basisFun (Fin d) ℝ

/-- `Δ f (y) = Σ_i D²f(y)(e_i, e_i)`. -/
noncomputable def lapl {d : ℕ} (f : Cell d → ℝ) (y : Cell d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fderiv ℝ f) y (stdBasis d i) (stdBasis d i)

theorem lapl_eq_zero_of_eventuallyEq_hrad {d : ℕ} (hd : 3 ≤ d) {f : Cell d → ℝ}
    (hf : ContDiff ℝ ∞ f) {y : Cell d} (hy : y ≠ 0) (hev : f =ᶠ[𝓝 y] hrad d) :
    lapl f y = 0 := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = -((d - 2 : ℕ) : ℝ) / 2 := ⟨_, rfl⟩
  have hρ : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
  have term : ∀ i : Fin d, fderiv ℝ (fderiv ℝ f) y (stdBasis d i) (stdBasis d i) =
      2 * q * (‖y‖ ^ 2) ^ (q - 1) +
        2 * ⟪y, stdBasis d i⟫_ℝ * q *
          (2 * ⟪y, stdBasis d i⟫_ℝ * (q - 1) * (‖y‖ ^ 2) ^ (q - 1 - 1)) := by
    intro i
    rw [← line_second hf y (stdBasis d i)]
    have tend : Tendsto (fun s : ℝ => y + s • stdBasis d i) (𝓝 0) (𝓝 y) := by
      have h := (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun s : ℝ => y + s • stdBasis d i)).tendsto 0
      simpa using h
    have hev1 : (fun s : ℝ => f (y + s • stdBasis d i)) =ᶠ[𝓝 0]
        fun s : ℝ => hrad d (y + s • stdBasis d i) := tend.eventually hev
    rw [hev1.deriv.deriv_eq]
    exact second_deriv_hrad_line hy ((stdBasis d).norm_eq_one i) hq
  have sumsq : ∑ i : Fin d, ⟪y, stdBasis d i⟫_ℝ ^ 2 = ‖y‖ ^ 2 := by
    rw [← (stdBasis d).sum_sq_norm_inner y]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hBA : (‖y‖ ^ 2) ^ (q - 1 - 1) * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ (q - 1) := by
    have h := Real.rpow_add_one hρ (q - 1 - 1)
    rw [show q - 1 - 1 + 1 = q - 1 by ring] at h
    exact h.symm
  have hq2 : 2 * q = -((d : ℝ) - 2) := by
    rw [hq, Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    ring
  unfold lapl
  refine (Finset.sum_congr rfl (fun i _ => term i)).trans ?_
  exact lap_algebra d (fun i => ⟪y, stdBasis d i⟫_ℝ) (‖y‖ ^ 2) q ((‖y‖ ^ 2) ^ (q - 1))
    ((‖y‖ ^ 2) ^ (q - 1 - 1)) sumsq hBA hq2

/-! ## 5. The cutoff -/

section Cutoff

variable (d : ℕ) {a b : ℝ}

/-- Inner bump: `1` on `closedBall 0 (a/4)`, supported in `ball 0 (a/2)`. -/
noncomputable def innerBump (ha : 0 < a) : ContDiffBump (0 : Cell d) :=
  ⟨a / 4, a / 2, by positivity, by linarith⟩

/-- Outer bump: `1` on `closedBall 0 (2b)`, supported in `ball 0 (3b)`. -/
noncomputable def outerBump (hb : 0 < b) : ContDiffBump (0 : Cell d) :=
  ⟨2 * b, 3 * b, by positivity, by linarith⟩

/-- `(1 - β₁) β₂ · hrad d`. -/
noncomputable def radialCutoff (ha : 0 < a) (hb : 0 < b) : Cell d → ℝ :=
  fun y => (1 - (innerBump d ha) y) * (outerBump d hb) y * hrad d y

theorem radialCutoff_eq (ha : 0 < a) (hb : 0 < b) {y : Cell d} (h1 : a / 2 ≤ ‖y‖)
    (h2 : ‖y‖ ≤ 2 * b) : radialCutoff d ha hb y = hrad d y := by
  have e1 : (innerBump d ha) y = 0 := by
    apply (innerBump d ha).zero_of_le_dist
    show a / 2 ≤ dist y 0
    rw [dist_zero_right]
    exact h1
  have e2 : (outerBump d hb) y = 1 := by
    apply (outerBump d hb).one_of_mem_closedBall
    show y ∈ Metric.closedBall (0 : Cell d) (2 * b)
    rw [mem_closedBall_zero_iff]
    exact h2
  simp [radialCutoff, e1, e2]

theorem radialCutoff_contDiff (ha : 0 < a) (hb : 0 < b) : ContDiff ℝ ∞ (radialCutoff d ha hb) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have hball : Metric.closedBall (0 : Cell d) (a / 4) ∈ 𝓝 (0 : Cell d) :=
      Metric.closedBall_mem_nhds _ (by positivity)
    have hev : radialCutoff d ha hb =ᶠ[𝓝 (0 : Cell d)] fun _ => (0 : ℝ) := by
      filter_upwards [hball] with z hz
      have h1 : (innerBump d ha) z = 1 := (innerBump d ha).one_of_mem_closedBall hz
      simp [radialCutoff, h1]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have h1 : ContDiffAt ℝ ∞ (fun z : Cell d => 1 - (innerBump d ha) z) y :=
      contDiffAt_const.sub (innerBump d ha).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (outerBump d hb) y := (outerBump d hb).contDiffAt
    exact (h1.mul h2).mul (contDiffAt_hrad d hy)

theorem radialCutoff_hasCompactSupport (ha : 0 < a) (hb : 0 < b) :
    HasCompactSupport (radialCutoff d ha hb) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Cell d) (3 * b)) ?_
  intro z hz
  rw [mem_closedBall_zero_iff, not_le] at hz
  have e2 : (outerBump d hb) z = 0 := by
    apply (outerBump d hb).zero_of_le_dist
    show 3 * b ≤ dist z 0
    rw [dist_zero_right]
    exact hz.le
  simp [radialCutoff, e2]

theorem radialCutoff_eventuallyEq (ha : 0 < a) (hb : 0 < b) {y : Cell d} (h1 : a ≤ ‖y‖)
    (h2 : ‖y‖ ≤ b) : radialCutoff d ha hb =ᶠ[𝓝 y] hrad d := by
  have hopen : IsOpen {z : Cell d | a / 2 < ‖z‖ ∧ ‖z‖ < 2 * b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hmem : y ∈ {z : Cell d | a / 2 < ‖z‖ ∧ ‖z‖ < 2 * b} := ⟨by linarith, by linarith⟩
  filter_upwards [hopen.mem_nhds hmem] with z hz
  exact radialCutoff_eq d ha hb hz.1.le hz.2.le

theorem lapl_radialCutoff_eq_zero (hd : 3 ≤ d) (ha : 0 < a) (hb : 0 < b) {y : Cell d}
    (h1 : a / 2 < ‖y‖) (h2 : ‖y‖ < 2 * b) : lapl (radialCutoff d ha hb) y = 0 := by
  have hy : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hopen : IsOpen {z : Cell d | a / 2 < ‖z‖ ∧ ‖z‖ < 2 * b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hev : radialCutoff d ha hb =ᶠ[𝓝 y] hrad d := by
    filter_upwards [hopen.mem_nhds (show y ∈ {z : Cell d | a / 2 < ‖z‖ ∧ ‖z‖ < 2 * b} from ⟨h1, h2⟩)]
      with z hz
    exact radialCutoff_eq d ha hb hz.1.le hz.2.le
  exact lapl_eq_zero_of_eventuallyEq_hrad hd (radialCutoff_contDiff d ha hb) hy hev

/-- **The concrete deliverable.**  For `d ≥ 3` and `0 < a < b`: a `C^∞`, compactly supported
`f : Cell d → ℝ` that equals `hrad d` on `{a/2 ≤ ‖y‖ ≤ 2b}` (so on a neighbourhood of the closed annulus),
has vanishing Laplacian on `{a/2 < ‖y‖ < 2b}`, and uniformly bounded derivatives up to order three. -/
theorem exists_harmonicCutoff (hd : 3 ≤ d) (ha : 0 < a) (hab : a < b) :
    ∃ f : Cell d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ y : Cell d, a / 2 ≤ ‖y‖ → ‖y‖ ≤ 2 * b → f y = hrad d y) ∧
      (∀ y : Cell d, a ≤ ‖y‖ → ‖y‖ ≤ b → f =ᶠ[𝓝 y] hrad d) ∧
      (∀ y : Cell d, a / 2 < ‖y‖ → ‖y‖ < 2 * b → lapl f y = 0) ∧
      ∃ K : ℝ, 0 ≤ K ∧ (∀ z, ‖f z‖ ≤ K) ∧ (∀ z, ‖fderiv ℝ f z‖ ≤ K) ∧
        (∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K) ∧
        (∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ K) := by
  have hb : 0 < b := ha.trans hab
  exact ⟨radialCutoff d ha hb, radialCutoff_contDiff d ha hb,
    radialCutoff_hasCompactSupport d ha hb,
    fun y h1 h2 => radialCutoff_eq d ha hb h1 h2,
    fun y h1 h2 => radialCutoff_eventuallyEq d ha hb h1 h2,
    fun y h1 h2 => lapl_radialCutoff_eq_zero d hd ha hb h1 h2,
    exists_derivative_bounds (radialCutoff_contDiff d ha hb) (radialCutoff_hasCompactSupport d ha hb)⟩

end Cutoff

#print axioms taylor_step
#print axioms line_second
#print axioms hrad_eq_rpow
#print axioms second_deriv_rpow_quad
#print axioms second_deriv_hrad_line
#print axioms lapl_eq_zero_of_eventuallyEq_hrad
#print axioms radialCutoff_contDiff
#print axioms radialCutoff_hasCompactSupport
#print axioms exists_derivative_bounds
#print axioms exists_harmonicCutoff

end ORRW.Theorem11.Coupling
