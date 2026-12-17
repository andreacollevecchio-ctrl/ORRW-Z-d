/-
  Task 72, part 4.  Constants and the export into `Family.trialInputs_of_weighted_estimates`.

  Checked in the cumulative escape selection build. See README.md.

  * `sqrt_threshold`, `exists_threshold`: `K ≤ c √k` as soon as `(K/c)² ≤ k`.
  * `Family.weightConstants_of_thresholds`: the fields `large` and `margin` of `Family.WeightConstants` from
    the two explicit threshold inequalities on `k₀ = f.threshold none` and `k₁ = f.threshold (some _)`.
  * `Family.flux_of_tangentNets`: the complete `flux` hypothesis of `Family.trialInputs_of_weighted_estimates`,
    for both trigger types, from tangent nets on the actual final flag sets (`Test.finalFlags`, which contain
    the centres flagged by half-cap expenditure) with any escape constant
    `b.escape a ≤ c₀ a / (265^d · A_max a)`.
  * `Family.trialInputs_of_tangentNets`: `trialInputs_of_weighted_estimates` with `flux` replaced by the
    tangent nets.
-/
import EscapeOccupation

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ControllerTriggers OuterEntrance

/-! ## 1. Thresholds -/

theorem sqrt_threshold {K c k : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hk : (K / c) ^ 2 ≤ k) :
    K ≤ c * Real.sqrt k := by
  have h1 : K / c ≤ Real.sqrt k := by
    calc K / c = Real.sqrt ((K / c) ^ 2) := (Real.sqrt_sq (div_nonneg hK hc.le)).symm
      _ ≤ Real.sqrt k := Real.sqrt_le_sqrt hk
  have h2 := mul_le_mul_of_nonneg_left h1 hc.le
  rwa [mul_div_cancel₀ K hc.ne'] at h2

theorem exists_threshold (K c : ℝ) : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → (K / c) ^ 2 ≤ (k : ℝ) :=
  ⟨⌈(K / c) ^ 2⌉₊, fun k hk => (Nat.le_ceil _).trans (by exact_mod_cast hk)⟩

variable {d : ℕ} {I L : Type*}

namespace OuterEntrance.Family

variable (f : Family d)

/-- **`WeightConstants` from explicit thresholds.**  The escape constant and the continuation factor of each
tag are positive; the two thresholds `k₀`, `k₁` exceed the squares of the explicit ratios. -/
theorem weightConstants_of_thresholds (hd : 1 ≤ d) (cv : 0 < f.Cv)
    (slack : (d * f.g.holes + 4 * d * f.g.holes + 2 : ℕ) + (Pstar d + 1) + 5 ≤ f.Cv)
    (c₀ H C c : ℝ) (c₀pos : 0 < c₀) (H0 : 0 ≤ H) (Cpos : 0 < C) (cpos : 0 < c)
    (escape factor : Option f.g.Tag → ℝ) (esc : ∀ a, 0 < escape a) (fac : ∀ a, 0 < factor a)
    (fac1 : ∀ a, factor a ≤ 1)
    (hlarge : ∀ a, (2 * ((⌈4 / eta d⌉₊ : ℝ) + 1) / escape a) ^ 2 ≤ (f.threshold a : ℝ))
    (hmargin : ∀ a, (3 * (4 / c₀ + 2) /
      (weightedTrialLambda H C c * eta d * (factor a * (escape a / 2)))) ^ 2 ≤ (f.threshold a : ℝ)) :
    ∃ b : f.WeightConstants, b.escape = escape ∧ b.factor = factor := by
  have lam : 0 < weightedTrialLambda H C c := (weightedTrialLambda_spec H C c Cpos cpos).1
  have ep := eta_pos hd
  refine ⟨⟨c₀, H, C, c, escape, factor, cv, c₀pos, H0, Cpos, cpos, slack, ?_,
    fun a => (fac a).le, fac1, ?_⟩, rfl, rfl⟩
  · intro a
    exact sqrt_threshold (by positivity) (esc a) (hlarge a)
  · intro a
    have hc' : 0 < weightedTrialLambda H C c * eta d * (factor a * (escape a / 2)) :=
      mul_pos (mul_pos lam ep) (mul_pos (fac a) (half_pos (esc a)))
    have h := sqrt_threshold (by positivity) hc' (hmargin a)
    calc 3 * (4 / c₀ + 2)
        ≤ weightedTrialLambda H C c * eta d * (factor a * (escape a / 2)) *
            Real.sqrt (f.threshold a) := h
      _ = weightedTrialLambda H C c * eta d *
            (factor a * (escape a / 2 * Real.sqrt (f.threshold a))) := by ring

/-! ## 2. The `flux` hypothesis -/

/-- **The `flux` hypothesis of `trialInputs_of_weighted_estimates` from tangent nets**, for both trigger
types and the actual final flag sets. -/
theorem flux_of_tangentNets (hd : 4 ≤ d) (b : f.WeightConstants)
    (c₀ Amax : Option f.g.Tag → ℝ) (hA : ∀ a, 1 ≤ Amax a) (hc : ∀ a, 0 ≤ c₀ a)
    (hesc : ∀ a, b.escape a ≤ netEscape d (c₀ a) (Amax a))
    {T : Table (Cell d) I L} {i : I} {R N : ℕ} {x : Cell d}
    (P : CoverPolicy T i R N x (f.tests R x)) (U : Finset (Cell d))
    (supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop)
    (mono : ∀ a F j z w w', supports a F j z w → 0 ≤ w' → w' ≤ w → supports a F j z w')
    (hell : ∀ a, 1 ≤ (f.scale R a : ℝ)) (hk : ∀ a, 1 ≤ f.threshold a)
    (net : ∀ a (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L), f.validTag P a w →
      (f.test P U a).hit (fun j : U => j.val) w →
      let D := f.test P U a
      let flags := D.finalFlags (fun j : U => j.val) w
      Nonempty (TangentNet flags D.ell (c₀ a) (Amax a) D.threshold (supports a flags))) :
    ∀ a (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L), f.validTag P a w →
      (f.test P U a).hit (fun j : U => j.val) w →
      let D := f.test P U a
      let flags := D.finalFlags (fun j : U => j.val) w
      Nonempty (Flux flags D.ell (b.escape a) D.threshold (supports a flags)) := by
  intro a w ok hit D flags
  obtain ⟨Nt⟩ := net a w ok hit
  have hellD : 0 < D.ell := by
    show (0 : ℝ) < (f.scale R a : ℝ)
    exact lt_of_lt_of_le zero_lt_one (hell a)
  have hkD : 1 ≤ D.threshold := by
    show 1 ≤ f.threshold a
    exact hk a
  obtain ⟨g⟩ := flux_of_tangentNet hd hellD (hA a) (hc a) hkD (mono a flags) Nt
  have mass : b.escape a * Real.sqrt D.threshold ≤ ∑ j ∈ g.centres, g.raw j :=
    (mul_le_mul_of_nonneg_right (hesc a) (Real.sqrt_nonneg _)).trans g.mass
  exact ⟨⟨g.centres, g.subset, g.apart, g.original, g.tangent, g.raw, g.raw0, g.raw1,
    g.supports_lower, mass, g.outside⟩⟩

/-- **`trialInputs_of_weighted_estimates` with `flux` supplied by tangent nets.** -/
theorem trialInputs_of_tangentNets [MeasurableSpace L] (hd : 4 ≤ d) (b : f.WeightConstants)
    (c₀ Amax : Option f.g.Tag → ℝ) (hA : ∀ a, 1 ≤ Amax a) (hc : ∀ a, 0 ≤ c₀ a)
    (hesc : ∀ a, b.escape a ≤ netEscape d (c₀ a) (Amax a)) (hk : ∀ a, 1 ≤ f.threshold a) :
    ∀ᶠ R : ℕ in atTop,
    ∃ n : ℕ, ∃ point : Cell d → Fin n → Cell d,
    (∀ a : Option f.g.Tag, ∀ x z : Cell d, dist z x = 16 * (f.scale R a : ℝ) →
        ∃ j, dist (point x j) z ≤ (1 / (f.scale R a : ℝ) ^ 2) / 2 ∧
          dist (point x j) x = 16 * (f.scale R a : ℝ)) ∧
    ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (x : Cell d)
      (P : CoverPolicy T i R N x (f.tests R x))
      (U : Finset (Cell d)), f.Enumerates R x U →
    ∀ (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L))
      (supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop),
    (∀ a F j z w w', supports a F j z w → 0 ≤ w' → w' ≤ w → supports a F j z w') →
    (∀ a w, f.validTag P a w → (f.test P U a).hit (fun j : U => j.val) w →
      let D := f.test P U a
      let flags := D.finalFlags (fun j : U => j.val) w
      Nonempty (TangentNet flags D.ell (c₀ a) (Amax a) D.threshold (supports a flags))) →
    (∀ l : f.ListId U (Fin n) f.g.holes (2 * f.g.holes + 2),
      Ready (fun j : U => j.val) (fun j : U => point j.val) (f.test P U) supports b.escape l →
      ListTrials μ (fun j : U => j.val) (fun j : U => point j.val) (f.test P U l.1) l
        (f.extra P l) (visitCap f.Cv R) b.H (b.c₀ * (R : ℝ) ^ 2 / 2) b.C b.c (b.factor l.1)) →
    Nonempty (f.TrialInputs P U μ f.g.holes (2 * f.g.holes + 2) (2 * 129 ^ d) (Pstar d + 1)) := by
  filter_upwards [f.trialInputs_of_weighted_estimates (I := I) (L := L) (by omega) b,
    f.weight_scales (by omega) b.cv] with R main dt
  obtain ⟨n, point, snap, rest⟩ := main
  refine ⟨n, point, snap, ?_⟩
  intro T i N x P U enum μ supports mono net trials
  exact rest T i N x P U enum μ supports
    (f.flux_of_tangentNets hd b c₀ Amax hA hc hesc P U supports mono
      (fun a => (dt.2.2 a).1) hk net) trials

end OuterEntrance.Family

end ORRW.Theorem11.Coupling
