import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.CompactOpen
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Functional-limit transfer from proposal ticks to genuine jumps (Task 34)

Manuscript: the jump-clock passage of `ORRW.tex` (after Lemma `retry`): the proposal chain
`S_k` converges (rescaled) to a Brownian motion with covariance `Σ_tick`; the genuine jumps are the
times `τ_m = invClock C m` at which the proposal clock `C` (Task 29, `ClockPath`) increases, with
`C_n / n → θ`; the jump chain is `W_m = S_{τ_m}`; the conclusion is the Brownian limit of `W` with
covariance `Σ_jump = Σ_tick / θ`.

## Statements and inputs
* `interp`, `interp_eval`: linear interpolation of a sequence (finite sum of hat functions); continuous.
* **Interpolation error** `interp_comp_close`: if `S` is constant on `[τ_m, τ_{m+1}-1]` and
  `‖W_{m+1} - W_m‖ ≤ J` (`W_m = S_{τ_m}`), then `‖interp S (interp τ s) − interp W s‖ ≤ J` for all
  `s ≥ 0` (both points lie on the segment `[W_m, W_{m+1}]`).
* **Interpolated clock** `interp_clock_close`: the *locally uniform inverse-clock limit of Task 29*
  (`∀ T ε, ∃ N, ∀ n ≥ N, ∀ t ∈ [0,T], |τ_{⌊nt⌋}/n − t/θ| ≤ ε`; this is the conclusion of
  `ClockPath.uniform` / `jump_clock_inverse_limit`, taken here as the hypothesis `hunif`) gives
  `|interp τ (n t) / n − t/θ| ≤ ε + 1/(nθ)`.
* **Converging together** `converging_together`: if `Y_n ⇒ μ` and `d(Y_n,Z_n) → 0` in probability, then
  `Z_n ⇒ μ` (proved from the portmanteau closed-set bound; mathlib has no Slutsky lemma).
* **Joint convergence with a deterministic clock** `joint_convergence`: `X_n ⇒ μ` and `Z_n → a`
  in probability give `(Z_n, X_n) ⇒ δ_a ⊗ μ`.
* **Continuity of composition** `continuous_comp_paths`: `(z, x) ↦ x ∘ z` is continuous
  `C([0,T],[0,T']) × C([0,T'],E) → C([0,T],E)` (`ContinuousMap.continuous_comp'`, compact `[0,T']`).
* `time_change_limit`: `X_n ∘ Z_n ⇒ μ ∘ a` (continuous mapping).
* `jump_functional_limit`: **export.**  With `a(t) = t/θ` and the Brownian scaling identity
  `(brown' Σ).map (· ∘ a) = brown (Σ/θ)` (input), the jump-chain paths `Y_n` converge to
  `brown (Σ_tick/θ)` when `X_n ⇒ brown' Σ_tick`, `Z_n → a` in probability and
  `d(Y_n, X_n ∘ Z_n) → 0` in probability (the step-bound estimate `J/√n`).
* `jump_covariance_posdef`: `Σ_tick` positive definite and `θ > 0` imply `Σ_tick/θ` positive definite.

## Remaining hypotheses (inputs)
The proposal-chain functional limit `X_n ⇒ brown' Σ_tick`; the Task 29 inverse-clock limit; the identification
of the rescaled polygon paths with the abstract random paths `X_n, Y_n, Z_n` (`comp_dist_le` is the
deterministic comparison, pointwise in `ω`); the Brownian scaling identity `hscale`; the Borel
structures on the path spaces (`OpensMeasurableSpace`), and measurability of the random distances.
-/

open Filter Topology MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace ORRW.JumpClockTimeChange

/-! ## 1. Linear interpolation -/

/-- The hat function `max 0 (1 − |s|)`. -/
noncomputable def hat (s : ℝ) : ℝ := max 0 (1 - |s|)

theorem continuous_hat : Continuous hat :=
  continuous_const.max (continuous_const.sub continuous_abs)

section Interp

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Linear interpolation of the first `N` terms of a sequence. -/
noncomputable def interp (N : ℕ) (u : ℕ → M) (s : ℝ) : M :=
  ∑ k ∈ Finset.range N, hat (s - k) • u k

theorem continuous_interp (N : ℕ) (u : ℕ → M) : Continuous (interp N u) := by
  unfold interp
  refine continuous_finset_sum _ (fun k _ => ?_)
  exact (continuous_hat.comp (continuous_id.sub continuous_const)).smul continuous_const

/-- On `[m, m+1)` the interpolation is the convex combination of `u m` and `u (m+1)`. -/
theorem interp_eval (N : ℕ) (u : ℕ → M) {s : ℝ} (h0 : 0 ≤ s) (hN : ⌊s⌋₊ + 1 < N) :
    interp N u s = (1 - (s - ⌊s⌋₊)) • u ⌊s⌋₊ + (s - ⌊s⌋₊) • u (⌊s⌋₊ + 1) := by
  have h1 : ((⌊s⌋₊ : ℕ) : ℝ) ≤ s := Nat.floor_le h0
  have h2 : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
  have hmN : ⌊s⌋₊ ∈ Finset.range N := Finset.mem_range.2 (by omega)
  have hm1N : ⌊s⌋₊ + 1 ∈ Finset.range N := Finset.mem_range.2 hN
  have zero : ∀ c ∈ Finset.range N, c ≠ ⌊s⌋₊ ∧ c ≠ ⌊s⌋₊ + 1 → hat (s - c) • u c = 0 := by
    intro c _ hc
    have hz : hat (s - c) = 0 := by
      unfold hat
      apply max_eq_left
      rcases lt_or_gt_of_ne hc.1 with hlt | hgt
      · have hc1 : (c : ℝ) + 1 ≤ ⌊s⌋₊ := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hnn : 0 ≤ s - c := by linarith
        rw [abs_of_nonneg hnn]
        linarith
      · have hc2 : ⌊s⌋₊ + 2 ≤ c := by
          have := hc.2
          omega
        have hc3 : (⌊s⌋₊ : ℝ) + 2 ≤ c := by exact_mod_cast hc2
        have hng : s - c < 0 := by linarith
        rw [abs_of_neg hng]
        linarith
    rw [hz, zero_smul]
  unfold interp
  rw [Finset.sum_eq_add ⌊s⌋₊ (⌊s⌋₊ + 1) (by omega) zero (fun h => absurd hmN h)
    (fun h => absurd hm1N h)]
  have a1 : hat (s - ⌊s⌋₊) = 1 - (s - ⌊s⌋₊) := by
    unfold hat
    have hnn : 0 ≤ s - (⌊s⌋₊ : ℝ) := by linarith
    rw [abs_of_nonneg hnn]
    exact max_eq_right (by linarith)
  have a2 : hat (s - ((⌊s⌋₊ + 1 : ℕ) : ℝ)) = s - ⌊s⌋₊ := by
    unfold hat
    push_cast
    have hnp : s - ((⌊s⌋₊ : ℝ) + 1) ≤ 0 := by linarith
    rw [abs_of_nonpos hnp]
    have hb : 0 ≤ 1 - -(s - ((⌊s⌋₊ : ℝ) + 1)) := by linarith
    rw [max_eq_right hb]
    ring
  rw [a1, a2]

/-- **Interpolation error bound by the step bound.**  If `S` is constant between consecutive
jump times, then the composed path `interp S ∘ interp τ` stays within `J` of the interpolated jump
chain `interp (S ∘ τ)`, where `J` bounds the jump increments. -/
theorem interp_comp_close (S : ℕ → M) (τ : ℕ → ℕ) (hτ : Monotone τ)
    (hconst : ∀ m k, τ m ≤ k → k < τ (m + 1) → S k = S (τ m)) (J : ℝ)
    (hJ : ∀ m, ‖S (τ (m + 1)) - S (τ m)‖ ≤ J) (M' N : ℕ) (hN : τ M' + 2 ≤ N)
    {s : ℝ} (h0 : 0 ≤ s) (hs : ⌊s⌋₊ + 1 < M') :
    ‖interp N S (interp M' (fun k => (τ k : ℝ)) s) - interp M' (fun k => S (τ k)) s‖ ≤ J := by
  have hfl : ((⌊s⌋₊ : ℕ) : ℝ) ≤ s := Nat.floor_le h0
  have hfl2 : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
  have eW := interp_eval M' (fun k => S (τ k)) h0 hs
  have eτ := interp_eval M' (fun k => (τ k : ℝ)) h0 hs
  generalize ⌊s⌋₊ = m at hfl hfl2 eW eτ hs
  simp only [smul_eq_mul] at eτ
  rw [eW]
  have hl0 : 0 ≤ s - m := by linarith
  have hl1 : s - m < 1 := by linarith
  have hτm : τ m ≤ τ (m + 1) := hτ (Nat.le_succ m)
  have hτM : τ (m + 1) ≤ τ M' := hτ hs.le
  have hτmR : (τ m : ℝ) ≤ τ (m + 1) := by exact_mod_cast hτm
  have hA1 : (τ m : ℝ) ≤ interp M' (fun k => (τ k : ℝ)) s := by
    rw [eτ]
    nlinarith [mul_nonneg hl0 (sub_nonneg.2 hτmR)]
  have hA2 : interp M' (fun k => (τ k : ℝ)) s ≤ τ (m + 1) := by
    rw [eτ]
    nlinarith [mul_nonneg (show 0 ≤ 1 - (s - m) by linarith) (sub_nonneg.2 hτmR)]
  generalize interp M' (fun k => (τ k : ℝ)) s = A at hA1 hA2 ⊢
  have hA0 : 0 ≤ A := le_trans (Nat.cast_nonneg _) hA1
  have hj1 : τ m ≤ ⌊A⌋₊ := Nat.le_floor hA1
  have hj2 : ⌊A⌋₊ ≤ τ (m + 1) := Nat.floor_le_of_le hA2
  have hjfl : ((⌊A⌋₊ : ℕ) : ℝ) ≤ A := Nat.floor_le hA0
  have hjfl2 : A < (⌊A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one A
  have eS := interp_eval N S hA0 (by omega)
  generalize ⌊A⌋₊ = j at hj1 hj2 hjfl hjfl2 eS
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      interp N S A = S (τ m) + c • (S (τ (m + 1)) - S (τ m)) := by
    by_cases hj : j < τ (m + 1)
    · have hSj : S j = S (τ m) := hconst m j hj1 hj
      by_cases hj' : j + 1 < τ (m + 1)
      · have hSj' : S (j + 1) = S (τ m) := hconst m (j + 1) (by omega) hj'
        refine ⟨0, le_rfl, zero_le_one, ?_⟩
        rw [eS, hSj, hSj', ← add_smul]
        simp
      · have hj'' : j + 1 = τ (m + 1) := by omega
        refine ⟨A - j, by linarith, by linarith, ?_⟩
        rw [eS, hSj, hj'']
        module
    · have hjeq : j = τ (m + 1) := by omega
      have hAj : A - j = 0 := by
        have : (j : ℝ) = τ (m + 1) := by exact_mod_cast hjeq
        linarith
      refine ⟨1, zero_le_one, le_rfl, ?_⟩
      rw [eS, hAj, hjeq]
      module
  rw [hc]
  have hD : ‖S (τ (m + 1)) - S (τ m)‖ ≤ J := hJ m
  calc ‖S (τ m) + c • (S (τ (m + 1)) - S (τ m)) -
        ((1 - (s - m)) • S (τ m) + (s - m) • S (τ (m + 1)))‖
      = ‖(c - (s - m)) • (S (τ (m + 1)) - S (τ m))‖ := by
        congr 1
        module
    _ = |c - (s - m)| * ‖S (τ (m + 1)) - S (τ m)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖S (τ (m + 1)) - S (τ m)‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [abs_le]
        constructor <;> linarith
    _ ≤ J := by rw [one_mul]; exact hD

end Interp

/-- **The interpolated inverse clock is uniformly close to `t/θ`.**  The hypothesis `hunif` is the
conclusion of Task 29's `ClockPath.uniform` on `[0, T+1]`, at tolerance `ε`: `|τ_{⌊nt⌋}/n − t/θ| ≤ ε`. -/
theorem interp_clock_close (τ : ℕ → ℕ) (θ ε T : ℝ) (hθ : 0 < θ) (n M : ℕ) (hn : 1 ≤ n)
    (hunif : ∀ t ∈ Set.Icc (0 : ℝ) (T + 1), |(τ ⌊(n : ℝ) * t⌋₊ : ℝ) / n - t / θ| ≤ ε)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (hM : ⌊(n : ℝ) * t⌋₊ + 1 < M) :
    |interp M (fun k => (τ k : ℝ)) (n * t) / n - t / θ| ≤ ε + 1 / (n * θ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hs0 : 0 ≤ (n : ℝ) * t := mul_nonneg hnpos.le ht.1
  have hfl : ((⌊(n : ℝ) * t⌋₊ : ℕ) : ℝ) ≤ n * t := Nat.floor_le hs0
  have hfl2 : (n : ℝ) * t < (⌊(n : ℝ) * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have eτ := interp_eval M (fun k => (τ k : ℝ)) hs0 hM
  simp only [smul_eq_mul] at eτ
  have hx := hunif t ⟨ht.1, by linarith [ht.2]⟩
  have hinv0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have ht' : t + 1 / n ∈ Set.Icc (0 : ℝ) (T + 1) := by
    refine ⟨add_nonneg ht.1 hinv0, ?_⟩
    have h1n : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnpos]
      exact hnR
    linarith [ht.2]
  have hfl' : ⌊(n : ℝ) * (t + 1 / n)⌋₊ = ⌊(n : ℝ) * t⌋₊ + 1 := by
    have hmul : (n : ℝ) * (t + 1 / n) = n * t + 1 := by field_simp [hnpos.ne']; ring
    rw [hmul]
    exact Nat.floor_add_one hs0
  have hy := hunif (t + 1 / n) ht'
  rw [hfl'] at hy
  generalize ⌊(n : ℝ) * t⌋₊ = m at hfl hfl2 eτ hx hy
  rw [eτ]
  have hl0 : 0 ≤ (n : ℝ) * t - m := by linarith
  have hl1 : (n : ℝ) * t - m < 1 := by linarith
  have hxabs := abs_le.1 hx
  have hyabs := abs_le.1 hy
  have hcc : (t + 1 / n) / θ = t / θ + 1 / (n * θ) := by ring
  rw [hcc] at hyabs
  have hδ : 0 ≤ 1 / ((n : ℝ) * θ) := by positivity
  have e : ((1 - (n * t - m)) * (τ m : ℝ) + (n * t - m) * (τ (m + 1) : ℝ)) / n - t / θ =
      (1 - (n * t - m)) * ((τ m : ℝ) / n - t / θ) +
        (n * t - m) * ((τ (m + 1) : ℝ) / n - t / θ) := by
    ring
  rw [e, abs_le]
  have p1 : (1 - (n * t - m)) * ((τ m : ℝ) / n - t / θ) ≤ (1 - (n * t - m)) * ε :=
    mul_le_mul_of_nonneg_left hxabs.2 (by linarith)
  have p2 : (1 - (n * t - m)) * (-ε) ≤ (1 - (n * t - m)) * ((τ m : ℝ) / n - t / θ) :=
    mul_le_mul_of_nonneg_left hxabs.1 (by linarith)
  have p3 : (n * t - m) * ((τ (m + 1) : ℝ) / n - t / θ) ≤
      (n * t - m) * (ε + 1 / (n * θ)) :=
    mul_le_mul_of_nonneg_left (by linarith [hyabs.2]) hl0
  have p4 : (n * t - m) * (-ε) ≤ (n * t - m) * ((τ (m + 1) : ℝ) / n - t / θ) :=
    mul_le_mul_of_nonneg_left (by linarith [hyabs.1]) hl0
  have p5 : (n * t - m) * (1 / ((n : ℝ) * θ)) ≤ 1 / ((n : ℝ) * θ) :=
    mul_le_of_le_one_left hδ hl1.le
  have q1 : (1 - (n * t - m)) * ε = ε - (n * t - m) * ε := by ring
  have q2 : (1 - (n * t - m)) * (-ε) = -ε + (n * t - m) * ε := by ring
  have q3 : (n * t - m) * (ε + 1 / (n * θ)) = (n * t - m) * ε + (n * t - m) * (1 / (n * θ)) := by
    ring
  have q4 : (n * t - m) * (-ε) = -((n * t - m) * ε) := by ring
  constructor <;> linarith

/-! ## 2. Converging together (mathlib has no Slutsky lemma) -/

section Probability

variable {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]

/-- The law of a random element, as a probability measure. -/
noncomputable def lawOf (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → S} (hf : Measurable f) :
    ProbabilityMeasure S :=
  ⟨P.map f, isProbabilityMeasure_map hf.aemeasurable⟩

omit [MetricSpace S] [OpensMeasurableSpace S] in
theorem lawOf_apply (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → S} (hf : Measurable f)
    {F : Set S} (hF : MeasurableSet F) :
    ((lawOf P hf : ProbabilityMeasure S) : Measure S) F = P (f ⁻¹' F) :=
  Measure.map_apply hf hF

/-- **Converging together** (Billingsley, Thm 3.1): if `Y_n ⇒ μ` and `d(Y_n, Z_n) → 0` in
probability, then `Z_n ⇒ μ`. -/
theorem converging_together (P : Measure Ω) [IsProbabilityMeasure P] (Y Z : ℕ → Ω → S)
    (hY : ∀ n, Measurable (Y n)) (hZ : ∀ n, Measurable (Z n)) (μ : ProbabilityMeasure S)
    (hlim : Tendsto (fun n => lawOf P (hY n)) atTop (𝓝 μ))
    (hclose : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => P {ω | δ ≤ dist (Y n ω) (Z n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n => lawOf P (hZ n)) atTop (𝓝 μ) := by
  have hclosed : ∀ F : Set S, IsClosed F →
      limsup (fun n => ((lawOf P (hZ n) : ProbabilityMeasure S) : Measure S) F) atTop ≤
        (μ : Measure S) F := by
    intro F hF
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨e, he, hsum⟩ : ∃ e : ℝ≥0, 0 < e ∧ (e : ℝ≥0∞) + e + e = ε := by
      refine ⟨ε / 3, div_pos hε (by norm_num), ?_⟩
      rw [← ENNReal.coe_add, ← ENNReal.coe_add]
      congr 1
      apply NNReal.coe_injective
      push_cast
      ring
    have he' : (e : ℝ≥0∞) ≠ 0 := by exact_mod_cast he.ne'
    have hcth : Tendsto (fun r : ℝ => (μ : Measure S) (cthickening r F)) (𝓝 0)
        (𝓝 ((μ : Measure S) F)) :=
      tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF
    have hlt : (μ : Measure S) F < (μ : Measure S) F + e :=
      ENNReal.lt_add_right (measure_ne_top _ _) he'
    obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1 (hcth.eventually (gt_mem_nhds hlt))
    have hδ : 0 < η / 2 := half_pos hη
    have hδs : (μ : Measure S) (cthickening (η / 2) F) < (μ : Measure S) F + e := by
      apply hηs
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      linarith
    have hY1 : ∀ᶠ n in atTop, ((lawOf P (hY n) : ProbabilityMeasure S) : Measure S)
        (cthickening (η / 2) F) < (μ : Measure S) (cthickening (η / 2) F) + e := by
      have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim
        (isClosed_cthickening (δ := η / 2) (E := F))
      exact eventually_lt_of_limsup_lt
        (lt_of_le_of_lt h (ENNReal.lt_add_right (measure_ne_top _ _) he'))
    have hY2 : ∀ᶠ n in atTop, P {ω | η / 2 ≤ dist (Y n ω) (Z n ω)} < e :=
      (hclose (η / 2) hδ).eventually (gt_mem_nhds (pos_iff_ne_zero.2 he'))
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hY1, hY2] with n hn1 hn2
    have hsub : Z n ⁻¹' F ⊆ (Y n ⁻¹' cthickening (η / 2) F) ∪
        {ω | η / 2 ≤ dist (Y n ω) (Z n ω)} := by
      intro ω hω
      by_cases hd : η / 2 ≤ dist (Y n ω) (Z n ω)
      · exact Or.inr hd
      · left
        exact mem_cthickening_of_dist_le (Y n ω) (Z n ω) (η / 2) F hω (not_le.1 hd).le
    rw [lawOf_apply P (hZ n) hF.measurableSet]
    have hYn := lawOf_apply P (hY n) (isClosed_cthickening (δ := η / 2) (E := F)).measurableSet
    calc P (Z n ⁻¹' F)
        ≤ P (Y n ⁻¹' cthickening (η / 2) F) + P {ω | η / 2 ≤ dist (Y n ω) (Z n ω)} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ((μ : Measure S) (cthickening (η / 2) F) + e) + e := by
          rw [← hYn]
          exact add_le_add hn1.le hn2.le
      _ ≤ (((μ : Measure S) F + e) + e) + e :=
          add_le_add (add_le_add hδs.le le_rfl) le_rfl
      _ = (μ : Measure S) F + ε := by
          rw [← hsum]
          ring
  have hopen : ∀ G : Set S, IsOpen G → (μ : Measure S) G ≤
      liminf (fun n => ((lawOf P (hZ n) : ProbabilityMeasure S) : Measure S) G) atTop :=
    limsup_measure_closed_le_iff_liminf_measure_open_ge.1 hclosed
  refine tendsto_of_forall_isOpen_le_liminf (fun G hG => ?_)
  apply ENNReal.coe_le_coe.mp
  have hmap :
      ENNReal.ofNNReal (liminf (fun n => (lawOf P (hZ n) : ProbabilityMeasure S) G) atTop) =
        liminf (ENNReal.ofNNReal ∘ fun n => (lawOf P (hZ n) : ProbabilityMeasure S) G) atTop :=
    Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono
      (fun n => (lawOf P (hZ n) : ProbabilityMeasure S) G) ENNReal.continuous_coe.continuousAt
      (IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩) ⟨0, by simp⟩
  rw [hmap]
  change ((μ G : ℝ≥0) : ℝ≥0∞) ≤
    liminf (fun n => (((lawOf P (hZ n) : ProbabilityMeasure S) G : ℝ≥0) : ℝ≥0∞)) atTop
  simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hopen G hG

/-- Convergence almost surely implies the in-probability closeness used by
`converging_together`; `hm` is the measurability of the random distance (automatic for separable
path spaces). -/
theorem close_of_ae (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ → Ω → ℝ) (hd0 : ∀ n ω, 0 ≤ d n ω)
    (hm : ∀ n, AEStronglyMeasurable (d n) P) (hae : ∀ᵐ ω ∂P, Tendsto (fun n => d n ω) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P {ω | δ ≤ d n ω}) atTop (𝓝 0) := by
  have h := tendstoInMeasure_of_tendsto_ae (g := fun _ => (0 : ℝ)) hm hae
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ)
    (fun n => zero_le _) (fun n => measure_mono ?_)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd0 n ω)]
  exact hω

end Probability

/-! ## 3. Joint convergence with a deterministic clock, and composition -/

section Joint

variable {Ω A B : Type*} [MeasurableSpace Ω] [MetricSpace A] [MetricSpace B]
  [MeasurableSpace A] [MeasurableSpace B] [OpensMeasurableSpace B]
  [BorelSpace (A × B)]

/-- `lawOf` commutes with continuous maps. -/
theorem map_lawOf {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
    {S : Type*} [MetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → S} (hf : Measurable f) {g : S → C}
    (hg : Continuous g) :
    (lawOf P hf).map hg.measurable.aemeasurable = lawOf P (hg.measurable.comp hf) := by
  apply Subtype.ext
  exact Measure.map_map hg.measurable hf

/-- **Joint convergence with a deterministic limiting clock.**  If `X_n ⇒ μ` and `Z_n → a` in
probability, with `a` deterministic, then `(Z_n, X_n) ⇒ δ_a ⊗ μ`, the image of `μ` under
`x ↦ (a, x)`. -/
theorem joint_convergence (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → B) (Z : ℕ → Ω → A)
    (hX : ∀ n, Measurable (X n)) (hZ : ∀ n, Measurable (Z n)) (a : A) (μ : ProbabilityMeasure B)
    (hlim : Tendsto (fun n => lawOf P (hX n)) atTop (𝓝 μ))
    (hclock : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P {ω | δ ≤ dist (Z n ω) a}) atTop (𝓝 0)) :
    Tendsto (fun n => lawOf P ((hZ n).prodMk (hX n))) atTop
      (𝓝 (μ.map (continuous_const.prodMk continuous_id : Continuous fun x : B => (a, x)).measurable.aemeasurable)) := by
  have hc : Continuous fun x : B => (a, x) := continuous_const.prodMk continuous_id
  have hY : ∀ n, Measurable (fun ω => (a, X n ω)) := fun n => measurable_const.prodMk (hX n)
  have h1 : Tendsto (fun n => (lawOf P (hX n)).map hc.measurable.aemeasurable) atTop
      (𝓝 (μ.map hc.measurable.aemeasurable)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hc
  have h2 : Tendsto (fun n => lawOf P (hY n)) atTop (𝓝 (μ.map hc.measurable.aemeasurable)) := by
    refine h1.congr (fun n => ?_)
    exact map_lawOf P (hX n) hc
  refine converging_together P (fun n ω => (a, X n ω)) (fun n ω => (Z n ω, X n ω)) hY
    (fun n => (hZ n).prodMk (hX n)) _ h2 (fun δ hδ => ?_)
  refine (hclock δ hδ).congr' (Eventually.of_forall fun n => ?_)
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, Prod.dist_eq, dist_self]
  rw [dist_comm a (Z n ω), max_eq_left dist_nonneg]

/-- **Time-change limit.**  For a continuous `Φ : A × B → C` (composition of paths), `X_n ⇒ μ`
and `Z_n → a` in probability give `Φ(Z_n, X_n) ⇒ μ ∘ Φ(a, ·)`. -/
theorem time_change_limit {C : Type*} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → B) (Z : ℕ → Ω → A)
    (hX : ∀ n, Measurable (X n)) (hZ : ∀ n, Measurable (Z n)) (a : A) (μ : ProbabilityMeasure B)
    (hlim : Tendsto (fun n => lawOf P (hX n)) atTop (𝓝 μ))
    (hclock : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => P {ω | δ ≤ dist (Z n ω) a}) atTop (𝓝 0))
    (Φ : A × B → C) (hΦ : Continuous Φ) :
    Tendsto (fun n => lawOf P (hΦ.measurable.comp ((hZ n).prodMk (hX n)))) atTop
      (𝓝 ((μ.map (continuous_const.prodMk continuous_id : Continuous fun x : B => (a, x)).measurable.aemeasurable).map
        hΦ.measurable.aemeasurable)) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (joint_convergence P X Z hX hZ a μ hlim hclock) hΦ
  refine h.congr (fun n => ?_)
  exact map_lawOf P ((hZ n).prodMk (hX n)) hΦ

end Joint

/-! ## 4. Path spaces: composition is continuous -/

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T T' : ℝ)

/-- Composition of paths `(z, x) ↦ x ∘ z`, `C([0,T],[0,T']) × C([0,T'],E) → C([0,T],E)`. -/
def pathComp : C(Icc (0 : ℝ) T, Icc (0 : ℝ) T') × C(Icc (0 : ℝ) T', E) → C(Icc (0 : ℝ) T, E) :=
  fun p => p.2.comp p.1

omit [NormedSpace ℝ E] in
theorem continuous_comp_paths : Continuous (pathComp (E := E) T T') :=
  ContinuousMap.continuous_comp'

/-- The deterministic limiting clock `t ↦ t/θ`, from `[0,T]` into `[0,T']`, `T' ≥ T/θ`. -/
noncomputable def clockLimit (θ : ℝ) (hθ : 0 < θ) (_hT : 0 ≤ T) (hTT : T / θ ≤ T') :
    C(Icc (0 : ℝ) T, Icc (0 : ℝ) T') where
  toFun t := ⟨(t : ℝ) / θ, div_nonneg t.2.1 hθ.le,
    (div_le_div_of_nonneg_right t.2.2 hθ.le).trans hTT⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.div_const θ

/-- The deterministic time change `x ↦ x ∘ (t ↦ t/θ)` on path space. -/
noncomputable def timeChange (θ : ℝ) (hθ : 0 < θ) (hT : 0 ≤ T) (hTT : T / θ ≤ T') :
    C(Icc (0 : ℝ) T', E) → C(Icc (0 : ℝ) T, E) :=
  fun x => pathComp T T' (clockLimit T T' θ hθ hT hTT, x)

omit [NormedSpace ℝ E] in
theorem continuous_timeChange (θ : ℝ) (hθ : 0 < θ) (hT : 0 ≤ T) (hTT : T / θ ≤ T') :
    Continuous (timeChange (E := E) T T' θ hθ hT hTT) :=
  (continuous_comp_paths (E := E) T T').comp (continuous_const.prodMk continuous_id)

/-- Pointwise comparison of the composed proposal path with the interpolated jump chain:
`dist (X ∘ Z) Y ≤ c · J`, where `c` is the space scaling and `J` the step bound. -/
theorem comp_dist_le (S : ℕ → E) (τ : ℕ → ℕ) (hτ : Monotone τ)
    (hconst : ∀ m k, τ m ≤ k → k < τ (m + 1) → S k = S (τ m)) (J c : ℝ) (hc : 0 ≤ c)
    (hJ : ∀ m, ‖S (τ (m + 1)) - S (τ m)‖ ≤ J) (n M' N : ℕ) (hn : 1 ≤ n) (hN : τ M' + 2 ≤ N)
    (hM : ∀ t : Icc (0 : ℝ) T, ⌊(n : ℝ) * t⌋₊ + 1 < M')
    (X : C(Icc (0 : ℝ) T', E)) (Z : C(Icc (0 : ℝ) T, Icc (0 : ℝ) T'))
    (Y : C(Icc (0 : ℝ) T, E))
    (hXf : ∀ s : Icc (0 : ℝ) T', X s = c • interp N S (n * s))
    (hYf : ∀ t : Icc (0 : ℝ) T, Y t = c • interp M' (fun k => S (τ k)) (n * t))
    (hZf : ∀ t : Icc (0 : ℝ) T, ((Z t : Icc (0 : ℝ) T') : ℝ) =
      interp M' (fun k => (τ k : ℝ)) (n * t) / n) :
    dist (pathComp T T' (Z, X)) Y ≤ c * J := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hJ0 : 0 ≤ J := le_trans (norm_nonneg _) (hJ 0)
  rw [ContinuousMap.dist_le (mul_nonneg hc hJ0)]
  intro t
  have e1 : (pathComp T T' (Z, X)) t = X (Z t) := rfl
  have key : ∀ x : ℝ, (n : ℝ) * (x / n) = x := fun x => by field_simp
  rw [e1, hXf (Z t), hYf t, hZf t, key, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    (interp_comp_close S τ hτ hconst J hJ M' N hN (mul_nonneg (Nat.cast_nonneg n) t.2.1) (hM t)) hc

/-- The sup distance of a clock path from `t ↦ t/θ` tends to zero, from the locally uniform
inverse-clock limit (Task 29) applied on `[0, T+1]`. -/
theorem clock_dist_tendsto (θ : ℝ) (hθ : 0 < θ) (hT : 0 ≤ T) (hTT : T / θ ≤ T') (τ : ℕ → ℕ)
    (hinv : ∀ T₁ ε : ℝ, 0 ≤ T₁ → 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) T₁,
      |(τ ⌊(n : ℝ) * t⌋₊ : ℝ) / n - t / θ| ≤ ε)
    (Zn : ℕ → C(Icc (0 : ℝ) T, Icc (0 : ℝ) T')) (Mn : ℕ → ℕ)
    (hMn : ∀ n : ℕ, ∀ t : Icc (0 : ℝ) T, ⌊(n : ℝ) * t⌋₊ + 1 < Mn n)
    (hZf : ∀ n : ℕ, 1 ≤ n → ∀ t : Icc (0 : ℝ) T, ((Zn n t : Icc (0 : ℝ) T') : ℝ) =
      interp (Mn n) (fun k => (τ k : ℝ)) (n * t) / n) :
    Tendsto (fun n => dist (Zn n) (clockLimit T T' θ hθ hT hTT)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hinv (T + 1) (ε / 2) (by linarith) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / (θ * ε))
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnR : (N₂ : ℝ) ≤ n := by exact_mod_cast hnN₂
  have hnpos : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hsmall : 1 / ((n : ℝ) * θ) < ε / 2 := by
    rw [div_lt_iff₀ (mul_pos hnpos hθ)]
    have h2 : 2 / (θ * ε) < n := lt_of_lt_of_le hN₂ hnR
    rw [div_lt_iff₀ (mul_pos hθ hε)] at h2
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hle : dist (Zn n) (clockLimit T T' θ hθ hT hTT) ≤ ε / 2 + 1 / ((n : ℝ) * θ) := by
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    rw [Subtype.dist_eq, hZf n hn1 t]
    have := interp_clock_close τ θ (ε / 2) T hθ n (Mn n) hn1 (hN₁ n hnN₁) t.2 (hMn n t)
    simpa [clockLimit, Real.dist_eq] using this
  linarith

end Paths

/-! ## 5. Export -/

section Export

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T T' : ℝ)
  [MeasurableSpace C(Icc (0 : ℝ) T', E)] [OpensMeasurableSpace C(Icc (0 : ℝ) T', E)]
  [MeasurableSpace C(Icc (0 : ℝ) T, E)] [BorelSpace C(Icc (0 : ℝ) T, E)]
  [MeasurableSpace C(Icc (0 : ℝ) T, Icc (0 : ℝ) T')]
  [BorelSpace (C(Icc (0 : ℝ) T, Icc (0 : ℝ) T') × C(Icc (0 : ℝ) T', E))]

omit [NormedSpace ℝ E] in
/-- **Functional-limit transfer to the genuine jumps.**  Let `X_n` be the rescaled proposal-chain
paths on `[0,T']`, `X_n ⇒ brown' Σ_tick`; `Z_n` the rescaled interpolated clocks, `Z_n → a = (t ↦ t/θ)`
in probability (from `clock_dist_tendsto`); `Y_n` the rescaled interpolated jump chains, with
`d(Y_n, X_n ∘ Z_n) → 0` in probability (from `comp_dist_le`, error `≤ J/√n`).  With the Brownian scaling
identity `hscale : (brown' V).map (· ∘ a) = brown (V/θ)` (input), `Y_n ⇒ brown (Σ_tick/θ)`. -/
theorem jump_functional_limit {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ)
    (hθ : 0 < θ) (hT : 0 ≤ T) (hTT : T / θ ≤ T')
    (X : ℕ → Ω → C(Icc (0 : ℝ) T', E)) (Z : ℕ → Ω → C(Icc (0 : ℝ) T, Icc (0 : ℝ) T'))
    (Y : ℕ → Ω → C(Icc (0 : ℝ) T, E))
    (hX : ∀ n, Measurable (X n)) (hZ : ∀ n, Measurable (Z n))
    (brown' : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure C(Icc (0 : ℝ) T', E))
    (brown : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure C(Icc (0 : ℝ) T, E))
    (Vt : Matrix (Fin d) (Fin d) ℝ)
    (hlim : Tendsto (fun n => lawOf P (hX n)) atTop (𝓝 (brown' Vt)))
    (hclock : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => P {ω | δ ≤ dist (Z n ω) (clockLimit T T' θ hθ hT hTT)}) atTop (𝓝 0))
    (hY : ∀ n, Measurable (Y n))
    (hstep : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => P {ω | δ ≤ dist (Y n ω) (pathComp T T' (Z n ω, X n ω))}) atTop (𝓝 0))
    (hscale : (brown' Vt).map
        (continuous_timeChange (E := E) T T' θ hθ hT hTT).measurable.aemeasurable =
      brown ((θ⁻¹ : ℝ) • Vt)) :
    Tendsto (fun n => lawOf P (hY n)) atTop (𝓝 (brown ((θ⁻¹ : ℝ) • Vt))) := by
  have hΦ := continuous_comp_paths (E := E) T T'
  have h1 := time_change_limit P X Z hX hZ (clockLimit T T' θ hθ hT hTT) (brown' Vt) hlim hclock
    (pathComp T T') hΦ
  have hc : Continuous fun x : C(Icc (0 : ℝ) T', E) => (clockLimit T T' θ hθ hT hTT, x) :=
    continuous_const.prodMk continuous_id
  have hlimit : ((brown' Vt).map hc.measurable.aemeasurable).map hΦ.measurable.aemeasurable =
      brown ((θ⁻¹ : ℝ) • Vt) := by
    rw [← hscale]
    apply Subtype.ext
    exact Measure.map_map hΦ.measurable hc.measurable
  rw [hlimit] at h1
  exact converging_together P (fun n ω => pathComp T T' (Z n ω, X n ω)) Y
    (fun n => hΦ.measurable.comp ((hZ n).prodMk (hX n))) hY _ h1
    (fun δ hδ => by
      refine (hstep δ hδ).congr' (Eventually.of_forall fun n => ?_)
      congr 1
      ext ω
      simp only [Set.mem_setOf_eq]
      rw [dist_comm])

end Export

/-! ## 6. The covariance -/

/-- `Σ_jump = Σ_tick / θ` is positive definite when `Σ_tick` is and `θ > 0`. -/
theorem jump_covariance_posdef {ι : Type*} [Fintype ι] (Vt : Matrix ι ι ℝ) (hV : Vt.PosDef)
    (θ : ℝ) (hθ : 0 < θ) : ((θ⁻¹ : ℝ) • Vt).PosDef := by
  refine ⟨?_, fun x hx => ?_⟩
  · change Matrix.conjTranspose ((θ⁻¹ : ℝ) • Vt) = (θ⁻¹ : ℝ) • Vt
    rw [Matrix.conjTranspose_smul, star_trivial, hV.isHermitian.eq]
  · simp only [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.2 hθ) (hV.2 x hx)

#print axioms ORRW.JumpClockTimeChange.interp_eval
#print axioms ORRW.JumpClockTimeChange.interp_comp_close
#print axioms ORRW.JumpClockTimeChange.interp_clock_close
#print axioms ORRW.JumpClockTimeChange.converging_together
#print axioms ORRW.JumpClockTimeChange.joint_convergence
#print axioms ORRW.JumpClockTimeChange.time_change_limit
#print axioms ORRW.JumpClockTimeChange.continuous_comp_paths
#print axioms ORRW.JumpClockTimeChange.comp_dist_le
#print axioms ORRW.JumpClockTimeChange.clock_dist_tendsto
#print axioms ORRW.JumpClockTimeChange.jump_functional_limit
#print axioms ORRW.JumpClockTimeChange.jump_covariance_posdef

end ORRW.JumpClockTimeChange
