import BrownianTaylorStep

/-!
# Task 51: the stopped radial identity `E h(x + B_{τ∧N}) = h(x)`

Direct dyadic proof (no Itô formula, no generator theorem).

Fix `f` smooth, compactly supported, equal to `h = ‖·‖^(2-d)` on `{a/2 ≤ ‖y‖ ≤ 2b}`, harmonic on the open
annulus (`exists_harmonicCutoff`).  For the mesh `T_k = k/(n+1)` and `K = N(n+1)` put

  `X_n = f(x) + Σ_{k<K} 1_{survive T_k} · (f(x + B_{T_{k+1}}) - f(x + B_{T_k}))`.

* `E X_n → f(x)`: each summand has expectation at most `(K'/6) · vectorNormalMoment d 3 · (n+1)^(-3/2)`
  in absolute value (`step_bound`, which uses independence of the past `pathAlg B T_k` from the next
  increment and the Gaussian covariance), so `|E X_n - f x| ≤ C N (n+1)^(-1/2)`.
* a.e. `X_n = f(x + B_{T_κ})` with `κ = min (N(n+1)) ⌈τ(n+1)⌉₊` (`telescope_survive`, `mem_survive_iff`;
  this is `τ∧N` rounded up to the mesh), and `min τ N ≤ T_κ ≤ min τ N + 1/(n+1)`.  By path continuity
  `X_n → f(x + B_{τ∧N}) = h(x + B_{τ∧N})` a.e. (`exit_ae` gives a.e. exit; `path_facts` places the
  stopped point in `[a,b]`), and `|X_n| ≤ sup |f|`.  Bounded convergence finishes.

Exports `stoppedRadialIdentity` : `StoppedRadialIdentity d Ω` for `3 ≤ d` (so in particular `4 ≤ d`),
every measurable space `Ω`.  
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical BigOperators NNReal InnerProductSpace ContDiff


namespace ORRW.Theorem11.Coupling
attribute [local instance] thirdDerivativeNorm
open PathMaximum

/-! ## 1. The mesh and the telescoping sum -/

/-- The mesh `k/(n+1)`. -/
noncomputable def mesh (n k : ℕ) : ℝ := (k : ℝ) / ((n : ℝ) + 1)

theorem mesh_nonneg (n k : ℕ) : 0 ≤ mesh n k := by
  unfold mesh
  positivity

theorem mesh_succ_sub (n k : ℕ) : mesh n (k + 1) - mesh n k = 1 / ((n : ℝ) + 1) := by
  unfold mesh
  push_cast
  ring

theorem mesh_le_succ (n k : ℕ) : mesh n k ≤ mesh n (k + 1) := by
  have h := mesh_succ_sub n k
  have h' : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem mesh_lt_iff (n k : ℕ) {τ : ℝ} : mesh n k < τ ↔ k < ⌈τ * ((n : ℝ) + 1)⌉₊ := by
  rw [Nat.lt_ceil]
  unfold mesh
  rw [div_lt_iff₀ (by positivity)]

theorem telescope_survive (T : ℕ → ℝ) (g : ℝ → ℝ) (τ : ℝ) (c : ℕ)
    (hc : ∀ k, T k < τ ↔ k < c) (K : ℕ) :
    ∑ k ∈ Finset.range K, (if T k < τ then (1 : ℝ) else 0) * (g (T (k + 1)) - g (T k)) =
      g (T (min K c)) - g (T 0) := by
  have h1 : ∑ k ∈ Finset.range K, (if T k < τ then (1 : ℝ) else 0) * (g (T (k + 1)) - g (T k)) =
      ∑ k ∈ Finset.range K, (if k < c then (g (T (k + 1)) - g (T k)) else 0) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h : T k < τ
    · have h' : k < c := (hc k).1 h
      rw [if_pos h, if_pos h', one_mul]
    · have h' : ¬ k < c := fun h'' => h ((hc k).2 h'')
      rw [if_neg h, if_neg h', zero_mul]
  rw [h1, ← Finset.sum_filter]
  have h2 : (Finset.range K).filter (fun k => k < c) = Finset.range (min K c) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  rw [h2]
  exact Finset.sum_range_sub (fun k => g (T k)) (min K c)

theorem mesh_min_bounds (n N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    min τ (N : ℝ) ≤ mesh n (min (N * (n + 1)) ⌈τ * ((n : ℝ) + 1)⌉₊) ∧
      mesh n (min (N * (n + 1)) ⌈τ * ((n : ℝ) + 1)⌉₊) ≤ min τ (N : ℝ) + 1 / ((n : ℝ) + 1) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hK : ((N * (n + 1) : ℕ) : ℝ) = (N : ℝ) * ((n : ℝ) + 1) := by push_cast; ring
  by_cases hc : ⌈τ * ((n : ℝ) + 1)⌉₊ ≤ N * (n + 1)
  · rw [min_eq_right hc]
    have h1 : τ * ((n : ℝ) + 1) ≤ (⌈τ * ((n : ℝ) + 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈τ * ((n : ℝ) + 1)⌉₊ : ℝ) < τ * ((n : ℝ) + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (⌈τ * ((n : ℝ) + 1)⌉₊ : ℝ) ≤ (N : ℝ) * ((n : ℝ) + 1) := by
      rw [← hK]
      exact Nat.cast_le.2 hc
    have h4 : τ ≤ N := le_of_mul_le_mul_right (h1.trans h3) hp
    rw [min_eq_left h4]
    unfold mesh
    refine ⟨(le_div_iff₀ hp).2 h1, ?_⟩
    rw [div_le_iff₀ hp, add_mul, one_div, inv_mul_cancel₀ hp.ne']
    exact h2.le
  · have hlt : N * (n + 1) < ⌈τ * ((n : ℝ) + 1)⌉₊ := not_le.1 hc
    rw [min_eq_left hlt.le]
    have hm : mesh n (N * (n + 1)) = (N : ℝ) := by
      unfold mesh
      rw [hK, mul_div_assoc, div_self hp.ne', mul_one]
    have h5 : (N : ℝ) < τ := by
      by_contra hle
      push_neg at hle
      apply hc
      rw [Nat.ceil_le, hK]
      exact mul_le_mul_of_nonneg_right hle hp.le
    rw [min_eq_right h5.le, hm]
    have h6 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨le_rfl, by linarith⟩

theorem sqrt_cube_mul (n : ℕ) :
    ((n : ℝ) + 1) * Real.sqrt (1 / ((n : ℝ) + 1)) ^ 3 = Real.sqrt (1 / ((n : ℝ) + 1)) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : Real.sqrt (1 / ((n : ℝ) + 1)) ^ 2 = 1 / ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
  calc ((n : ℝ) + 1) * Real.sqrt (1 / ((n : ℝ) + 1)) ^ 3
      = (((n : ℝ) + 1) * Real.sqrt (1 / ((n : ℝ) + 1)) ^ 2) * Real.sqrt (1 / ((n : ℝ) + 1)) := by
        ring
    _ = Real.sqrt (1 / ((n : ℝ) + 1)) := by rw [h2, mul_one_div_cancel hp.ne', one_mul]

theorem tendsto_sqrt_inv :
    Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Function.comp_def, Real.sqrt_zero] using h

/-! ## 2. Deterministic path facts -/

theorem indS_eq_ite {Ω : Type*} {d : ℕ} {B : ℝ → Ω → Cell d} {x : Cell d} {a b : ℝ} {sample : Ω}
    (zero : ∀ sample, B 0 sample = 0) (cts : ∀ sample, Continuous (fun t => B t sample)) (hax : a < ‖x‖)
    (hxb : ‖x‖ < b) (hne : (exitSet B x a b sample).Nonempty) {u : ℝ} :
    indS B x a b u sample = if u < exitTime B x a b sample then 1 else 0 := by
  unfold indS
  by_cases h : sample ∈ survive B x a b u
  · rw [if_pos h, if_pos ((mem_survive_iff zero cts hax hxb hne).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((mem_survive_iff zero cts hax hxb hne).2 h'))]

theorem stopped_in_annulus {Ω : Type*} {d : ℕ} {B : ℝ → Ω → Cell d} {x : Cell d} {a b : ℝ}
    {sample : Ω} (zero : ∀ sample, B 0 sample = 0) (cts : ∀ sample, Continuous (fun t => B t sample)) (hax : a < ‖x‖)
    (hxb : ‖x‖ < b) (hne : (exitSet B x a b sample).Nonempty) (N : ℝ) (hN : 0 ≤ N) :
    a ≤ ‖x + B (min (exitTime B x a b sample) N) sample‖ ∧ ‖x + B (min (exitTime B x a b sample) N) sample‖ ≤ b := by
  have hab : a < b := hax.trans hxb
  obtain ⟨hτ, _, hbefore, hbd⟩ := path_facts B x sample (cts sample) (zero sample) hax hxb hne
  have hm0 : 0 ≤ min (exitTime B x a b sample) N := le_min hτ.le hN
  have hmle : min (exitTime B x a b sample) N ≤ exitTime B x a b sample := min_le_left _ _
  rcases hmle.eq_or_lt with h | h
  · rw [h]
    rcases hbd with h' | h' <;> constructor <;> linarith
  · have hin := hbefore _ hm0 h
    exact ⟨hin.1.le, hin.2.le⟩

/-! ## 3. The identity -/

theorem stopped_identity_of_bm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 3 ≤ d)
    (P : Measure Ω) [IsProbabilityMeasure P] {B : ℝ → Ω → Cell d} (hB : IsBM P B) {x : Cell d}
    {a b : ℝ} (ha : 0 < a) (hax : a < ‖x‖) (hxb : ‖x‖ < b) (N : ℕ) :
    ∫ sample, hrad d (x + B (min (exitTime B x a b sample) N) sample) ∂P = hrad d x := by
  have hab : a < b := hax.trans hxb
  have hb : 0 < b := ha.trans hab
  obtain ⟨f, hf, _, hfeq, _, hlapf, K, _, hK0, hK1, hK2, hK3⟩ := exists_harmonicCutoff d hd ha hab
  have hlap : ∀ y : Cell d, a < ‖y‖ → ‖y‖ < b → lapl f y = 0 :=
    fun y h1 h2 => hlapf y (by linarith) (by linarith)
  have hfx : f x = hrad d x := hfeq x (by linarith) (by linarith)
  have cf : Continuous f := hf.continuous
  have nonneg : ∀ sample, 0 ≤ exitTime B x a b sample := fun sample => Real.sInf_nonneg fun t ht => ht.1
  have exitAE : ∀ᵐ sample ∂P, (exitSet B x a b sample).Nonempty :=
    ae_iff.2 (exit_ae (by omega) P B hB.meas hB.ind hB.inc x a b)
  obtain ⟨X, hX⟩ : ∃ X : ℕ → Ω → ℝ, ∀ n sample, X n sample = f x + ∑ k ∈ Finset.range (N * (n + 1)),
      indS B x a b (mesh n k) sample * (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample)) :=
    ⟨fun n sample => f x + ∑ k ∈ Finset.range (N * (n + 1)),
      indS B x a b (mesh n k) sample * (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample)),
      fun _ _ => rfl⟩
  -- the summands
  have hterm_meas : ∀ n k, Measurable (fun sample => indS B x a b (mesh n k) sample *
      (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample))) := fun n k =>
    (measurable_indS (measurableSet_survive_ambient x a b hB.meas hB.cts (mesh_nonneg n k))).mul
      ((cf.measurable.comp (measurable_const.add (hB.meas _))).sub
        (cf.measurable.comp (measurable_const.add (hB.meas _))))
  have hterm_int : ∀ n k, Integrable (fun sample => indS B x a b (mesh n k) sample *
      (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample))) P := fun n k =>
    integrable_of_bdd (hterm_meas n k).aestronglyMeasurable (C := K + K) (fun sample =>
      indS_mul_le B x a b _ sample ((norm_sub_le _ _).trans (add_le_add (hK0 _) (hK0 _))))
  -- expectation of `X n`
  have hEX : ∀ n, ∫ sample, X n sample ∂P = f x + ∑ k ∈ Finset.range (N * (n + 1)),
      ∫ sample, indS B x a b (mesh n k) sample *
        (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample)) ∂P := by
    intro n
    have e : X n = fun sample => f x + ∑ k ∈ Finset.range (N * (n + 1)),
        indS B x a b (mesh n k) sample * (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample)) :=
      funext (hX n)
    rw [e, integral_add (integrable_const _) (integrable_finset_sum _ (fun k _ => hterm_int n k)),
      integral_finset_sum _ (fun k _ => hterm_int n k)]
    simp
  have hE : ∀ n : ℕ, |∫ sample, X n sample ∂P - f x| ≤
      (N * ((n : ℝ) + 1)) * (K / 6 * (vectorNormalMoment d 3 * Real.sqrt (1 / ((n : ℝ) + 1)) ^ 3)) := by
    intro n
    have e : ∫ sample, X n sample ∂P - f x = ∑ k ∈ Finset.range (N * (n + 1)),
        ∫ sample, indS B x a b (mesh n k) sample *
          (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample)) ∂P := by
      rw [hEX n]
      ring
    rw [e]
    calc |∑ k ∈ Finset.range (N * (n + 1)), ∫ sample, indS B x a b (mesh n k) sample *
          (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample)) ∂P|
        ≤ ∑ k ∈ Finset.range (N * (n + 1)), |∫ sample, indS B x a b (mesh n k) sample *
          (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample)) ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (N * (n + 1)),
          (K / 6 * (vectorNormalMoment d 3 * Real.sqrt (1 / ((n : ℝ) + 1)) ^ 3)) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have h := step_bound P hB hf hK0 hK1 hK2 hK3 (x := x) hlap (mesh_nonneg n k)
            (mesh_le_succ n k)
          rw [mesh_succ_sub] at h
          exact h
      _ = (N * ((n : ℝ) + 1)) *
          (K / 6 * (vectorNormalMoment d 3 * Real.sqrt (1 / ((n : ℝ) + 1)) ^ 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
  have hE2 : ∀ n : ℕ, |∫ sample, X n sample ∂P - f x| ≤
      (N * (K / 6 * vectorNormalMoment d 3)) * Real.sqrt (1 / ((n : ℝ) + 1)) := by
    intro n
    refine (hE n).trans (le_of_eq ?_)
    calc (N * ((n : ℝ) + 1)) *
          (K / 6 * (vectorNormalMoment d 3 * Real.sqrt (1 / ((n : ℝ) + 1)) ^ 3))
        = (N * (K / 6 * vectorNormalMoment d 3)) *
            (((n : ℝ) + 1) * Real.sqrt (1 / ((n : ℝ) + 1)) ^ 3) := by ring
      _ = (N * (K / 6 * vectorNormalMoment d 3)) * Real.sqrt (1 / ((n : ℝ) + 1)) := by
          rw [sqrt_cube_mul]
  have hsub : Tendsto (fun n : ℕ => ∫ sample, X n sample ∂P - f x) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n : ℕ =>
      (N * (K / 6 * vectorNormalMoment d 3)) * Real.sqrt (1 / ((n : ℝ) + 1)))
      (fun n => by rw [Real.norm_eq_abs]; exact hE2 n)
      (by simpa using tendsto_sqrt_inv.const_mul (N * (K / 6 * vectorNormalMoment d 3)))
  have hlimE : Tendsto (fun n : ℕ => ∫ sample, X n sample ∂P) atTop (𝓝 (f x)) :=
    tendsto_sub_nhds_zero_iff.1 hsub
  -- the pointwise form of `X n`
  have hXform : ∀ n sample, (exitSet B x a b sample).Nonempty → X n sample =
      f (x + B (mesh n (min (N * (n + 1)) ⌈exitTime B x a b sample * ((n : ℝ) + 1)⌉₊)) sample) := by
    intro n sample hne
    have hsum : ∑ k ∈ Finset.range (N * (n + 1)), indS B x a b (mesh n k) sample *
        (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample)) =
        ∑ k ∈ Finset.range (N * (n + 1)), (if mesh n k < exitTime B x a b sample then (1 : ℝ) else 0) *
          (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample)) :=
      Finset.sum_congr rfl (fun k _ => by rw [indS_eq_ite hB.zero hB.cts hax hxb hne])
    have tel := telescope_survive (mesh n) (fun t => f (x + B t sample)) (exitTime B x a b sample)
      ⌈exitTime B x a b sample * ((n : ℝ) + 1)⌉₊ (fun k => mesh_lt_iff n k) (N * (n + 1))
    have e0 : mesh n 0 = 0 := by simp [mesh]
    rw [hX n sample, hsum, tel]
    simp only [e0, hB.zero sample, add_zero]
    ring
  -- pointwise limit
  have hlim : ∀ᵐ sample ∂P, Tendsto (fun n => X n sample) atTop
      (𝓝 (hrad d (x + B (min (exitTime B x a b sample) N) sample))) := by
    filter_upwards [exitAE] with sample hne
    have hτ := nonneg sample
    have hup : Tendsto (fun n : ℕ => min (exitTime B x a b sample) (N : ℝ) + 1 / ((n : ℝ) + 1))
        atTop (𝓝 (min (exitTime B x a b sample) (N : ℝ))) := by
      have hc0 : Tendsto (fun _ : ℕ => min (exitTime B x a b sample) (N : ℝ)) atTop
          (𝓝 (min (exitTime B x a b sample) (N : ℝ))) := tendsto_const_nhds
      have h := hc0.add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at h
    have hT : Tendsto (fun n : ℕ => mesh n (min (N * (n + 1))
        ⌈exitTime B x a b sample * ((n : ℝ) + 1)⌉₊)) atTop (𝓝 (min (exitTime B x a b sample) (N : ℝ))) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun n => (mesh_min_bounds n N hτ).1) (fun n => (mesh_min_bounds n N hτ).2)
    have hcont : Tendsto (fun t : ℝ => f (x + B t sample)) (𝓝 (min (exitTime B x a b sample) (N : ℝ)))
        (𝓝 (f (x + B (min (exitTime B x a b sample) (N : ℝ)) sample))) :=
      (cf.comp (continuous_const.add (hB.cts sample))).tendsto _
    have h1 := hcont.comp hT
    have hann := stopped_in_annulus hB.zero hB.cts hax hxb hne (N : ℝ) (Nat.cast_nonneg N)
    have hy := hfeq (x + B (min (exitTime B x a b sample) (N : ℝ)) sample)
      (by linarith [hann.1]) (by linarith [hann.2])
    rw [← hy]
    exact h1.congr (fun n => (hXform n sample hne).symm)
  -- dominated convergence
  have hmeasX : ∀ n, AEStronglyMeasurable (X n) P := fun n => by
    have e : X n = fun sample => f x + ∑ k ∈ Finset.range (N * (n + 1)),
        indS B x a b (mesh n k) sample * (f (x + B (mesh n (k + 1)) sample) - f (x + B (mesh n k) sample)) :=
      funext (hX n)
    rw [e]
    exact (measurable_const.add
      (Finset.measurable_sum _ (fun k _ => hterm_meas n k))).aestronglyMeasurable
  have hdom : ∀ n, ∀ᵐ sample ∂P, ‖X n sample‖ ≤ K := fun n => by
    filter_upwards [exitAE] with sample hne
    rw [hXform n sample hne]
    exact hK0 _
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ => K) hmeasX
    (integrable_const K) hdom hlim
  exact (tendsto_nhds_unique hDCT hlimE).trans hfx

/-! ## 4. Export -/

/-- **Task 51.**  The stopped radial identity for every measurable space and every `d ≥ 3`. -/
theorem stoppedRadialIdentity {d : ℕ} (hd : 3 ≤ d) (Ω : Type*) [MeasurableSpace Ω] :
    StoppedRadialIdentity d Ω := by
  intro P _ B zero cts mb ind inc x a b ha hax hxb N
  exact stopped_identity_of_bm hd P ⟨zero, cts, mb, ind, inc⟩ ha hax hxb N

/-- The case `d ≥ 4` named in the task. -/
theorem stoppedRadialIdentity_of_four_le {d : ℕ} (hd : 4 ≤ d) (Ω : Type*) [MeasurableSpace Ω] :
    StoppedRadialIdentity d Ω :=
  stoppedRadialIdentity (by omega) Ω

/-- The annulus law, for `d ≥ 3` and every measurable space. -/
theorem standardBrownianAnnulusLaw_all {d : ℕ} (hd : 3 ≤ d) (Ω : Type*) [MeasurableSpace Ω] :
    StandardBrownianAnnulusLaw d Ω :=
  standardBrownianAnnulusLaw_of_identity hd Ω (stoppedRadialIdentity hd Ω)

#print axioms telescope_survive
#print axioms mesh_min_bounds
#print axioms stopped_identity_of_bm
#print axioms stoppedRadialIdentity
#print axioms standardBrownianAnnulusLaw_all

end ORRW.Theorem11.Coupling
