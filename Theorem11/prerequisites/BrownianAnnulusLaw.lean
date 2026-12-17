import StoppedAnnulusComparison
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Task 39: `StandardBrownianAnnulusLaw d Ω` for `d ≥ 3`, from `StoppedAnnulusComparison.lean`.

Strategy (all steps proved here except the Itô/Dynkin identity, which is an explicit input):
 * `hrad y = (‖y‖⁻¹)^(d-2) = ‖y‖^(2-d)`; positive and `≤ a^(2-d)` where `‖y‖ ≥ a` (`hrad_le`).
 * `path_facts`: for a continuous path starting inside `(a,b)` that leaves, the exit time
   `τ = inf {t ≥ 0 : ‖x+B_t‖ ≤ a ∨ b ≤ ‖x+B_t‖}` is positive, belongs to the set (closedness), the path is
   strictly inside before `τ`, and `‖x+B_τ‖ ∈ {a,b}` (boundary conventions).
 * `exit_ae`: almost-sure exit.  On `{never leaves}` every unit increment has `‖B_{j+1}-B_j‖ < 2b`, so the
   Gaussian increments `⟨e, B_{j+1}-B_j⟩ ~ N(0,1)` are all `≤ 2b`; independence over `j < K` gives
   probability `≤ q^K`, `q = N(0,1)(-∞,2b] < 1` (the Gaussian charges `(2b,∞)`), hence `0`.
 * `inner_prob`: bounded optional stopping.  With the Dynkin identity at times `τ ∧ N`, dominated
   convergence (`N → ∞`; values in `[0, a^(2-d)]`) gives
   `hrad x = hrad b + (hrad a - hrad b) P(inner first)`, i.e. the annulus formula.
 * `standardBrownianAnnulusLaw_of_dynkin`: the finite-time statement of the existing interface, since the
   event `{∃ t ≤ m, ‖x+B_t‖ ≤ a ∧ ∀ s ≤ t, ‖x+B_s‖ < b}` is contained in `{inner first}`.

## Remaining hypothesis (input)
`DynkinAnnulus d Ω`: for a standard Brownian motion (the same data as in `StandardBrownianAnnulusLaw`) and
`0 < a < ‖x‖ < b`: the event `{inner first}` is measurable; the stopped values
`h(x + B_{τ∧N})` are a.e.-strongly measurable; and `E h(x + B_{τ∧N}) = h(x)` for every `N`.  This is Dynkin's
formula for the function `h(y) = ‖y‖^(2-d)` (smooth and harmonic on a neighbourhood of the closed annulus) at
the bounded stopping times `τ ∧ N`.  The harmonicity of `h` is a
classical computation that is used only through this input.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical BigOperators ENNReal NNReal InnerProductSpace

namespace ORRW.Theorem11.Coupling

open PathMaximum

/-- The radial function `‖y‖^(2-d)`, written with a natural power of the inverse norm. -/
noncomputable def hrad (d : ℕ) (y : Cell d) : ℝ := (‖y‖⁻¹) ^ (d - 2)

/-- Times at which the path `x + B` has left the open annulus. -/
def exitSet {d : ℕ} {Ω : Type*} (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ) (ω : Ω) : Set ℝ :=
  {t | 0 ≤ t ∧ (‖x + B t ω‖ ≤ a ∨ b ≤ ‖x + B t ω‖)}

/-- The exit time. -/
noncomputable def exitTime {d : ℕ} {Ω : Type*} (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ)
    (ω : Ω) : ℝ := sInf (exitSet B x a b ω)

/-- The path reaches the inner sphere before the outer one. -/
def InnerFirst {d : ℕ} {Ω : Type*} (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ) (ω : Ω) : Prop :=
  ∃ t, 0 ≤ t ∧ ‖x + B t ω‖ ≤ a ∧ ∀ s ∈ Icc (0 : ℝ) t, ‖x + B s ω‖ < b

theorem hrad_eq {d : ℕ} {y : Cell d} {r : ℝ} (h : ‖y‖ = r) : hrad d y = (r⁻¹) ^ (d - 2) := by
  rw [hrad, h]

theorem hrad_nonneg {d : ℕ} (y : Cell d) : 0 ≤ hrad d y := by
  unfold hrad; positivity

theorem hrad_le {d : ℕ} {a : ℝ} (ha : 0 < a) {y : Cell d} (hy : a ≤ ‖y‖) :
    hrad d y ≤ (a⁻¹) ^ (d - 2) := by
  unfold hrad
  exact pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) (inv_anti₀ ha hy) _

/-! ### Facts about one path -/

theorem path_facts {d : ℕ} {Ω : Type*} (B : ℝ → Ω → Cell d) (x : Cell d) {a b : ℝ} (ω : Ω)
    (hc : Continuous (fun t => B t ω)) (h0 : B 0 ω = 0) (hax : a < ‖x‖) (hxb : ‖x‖ < b)
    (hne : (exitSet B x a b ω).Nonempty) :
    0 < exitTime B x a b ω ∧ exitTime B x a b ω ∈ exitSet B x a b ω ∧
      (∀ s, 0 ≤ s → s < exitTime B x a b ω → a < ‖x + B s ω‖ ∧ ‖x + B s ω‖ < b) ∧
      (‖x + B (exitTime B x a b ω) ω‖ = a ∨ ‖x + B (exitTime B x a b ω) ω‖ = b) := by
  have hφ : Continuous (fun t => ‖x + B t ω‖) := (continuous_const.add hc).norm
  have hcl : IsClosed (exitSet B x a b ω) := by
    have : exitSet B x a b ω =
        Ici 0 ∩ ({t | ‖x + B t ω‖ ≤ a} ∪ {t | b ≤ ‖x + B t ω‖}) := by
      ext t; simp [exitSet]
    rw [this]
    exact isClosed_Ici.inter ((isClosed_le hφ continuous_const).union
      (isClosed_le continuous_const hφ))
  have hbdd : BddBelow (exitSet B x a b ω) := ⟨0, fun t ht => ht.1⟩
  have hmem := hcl.csInf_mem hne hbdd
  have hmem' : exitTime B x a b ω ∈ exitSet B x a b ω := hmem
  set τ := exitTime B x a b ω with hτ
  have hτ0 : 0 ≤ τ := hmem'.1
  have h00 : (0 : ℝ) ∉ exitSet B x a b ω := by
    intro h
    rcases h.2 with h1 | h1 <;> simp [h0] at h1 <;> linarith
  have hτpos : 0 < τ := by
    rcases hτ0.eq_or_lt with h | h
    · exact absurd (h.symm ▸ hmem') h00
    · exact h
  have hbefore : ∀ s, 0 ≤ s → s < τ → a < ‖x + B s ω‖ ∧ ‖x + B s ω‖ < b := by
    intro s hs0 hsτ
    have hn : s ∉ exitSet B x a b ω := fun h => (not_le.2 hsτ) (csInf_le hbdd h)
    exact ⟨lt_of_not_ge (fun h => hn ⟨hs0, Or.inl h⟩),
      lt_of_not_ge (fun h => hn ⟨hs0, Or.inr h⟩)⟩
  have hcl' : closure (Ico (0 : ℝ) τ) = Icc 0 τ := closure_Ico hτpos.ne
  have hτcl : τ ∈ closure (Ico (0 : ℝ) τ) := by rw [hcl']; exact ⟨hτ0, le_rfl⟩
  have hge : a ≤ ‖x + B τ ω‖ :=
    (closure_minimal (fun s hs => (hbefore s hs.1 hs.2).1.le) (isClosed_le continuous_const hφ))
      hτcl
  have hle : ‖x + B τ ω‖ ≤ b :=
    (closure_minimal (fun s hs => (hbefore s hs.1 hs.2).2.le) (isClosed_le hφ continuous_const))
      hτcl
  refine ⟨hτpos, hmem', hbefore, ?_⟩
  rcases hmem'.2 with h | h
  · left; exact le_antisymm h hge
  · right; exact le_antisymm hle h

theorem innerFirst_iff {d : ℕ} {Ω : Type*} (B : ℝ → Ω → Cell d) (x : Cell d) {a b : ℝ} (ω : Ω)
    (hc : Continuous (fun t => B t ω)) (h0 : B 0 ω = 0) (hax : a < ‖x‖) (hxb : ‖x‖ < b)
    (hab : a < b) (hne : (exitSet B x a b ω).Nonempty) :
    InnerFirst B x a b ω ↔ ‖x + B (exitTime B x a b ω) ω‖ = a := by
  obtain ⟨hτ, hmem, hbefore, hbd⟩ := path_facts B x ω hc h0 hax hxb hne
  have hbdd : BddBelow (exitSet B x a b ω) := ⟨0, fun t ht => ht.1⟩
  constructor
  · rintro ⟨t, ht0, hta, hts⟩
    have htm : t ∈ exitSet B x a b ω := ⟨ht0, Or.inl hta⟩
    have hle := csInf_le hbdd htm
    rcases hbd with h | h
    · exact h
    · exfalso
      have := hts _ ⟨hmem.1, hle⟩
      linarith
  · intro h
    refine ⟨exitTime B x a b ω, hτ.le, h.le, fun s hs => ?_⟩
    rcases hs.2.eq_or_lt with hs' | hs'
    · rw [hs', h]; exact hab
    · exact (hbefore s hs.1 hs').2

/-! ### Almost-sure exit -/

section Exit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem gaussian_Iic_lt_one (c : ℝ) : gaussianReal 0 1 (Iic c) < 1 := by
  have hne : gaussianReal 0 1 (Ioi c) ≠ 0 := by
    intro h
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) h
    simp at this
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hne

/-- **A Brownian path leaves every bounded annulus almost surely.** -/
theorem exit_ae (hd : 1 ≤ d) (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → Cell d)
    (mb : ∀ t, Measurable (B t)) (ind : IndependentIncrements P B)
    (inc : ∀ (u : Cell d) (s t : ℝ), 0 ≤ s → 0 ≤ t → P.map (fun ω => ⟪u, B t ω - B s ω⟫_ℝ) =
      gaussianReal 0 (⟨|t - s|, abs_nonneg _⟩ * ⟨‖u‖ ^ 2, sq_nonneg _⟩))
    (x : Cell d) (a b : ℝ) :
    P {ω | ¬ (exitSet B x a b ω).Nonempty} = 0 := by
  set e : Cell d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) with he
  have hq := gaussian_Iic_lt_one (2 * b)
  have hbound : ∀ K : ℕ, P {ω | ¬ (exitSet B x a b ω).Nonempty} ≤ (gaussianReal 0 1 (Iic (2 * b))) ^ K := by
    intro K
    have hI := ind K (fun j : ℕ => (j : ℝ)) (fun _ _ hij => Nat.cast_le.mpr hij) (by simp)
    have hprod := hI.measure_inter_preimage_eq_mul (Finset.univ : Finset (Fin K))
      (sets := fun _ => {v : Cell d | ⟪e, v⟫_ℝ ≤ 2 * b})
      (fun i _ => measurableSet_le (continuous_const.inner continuous_id).measurable
        measurable_const)
    have hsub : {ω | ¬ (exitSet B x a b ω).Nonempty} ⊆
        ⋂ i ∈ (Finset.univ : Finset (Fin K)),
          (fun z => B (((i.val + 1 : ℕ)) : ℝ) z - B ((i.val : ℕ) : ℝ) z) ⁻¹'
            {v : Cell d | ⟪e, v⟫_ℝ ≤ 2 * b} := by
      intro ω hω
      simp only [mem_iInter, mem_preimage, mem_setOf_eq, Finset.mem_univ, true_implies]
      intro i
      have hin : ∀ t : ℝ, 0 ≤ t → ‖x + B t ω‖ < b := by
        intro t ht
        exact lt_of_not_ge (fun h => hω ⟨t, ht, Or.inr h⟩)
      have h1 := hin (((i.val + 1 : ℕ)) : ℝ) (Nat.cast_nonneg _)
      have h2 := hin ((i.val : ℕ) : ℝ) (Nat.cast_nonneg _)
      have hdiff : ‖B (((i.val + 1 : ℕ)) : ℝ) ω - B ((i.val : ℕ) : ℝ) ω‖ ≤
          ‖x + B (((i.val + 1 : ℕ)) : ℝ) ω‖ + ‖x + B ((i.val : ℕ) : ℝ) ω‖ := by
        calc _ = ‖(x + B (((i.val + 1 : ℕ)) : ℝ) ω) - (x + B ((i.val : ℕ) : ℝ) ω)‖ := by
              congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      have hinner : ⟪e, B (((i.val + 1 : ℕ)) : ℝ) ω - B ((i.val : ℕ) : ℝ) ω⟫_ℝ ≤
          ‖B (((i.val + 1 : ℕ)) : ℝ) ω - B ((i.val : ℕ) : ℝ) ω‖ := by
        refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
        simp [he]
      show ⟪e, B (((i.val + 1 : ℕ)) : ℝ) ω - B ((i.val : ℕ) : ℝ) ω⟫_ℝ ≤ 2 * b
      linarith
    have hfac : ∀ i : Fin K, P ((fun z => B (((i.val + 1 : ℕ)) : ℝ) z - B ((i.val : ℕ) : ℝ) z) ⁻¹'
        {v : Cell d | ⟪e, v⟫_ℝ ≤ 2 * b}) = gaussianReal 0 1 (Iic (2 * b)) := by
      intro i
      have hm : Measurable (fun ω => ⟪e, B (((i.val + 1 : ℕ)) : ℝ) ω - B ((i.val : ℕ) : ℝ) ω⟫_ℝ) :=
        ((continuous_const.inner continuous_id : Continuous (fun v : Cell d => ⟪e, v⟫_ℝ)).measurable).comp ((mb _).sub (mb _))
      have h1 := inc e ((i.val : ℕ) : ℝ) (((i.val + 1 : ℕ)) : ℝ) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)
      have hv : ((⟨|(((i.val + 1 : ℕ)) : ℝ) - ((i.val : ℕ) : ℝ)|, abs_nonneg _⟩ : ℝ≥0) *
          ⟨‖e‖ ^ 2, sq_nonneg _⟩) = 1 := by
        apply NNReal.eq
        simp [he]
      rw [hv] at h1
      have := congrArg (fun μ : Measure ℝ => μ (Iic (2 * b))) h1
      simp only at this
      rw [Measure.map_apply hm measurableSet_Iic] at this
      exact this
    refine (measure_mono hsub).trans (le_of_eq (hprod.trans ?_))
    exact (Finset.prod_congr rfl (fun i _ => hfac i)).trans (by simp)
  have hlim : Tendsto (fun K : ℕ => (gaussianReal 0 1 (Iic (2 * b))) ^ K) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq
  exact le_antisymm (ge_of_tendsto' hlim hbound) bot_le

end Exit

/-! ### The Dynkin input and optional stopping -/

/-- **Input.**  Dynkin's formula for `h(y) = ‖y‖^(2-d)` at the bounded stopping times `τ ∧ N` of the exit
time of an annulus, together with the measurability of the inner-first event and of the stopped values. -/
def DynkinAnnulus (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] : Prop :=
  ∀ (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → Cell d),
    (∀ ω, B 0 ω = 0) → (∀ ω, Continuous (fun t => B t ω)) → (∀ t, Measurable (B t)) →
    IndependentIncrements P B →
    (∀ (u : Cell d) (s t : ℝ), 0 ≤ s → 0 ≤ t → P.map (fun ω => ⟪u, B t ω - B s ω⟫_ℝ) =
      gaussianReal 0 (⟨|t - s|, abs_nonneg _⟩ * ⟨‖u‖ ^ 2, sq_nonneg _⟩)) →
    ∀ (x : Cell d) (a b : ℝ), 0 < a → a < ‖x‖ → ‖x‖ < b →
      MeasurableSet {ω | InnerFirst B x a b ω} ∧
      (∀ N : ℕ, AEStronglyMeasurable
        (fun ω => hrad d (x + B (min (exitTime B x a b ω) N) ω)) P) ∧
      (∀ N : ℕ, ∫ ω, hrad d (x + B (min (exitTime B x a b ω) N) ω) ∂P = hrad d x)

/-- **Bounded optional stopping.**  The probability of reaching the inner sphere first. -/
theorem inner_prob {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → Cell d) (zero : ∀ ω, B 0 ω = 0)
    (cts : ∀ ω, Continuous (fun t => B t ω)) (mb : ∀ t, Measurable (B t))
    (ind : IndependentIncrements P B)
    (inc : ∀ (u : Cell d) (s t : ℝ), 0 ≤ s → 0 ≤ t → P.map (fun ω => ⟪u, B t ω - B s ω⟫_ℝ) =
      gaussianReal 0 (⟨|t - s|, abs_nonneg _⟩ * ⟨‖u‖ ^ 2, sq_nonneg _⟩))
    (x : Cell d) (a b : ℝ) (ha : 0 < a) (hax : a < ‖x‖) (hxb : ‖x‖ < b)
    (hmeas : MeasurableSet {ω | InnerFirst B x a b ω})
    (hstop : ∀ N : ℕ, AEStronglyMeasurable
      (fun ω => hrad d (x + B (min (exitTime B x a b ω) N) ω)) P)
    (hdyn : ∀ N : ℕ, ∫ ω, hrad d (x + B (min (exitTime B x a b ω) N) ω) ∂P = hrad d x) :
    P {ω | InnerFirst B x a b ω} =
      ENNReal.ofReal (((b / ‖x‖) ^ (d - 2) - 1) / ((b / a) ^ (d - 2) - 1)) := by
  have hab : a < b := hax.trans hxb
  have hb0 : 0 < b := ha.trans hab
  have hgood := exit_ae (by omega) P B mb ind inc x a b
  set ha' : ℝ := (a⁻¹) ^ (d - 2) with hha
  set hb' : ℝ := (b⁻¹) ^ (d - 2) with hhb
  let g : Ω → ℝ := fun ω => if InnerFirst B x a b ω then ha' else hb'
  -- pointwise facts on the good set
  have hbound : ∀ N : ℕ, ∀ ω, (exitSet B x a b ω).Nonempty →
      ‖hrad d (x + B (min (exitTime B x a b ω) N) ω)‖ ≤ ha' := by
    intro N ω hne
    obtain ⟨hτ, hmem, hbefore, hbd⟩ := path_facts B x ω (cts ω) (zero ω) hax hxb hne
    have hm0 : 0 ≤ min (exitTime B x a b ω) N := le_min hτ.le (Nat.cast_nonneg _)
    have hmle : min (exitTime B x a b ω) N ≤ exitTime B x a b ω := min_le_left _ _
    have hge : a ≤ ‖x + B (min (exitTime B x a b ω) N) ω‖ := by
      rcases hmle.eq_or_lt with h | h
      · rw [h]; rcases hbd with h' | h' <;> linarith [h']
      · exact (hbefore _ hm0 h).1.le
    rw [Real.norm_of_nonneg (hrad_nonneg _)]
    exact hrad_le ha hge
  have hne_ae : ∀ᵐ ω ∂P, (exitSet B x a b ω).Nonempty := by
    rw [ae_iff]
    exact hgood
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ =>
      hrad d (x + B (min (exitTime B x a b ω) N) ω)) atTop (𝓝 (g ω)) := by
    filter_upwards [hne_ae] with ω hω
    obtain ⟨hτ, hmem, hbefore, hbd⟩ := path_facts B x ω (cts ω) (zero ω) hax hxb hω
    have hval : hrad d (x + B (exitTime B x a b ω) ω) = g ω := by
      by_cases hi : InnerFirst B x a b ω
      · have := (innerFirst_iff B x ω (cts ω) (zero ω) hax hxb hab hω).1 hi
        simp only [g, if_pos hi]
        exact hrad_eq this
      · have hne' : ‖x + B (exitTime B x a b ω) ω‖ ≠ a := fun h =>
          hi ((innerFirst_iff B x ω (cts ω) (zero ω) hax hxb hab hω).2 h)
        have : ‖x + B (exitTime B x a b ω) ω‖ = b := hbd.resolve_left hne'
        simp only [g, if_neg hi]
        exact hrad_eq this
    have hev : ∀ᶠ N : ℕ in atTop, hrad d (x + B (min (exitTime B x a b ω) N) ω) = g ω := by
      filter_upwards [eventually_ge_atTop ⌈exitTime B x a b ω⌉₊] with N hN
      have : exitTime B x a b ω ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
      rw [min_eq_left this]
      exact hval
    exact tendsto_const_nhds.congr' (hev.mono fun N h => h.symm)
  have hDC := tendsto_integral_of_dominated_convergence (fun _ => ha') hstop (integrable_const _)
    (fun N => by
      filter_upwards [hne_ae] with ω hω
      exact hbound N ω hω) hlim
  have hint : ∫ ω, g ω ∂P = hrad d x := by
    have h2 : Tendsto (fun N : ℕ =>
        ∫ ω, hrad d (x + B (min (exitTime B x a b ω) N) ω) ∂P) atTop (𝓝 (hrad d x)) := by
      simp_rw [hdyn]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hDC h2
  have hgform : g = fun ω => hb' + (ha' - hb') *
      Set.indicator {ω | InnerFirst B x a b ω} (fun _ => (1 : ℝ)) ω := by
    funext ω
    by_cases h : InnerFirst B x a b ω
    · rw [show g ω = ha' from if_pos h,
        Set.indicator_of_mem (show ω ∈ {ω | InnerFirst B x a b ω} from h)]
      ring
    · rw [show g ω = hb' from if_neg h,
        Set.indicator_of_not_mem (show ω ∉ {ω | InnerFirst B x a b ω} from h)]
      ring
  have hindint : Integrable (Set.indicator {ω | InnerFirst B x a b ω} (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hmeas
  have hI : ∫ ω, g ω ∂P = hb' + (ha' - hb') * P.real {ω | InnerFirst B x a b ω} := by
    rw [hgform, integral_add (integrable_const _) (hindint.const_mul _), integral_const,
      integral_const_mul, measureReal_univ_eq_one, one_smul]
    congr 2
    exact integral_indicator_one hmeas
  have hlt : hb' < ha' :=
    pow_lt_pow_left₀ (inv_strictAnti₀ ha hab) (inv_nonneg.2 hb0.le) (by omega)
  have hp : P.real {ω | InnerFirst B x a b ω} = (hrad d x - hb') / (ha' - hb') := by
    rw [eq_div_iff (sub_ne_zero.2 hlt.ne')]
    linarith [hI, hint]
  -- the algebra of the annulus formula
  have hbn : b ^ (d - 2) * (b⁻¹) ^ (d - 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hb0.ne', one_pow]
  have e1 : (b / ‖x‖) ^ (d - 2) - 1 = b ^ (d - 2) * (hrad d x - hb') := by
    rw [show hrad d x = (‖x‖⁻¹) ^ (d - 2) from rfl, mul_sub, hhb, hbn, div_eq_mul_inv, mul_pow]
  have e2 : (b / a) ^ (d - 2) - 1 = b ^ (d - 2) * (ha' - hb') := by
    rw [mul_sub, hhb, hha, hbn, div_eq_mul_inv, mul_pow]
  have hbp : b ^ (d - 2) ≠ 0 := pow_ne_zero _ hb0.ne'
  rw [e1, e2, mul_div_mul_left _ _ hbp, ← hp]
  exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm

/-- **The standard Brownian annulus law**, for `d ≥ 3`, from the Dynkin input. -/
theorem standardBrownianAnnulusLaw_of_dynkin {d : ℕ} (hd : 3 ≤ d) (Ω : Type*)
    [MeasurableSpace Ω] (dyn : DynkinAnnulus d Ω) : StandardBrownianAnnulusLaw d Ω := by
  intro P _ B zero cts mb ind inc x a b m ha hax hxb _hm
  obtain ⟨hmeas, hstop, hdyn⟩ := dyn P B zero cts mb ind inc x a b ha hax hxb
  rw [← inner_prob hd P B zero cts mb ind inc x a b ha hax hxb hmeas hstop hdyn]
  refine measure_mono ?_
  rintro ω ⟨t, ht, hta, hts⟩
  exact ⟨t, ht.1, hta, hts⟩

#print axioms ORRW.Theorem11.Coupling.path_facts
#print axioms ORRW.Theorem11.Coupling.exit_ae
#print axioms ORRW.Theorem11.Coupling.inner_prob
#print axioms ORRW.Theorem11.Coupling.standardBrownianAnnulusLaw_of_dynkin

end ORRW.Theorem11.Coupling
