import LevyPath

/-!
# The noise space and almost-sure goodness

The driving probability space is `Om K := Fin K × (ℕ × ℕ) → ℝ` with the infinite product of standard
Gaussians `Pm K` (a `Type 0`).  Gaussian tails plus Borel–Cantelli show that every noise row is `Good`
almost surely.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical NNReal ENNReal

namespace ORRW.Theorem11.Coupling.Levy

abbrev Om (K : ℕ) : Type := Fin K × (ℕ × ℕ) → ℝ

/-- The driving probability measure. -/
noncomputable def Pm (K : ℕ) : Measure (Om K) :=
  Measure.infinitePi (fun _ : Fin K × (ℕ × ℕ) => gaussianReal 0 1)

instance (K : ℕ) : IsProbabilityMeasure (Pm K) := by
  unfold Pm
  infer_instance

/-- The noise row `a`. -/
def row {K : ℕ} (ω : Om K) (a : Fin K) : ℕ × ℕ → ℝ := fun p => ω (a, p)

lemma noise_marginal (K : ℕ) (l : Fin K × (ℕ × ℕ)) :
    (Pm K).map (fun ω => ω l) = gaussianReal 0 1 := by
  ext T hT
  rw [Measure.map_apply (measurable_pi_apply l) hT]
  have h : (fun ω : Om K => ω l) ⁻¹' T = Set.pi {l} (fun _ => T) := by
    ext ω
    simp
  rw [h]
  unfold Pm
  simpa using (Measure.infinitePi_pi (μ := fun _ : Fin K × (ℕ × ℕ) => gaussianReal 0 1)
    (s := {l}) (t := fun _ => T) (fun _ _ => hT))

lemma gaussian_mgf (t : ℝ) : mgf (id : ℝ → ℝ) (gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) := by
  have h := mgf_gaussianReal (p := gaussianReal 0 1) (X := (id : ℝ → ℝ)) (μ := 0) (v := 1)
    (Measure.map_id) t
  simpa using h

lemma gaussian_exp_integrable (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 1) := by
  apply Integrable.of_integral_ne_zero
  intro h0
  have h1 : mgf (id : ℝ → ℝ) (gaussianReal 0 1) t = 0 := h0
  rw [gaussian_mgf] at h1
  exact (Real.exp_pos _).ne' h1

lemma gaussian_tail (c : ℝ) (hc : 0 ≤ c) :
    gaussianReal 0 1 {x : ℝ | c < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(c ^ 2) / 2)) := by
  have hup : (gaussianReal 0 1).real {x : ℝ | c ≤ x} ≤ Real.exp (-(c ^ 2) / 2) := by
    have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := (id : ℝ → ℝ)) (t := c) c hc
      (gaussian_exp_integrable c)
    rw [gaussian_mgf, ← Real.exp_add] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    ring
  have hlo : (gaussianReal 0 1).real {x : ℝ | x ≤ -c} ≤ Real.exp (-(c ^ 2) / 2) := by
    have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := (id : ℝ → ℝ)) (t := -c) (-c)
      (by linarith) (gaussian_exp_integrable (-c))
    rw [gaussian_mgf, ← Real.exp_add] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    ring
  have h1 : gaussianReal 0 1 {x : ℝ | c ≤ x} ≤ ENNReal.ofReal (Real.exp (-(c ^ 2) / 2)) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hup
  have h2 : gaussianReal 0 1 {x : ℝ | x ≤ -c} ≤ ENNReal.ofReal (Real.exp (-(c ^ 2) / 2)) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hlo
  have hsub : {x : ℝ | c < |x|} ⊆ {x : ℝ | c ≤ x} ∪ {x : ℝ | x ≤ -c} := by
    intro x hx
    change c < |x| at hx
    change c ≤ x ∨ x ≤ -c
    rcases lt_abs.1 hx with h | h
    · exact Or.inl h.le
    · exact Or.inr (by linarith)
  calc gaussianReal 0 1 {x : ℝ | c < |x|}
      ≤ gaussianReal 0 1 ({x : ℝ | c ≤ x} ∪ {x : ℝ | x ≤ -c}) := measure_mono hsub
    _ ≤ gaussianReal 0 1 {x : ℝ | c ≤ x} + gaussianReal 0 1 {x : ℝ | x ≤ -c} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(c ^ 2) / 2)) + ENNReal.ofReal (Real.exp (-(c ^ 2) / 2)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-(c ^ 2) / 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

lemma two_exp_neg_one_lt : 2 * Real.exp (-1) < 1 := by
  have hpos := Real.exp_pos 1
  have h1 : (Real.exp 1)⁻¹ * 2 < (Real.exp 1)⁻¹ * Real.exp 1 :=
    mul_lt_mul_of_pos_left (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) (inv_pos.2 hpos)
  rw [inv_mul_cancel₀ hpos.ne'] at h1
  rw [Real.exp_neg]
  linarith

lemma tail_term_bound (m : ℕ) :
    (2 : ℝ) ^ m * (2 * Real.exp (-(((m : ℝ) + 2) ^ 2) / 2)) ≤
      2 * (2 * Real.exp (-1)) ^ m := by
  have h1 : Real.exp (-(((m : ℝ) + 2) ^ 2) / 2) ≤ Real.exp (-1) ^ m := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (m : ℝ)]
  calc (2 : ℝ) ^ m * (2 * Real.exp (-(((m : ℝ) + 2) ^ 2) / 2))
      ≤ (2 : ℝ) ^ m * (2 * Real.exp (-1) ^ m) := by gcongr
    _ = 2 * (2 * Real.exp (-1)) ^ m := by rw [mul_pow]; ring

/-- For each row `a` and each `N`, almost surely the noise is eventually below the level `m+2`. -/
lemma row_eventually (K : ℕ) (a : Fin K) (N : ℕ) :
    ∀ᵐ ω ∂(Pm K), ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ q, q < N * 2 ^ m →
      |ω (a, (m + 1, q))| ≤ (m : ℝ) + 2 := by
  set E : ℕ → Set (Om K) := fun m =>
    ⋃ q ∈ Finset.range (N * 2 ^ m), {ω : Om K | ((m : ℝ) + 2) < |ω (a, (m + 1, q))|} with hE
  have hmeasT : ∀ (c : ℝ) (l : Fin K × (ℕ × ℕ)), MeasurableSet {ω : Om K | c < |ω l|} :=
    fun c l => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_pi_apply l))
  have hP : ∀ (c : ℝ) (l : Fin K × (ℕ × ℕ)), 0 ≤ c →
      Pm K {ω : Om K | c < |ω l|} ≤ ENNReal.ofReal (2 * Real.exp (-(c ^ 2) / 2)) := by
    intro c l hc
    have h := gaussian_tail c hc
    have hmT : MeasurableSet {x : ℝ | c < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have : Pm K {ω : Om K | c < |ω l|} = gaussianReal 0 1 {x : ℝ | c < |x|} := by
      rw [← noise_marginal K l, Measure.map_apply (measurable_pi_apply l) hmT]
      rfl
    rw [this]
    exact h
  have hEm : ∀ m, Pm K (E m) ≤ ENNReal.ofReal (2 * (N : ℝ) * (2 * Real.exp (-1)) ^ m) := by
    intro m
    have hc : (0 : ℝ) ≤ (m : ℝ) + 2 := by positivity
    calc Pm K (E m)
        ≤ ∑ q ∈ Finset.range (N * 2 ^ m),
            Pm K {ω : Om K | ((m : ℝ) + 2) < |ω (a, (m + 1, q))|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ q ∈ Finset.range (N * 2 ^ m),
            ENNReal.ofReal (2 * Real.exp (-(((m : ℝ) + 2) ^ 2) / 2)) :=
          Finset.sum_le_sum (fun q _ => hP _ _ hc)
      _ = ENNReal.ofReal (((N * 2 ^ m : ℕ) : ℝ) * (2 * Real.exp (-(((m : ℝ) + 2) ^ 2) / 2))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2 * (N : ℝ) * (2 * Real.exp (-1)) ^ m) := by
          apply ENNReal.ofReal_le_ofReal
          have := tail_term_bound m
          have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          push_cast
          calc (N : ℝ) * 2 ^ m * (2 * Real.exp (-(((m : ℝ) + 2) ^ 2) / 2))
              = N * ((2 : ℝ) ^ m * (2 * Real.exp (-(((m : ℝ) + 2) ^ 2) / 2))) := by ring
            _ ≤ N * (2 * (2 * Real.exp (-1)) ^ m) := by gcongr
            _ = 2 * (N : ℝ) * (2 * Real.exp (-1)) ^ m := by ring
  have hr0 : 0 ≤ 2 * Real.exp (-1) := by positivity
  have hsum : Summable (fun m : ℕ => 2 * (N : ℝ) * (2 * Real.exp (-1)) ^ m) :=
    (summable_geometric_of_lt_one hr0 two_exp_neg_one_lt).mul_left _
  have hfin : (∑' m, Pm K (E m)) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hEm) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_not_mem hfin] with ω hω
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.1 hω
  refine ⟨m0, fun m hm q hq => ?_⟩
  have h1 := hm0 m hm
  by_contra hcon
  apply h1
  simp only [hE, Set.mem_iUnion]
  exact ⟨q, Finset.mem_range.2 hq, not_le.1 hcon⟩

/-- Almost surely every noise row is good. -/
theorem noise_good (K : ℕ) : ∀ᵐ ω ∂(Pm K), ∀ a : Fin K, Good (row ω a) := by
  rw [ae_all_iff]
  intro a
  have h : ∀ᵐ ω ∂(Pm K), ∀ N : ℕ, ∃ R : ℕ, ∀ m q : ℕ, q < N * 2 ^ m →
      |ω (a, (m + 1, q))| ≤ (R : ℝ) * ((m : ℝ) + 2) := by
    rw [ae_all_iff]
    intro N
    filter_upwards [row_eventually K a N] with ω hω
    exact good_of_eventually (row ω a) N hω
  filter_upwards [h] with ω hω
  exact hω

#print axioms noise_good
end ORRW.Theorem11.Coupling.Levy
