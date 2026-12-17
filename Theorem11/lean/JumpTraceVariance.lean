import UniformJumpTail

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical BigOperators
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum
variable {d : ℕ} [NeZero d]

/-- A site estimate for departures and an exceptional-window probability for
the actual genuine-jump path imply the nearest-neighbour variance rate. All
constants and the minimum horizon precede the reinforcement parameter. -/
theorem uniform_tail_of_jump_trace (C B : ℝ) (hC : 0≤C) (hB : 0≤B) (n₀ : ℕ) :
    UniformJumpTail d (fun a ha =>
      (∀ n, n₀ ≤ n → ∃ g : Zd d → ℝ,
        (∀ x, (∑ t ∈ Finset.range n, (law d a ha).real {ω | Wpos d t ω=x}) ≤ g x) ∧
        (law d a ha).real {ω | ¬traceWindows g n (freshH n) (C*Real.log n) (fun t => Wpos d t ω)} ≤ B/(n:ℝ)^2)) := by
  obtain ⟨H,hH,tail⟩ := directJumpTail_of_single_windows (d := d) C B hC hB n₀
  let δ := 0.001/(8*C+1)
  have den : 0 < 8*C+1 := by linarith
  have δp : 0 < δ := div_pos (by norm_num) den
  let cut := max (2⁻¹ : ℝ≥0∞) (ENNReal.ofReal (1-δ))
  have half : (2⁻¹ : ℝ≥0∞) ≤ cut := le_max_left ..
  refine ⟨cut,H,half,max_lt (by norm_num) (ENNReal.ofReal_lt_one.mpr (by linarith)),hH,?_⟩
  intro a ha low supplies l
  have ap : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2⁻¹) (half.trans low)
  have ah : (1/2:ℝ) ≤ a.toReal := by
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ha) (half.trans low)
    simpa [ENNReal.toReal_inv,one_div] using h
  have realLow := (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ha)).mp
    ((le_max_right ..).trans low)
  have sm : (1-a.toReal)*(8*C+1) ≤ 0.001 := (le_div_iff₀ den).mp (by change 1-a.toReal≤δ; linarith)
  have a1 : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  apply tail a ha ah (by nlinarith [sm]) _ l
  intro n hn
  obtain ⟨g,green,win⟩ := supplies n hn
  exact (single_window_bound_of_trace a ha ap n (freshH n) _ g green).trans win

theorem variance_rate_of_jump_trace (C B : ℝ) (hC : 0≤C) (hB : 0≤B) (n₀ : ℕ) :
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ 0≤D ∧
    ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a →
      (∀ n, n₀ ≤ n → ∃ g : Zd d → ℝ,
        (∀ x, (∑ t ∈ Finset.range n, (law d a ha).real {ω | Wpos d t ω=x}) ≤ g x) ∧
        (law d a ha).real {ω | ¬traceWindows g n (freshH n) (C*Real.log n) (fun t => Wpos d t ω)} ≤ B/(n:ℝ)^2) →
      ∃ q : ℝ, 0.9/d ≤ q ∧ q ≤ 1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        ∀ (n : ℕ) (k : Fin d), 1≤n → |variance d a ha n k - n*q| ≤ D*(n:ℝ)^(0.56:ℝ) :=
  variance_of_uniform_jump_tail (uniform_tail_of_jump_trace C B hC hB n₀)

#print axioms uniform_tail_of_jump_trace
#print axioms variance_rate_of_jump_trace
end ORRW.FreshLatticeSymmetry.NN
