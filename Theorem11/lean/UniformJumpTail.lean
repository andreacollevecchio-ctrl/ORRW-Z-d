import JumpTraceWindows

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.FreshLatticeSymmetry.NN
variable {d : ℕ} [NeZero d]

/-- A splice error bound, uniform in the coordinate and in a whole
interval of reinforcement parameters. -/
def UniformJumpTail (d : ℕ) [NeZero d] (P : (a : ℝ≥0∞) → a≤1 → Prop) : Prop :=
  ∃ (cut : ℝ≥0∞) (H : ℝ), 2⁻¹ ≤ cut ∧ cut < 1 ∧ 0≤H ∧
    ∀ a ha, cut≤a → P a ha → ∀ l : Fin d, DirectJumpTail a ha l 1 H

/-- The former variance-only conclusion remains available from uniform tails. -/
theorem variance_of_uniform_jump_tail {P : (a : ℝ≥0∞) → a≤1 → Prop} (bound : UniformJumpTail d P) :
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ 0≤D ∧
      ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a → P a ha →
      ∃ q : ℝ, 0.9/d ≤ q ∧ q ≤ 1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        ∀ (n : ℕ) (k : Fin d), 1≤n → |variance d a ha n k - n*q| ≤ D*(n:ℝ)^(0.56:ℝ) := by
  obtain ⟨cut,H,half,small,hH,tail⟩ := bound
  obtain ⟨a₁,D,_,h₁,hD,rate⟩ := variance_window_of_directJumpTail (0 : Fin d) 1 H zero_le_one hH
  refine ⟨max cut a₁,D,half.trans (le_max_left ..),max_lt small h₁,hD,?_⟩
  intro a ha low input
  exact rate a ha ((le_max_right ..).trans low) (tail a ha ((le_max_left ..).trans low) input 0)

#print axioms variance_of_uniform_jump_tail
end ORRW.FreshLatticeSymmetry.NN
