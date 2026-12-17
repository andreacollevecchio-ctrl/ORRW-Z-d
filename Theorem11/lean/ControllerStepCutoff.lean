/-
  Checked with Lean 4.19.0 and the pinned mathlib. Build after
  `lean/PeriodicMarkedGreenFromChild.lean`.

  Task 54 (partial).  Two things are proved here, both without any probability estimate:

  1. `window_budget_threshold`: the scale threshold `max 2 (Cv+2) ≤ R` that `window_budget`
     / `parent_budget` need is met by every integer scale `R ≥ ⌈Cv⌉₊ + 2`.
     So `R0` can be taken after `Cv`, with no dependence on `C`, `W`, `a`.

  2. `periodic_marked_green_of_child_step_near`: the controller step of
     `periodic_marked_green_of_child_step` needs to hold only for `a` close to one, with a
     cutoff `a₁ < 1` that may depend on the coordinate change `W` and on the Green constant `C`
     (both are chosen before the cutoff in the checked consumer).  This is the quantifier order
     of the manuscript's "Uniform choice of reinforcement", where `1 - a` is bounded above by
     `min {c R_*^{-16}, n_*^{-201}, j_*^{-202}}` after `C` has been fixed.
-/
import PeriodicMarkedGreenFromChild

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock ORRW.ControllerWindowPredicates

/-- Scale threshold of the ordinary-window budget, chosen after `Cv` only. -/
theorem window_budget_threshold (Cv : ℝ) :
    ∃ R0 : ℕ, ∀ R : ℕ, R0 ≤ R → max 2 (Cv+2) ≤ (R:ℝ) := by
  refine ⟨⌈Cv⌉₊+2, fun R hR => ?_⟩
  have h1 : (⌈Cv⌉₊ : ℝ) + 2 ≤ (R:ℝ) := by exact_mod_cast hR
  have h2 : Cv ≤ (⌈Cv⌉₊ : ℝ) := Nat.le_ceil Cv
  have h0 : (0:ℝ) ≤ (⌈Cv⌉₊ : ℝ) := Nat.cast_nonneg _
  exact max_le (by linarith) (by linarith)

/-- The controller step is needed only for `a` near one.  The cutoff `a₁ < 1` may depend on the
coordinate change `W` and on the Green constant `C`. -/
theorem periodic_marked_green_of_child_step_near {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table) (lat : LatticeTable Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j)
    (A Cv Kc : ℝ) (hA : 153600 ≤ A) (hAC : A ≤ Cv) (hKc : 0 ≤ Kc) (R0 : ℕ)
    (near : ∀ (W : Matrix (Fin d) (Fin d) ℝ), IsUnit W.det → ∀ C : ℝ, 0 < C →
      ∃ a₁ : ℝ≥0∞, a₁ < 1 ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        ∀ R ≥ R0,
          (∀ r ≥ R0, r < R → ChildData S a ha Cv (Pstar d) Kc r) →
          (∀ m ≤ 4*R^2, SpliceStage S ν m ∧ GreenBound S a ha C m) →
          ChildData S a ha Cv (Pstar d) Kc R) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (b₀ : ℕ), ∀ b ≥ b₀,
    ∃ (C Kgreen : ℝ) (a₀ : ℝ≥0∞), 0 < C ∧ 0 < Kgreen ∧ 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        let μ := Measure.infinitePi (fun _ : ℕ => ν)
        (∀ n, SpliceStage S ν n ∧ GreenBound S a ha C n ∧ GreenBound Γ.table a ha Kgreen n) ∧
        (∀ (v : Cell d × I) (H : Marks (Cell d) I) x,
          (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
            ENNReal.ofReal ((a.toReal^H.card)⁻¹*Kgreen/(1+‖x-v.1‖)^2)) ∧
        ∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite := by
  obtain ⟨W,inv,B,assemble⟩ := periodic_marked_green_of_child_step Γ G hd connected lat undirected
    A Cv Kc hA hAC hKc R0
  refine ⟨W,inv,B,?_⟩
  intro b hb
  obtain ⟨C,K,c,hC,hK,half,lt,close⟩ := assemble b hb
  obtain ⟨a₁,lt₁,go⟩ := near W inv C hC
  refine ⟨C,K,max c a₁,hC,hK,half.trans (le_max_left ..),max_lt lt lt₁,?_⟩
  intro a ha weak S ν μ
  exact close a ha ((le_max_left ..).trans weak) (go a ha ((le_max_right ..).trans weak))

#print axioms window_budget_threshold
#print axioms periodic_marked_green_of_child_step_near
end ORRW.Theorem11.Coupling
