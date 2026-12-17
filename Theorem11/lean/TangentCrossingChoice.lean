import TangentRadialBounds
import GateWorkAssembly

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.Theorem11.Occupation
namespace OuterEntrance.Family
variable {d : ℕ}

/-- Sufficient prices for the crossing alone. The visit fraction may be
chosen independently of these inequalities. -/
def CrossingBudget (d : ℕ) (A C c : ℝ) : Prop :=
  1 ≤ A ∧ 14 ≤ C ∧ 0 < c ∧ 2*c+10/A ≤ ihitConst d

theorem CrossingBudget.of_bounds (hd : 4 ≤ d) {A C c : ℝ}
    (hA : 20/ihitConst d ≤ A) (hC : 14 ≤ C) (hc : 0 < c) (bound : c ≤ ihitConst d/4) :
    CrossingBudget d A C c := by
  have hp := ihitConst_pos (by omega : 1 ≤ d)
  have big : 1 ≤ A := le_trans ((le_div_iff₀ hp).mpr
    (by linarith only [ihitConst_le_one d])) hA
  have cost : 10/A ≤ ihitConst d/2 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le big)]
    linarith only [(div_le_iff₀ hp).mp hA]
  exact ⟨big,hC,hc,by linarith only [cost,bound]⟩

/-- Explicit dimension-dependent constants. The schedule uses half
of c₀, so c₀ = 1/50 gives the manuscript reward of R²/100. -/
noncomputable def crossingScalars (d : ℕ) (hd : 4 ≤ d) : TrialScalars where
  c₀ := 1/50
  A₀ := 20/ihitConst d
  H := 20/ihitConst d+5
  C := 14
  c := ihitConst d/4
  c₀pos := by norm_num
  Apos := div_pos (by norm_num) (ihitConst_pos (by omega : 1 ≤ d))
  slack := le_rfl
  Cmin := by norm_num
  cpos := div_pos (ihitConst_pos (by omega : 1 ≤ d)) (by norm_num)
  small := by linarith only [ihitConst_le_one d]

theorem crossingScalars_budget (hd : 4 ≤ d) :
    let s := crossingScalars d hd
    CrossingBudget d s.A₀ s.C s.c := by
  intro s
  exact CrossingBudget.of_bounds hd le_rfl le_rfl s.cpos le_rfl

theorem CrossingBudget.estimates (hd : 4 ≤ d) {A C c : ℝ} (h : CrossingBudget d A C c) :
    ∀ᶠ e : ℕ in atTop, ∀ (Ξ : Type) (_ : MeasurableSpace Ξ)
      (β : OccupationBrownian d Ξ), GateExit β e A C ∧ GateInward β e A c :=
  gate_radial_bounds hd h.1 h.2.1 h.2.2.1 h.2.2.2

theorem crossingScalars_estimates (hd : 4 ≤ d) :
    let s := crossingScalars d hd
    ∀ᶠ e : ℕ in atTop, ∀ (Ξ : Type) (_ : MeasurableSpace Ξ)
      (β : OccupationBrownian d Ξ), GateExit β e s.A₀ s.C ∧ GateInward β e s.A₀ s.c :=
  (crossingScalars_budget hd).estimates hd

variable (f : Family d)

/-- One threshold for the entire catalogue, chosen before the motion,
the starting points and the policy. -/
theorem crossing_for_all_tags (hd : 4 ≤ d) {A C c : ℝ} (h : CrossingBudget d A C c) :
    ∀ᶠ R : ℕ in atTop, ∀ tag, ∀ (Ξ : Type) (_ : MeasurableSpace Ξ)
      (β : OccupationBrownian d Ξ),
        GateExit β (f.scale R tag) A C ∧ GateInward β (f.scale R tag) A c := by
  obtain ⟨M,ok⟩ := eventually_atTop.mp (h.estimates hd)
  filter_upwards [f.entrance_tags (by omega) M] with R large
  exact fun tag => ok _ (large tag).1

variable {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

/-- No Brownian price hypotheses remain in the controller. -/
theorem gate_work_of_continuation (hd : 4 ≤ d) (S : Table (Cell d) I L) (o : I)
    (R0 : ℕ) (b : f.WeightConstants) (A J : ℝ) (par : FineEscapeParams)
    (h : CrossingBudget d A b.C b.c)
    (leg : f.ContinuationWork S o R0 b A J par) :
    f.GateWork S o R0 b A J par := by
  have both := h.estimates hd
  exact f.gate_work_of_estimates (by omega) S o R0 b A J par
    (both.mono fun _ ready Ξ ms B => (ready Ξ ms B).1)
    (both.mono fun _ ready Ξ ms B => (ready Ξ ms B).2) leg

end OuterEntrance.Family
end ORRW.Theorem11.Coupling
