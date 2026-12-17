import ManuscriptGateReduction
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock


namespace OuterEntrance.Family
variable (f : Family d)

/-- The observed continuation with its original slot requirement. -/
def ContinuationAt (rateQ : Cell d → ℝ≥0) (T : Table (Cell d) I L) (ν : Measure (Rows I L))
    (R : ℕ) (b : f.WeightConstants) (A₀ : ℝ) (par : FineEscapeParams)
    {Ξ : Type} [MeasurableSpace Ξ] (β : OccupationBrownian d Ξ) : Prop :=
    ∀ n : ℕ, ∀ point : Cell d → Fin n → Cell d,
      (∀ a : Option f.g.Tag, ∀ x z : Cell d, dist z x = 16*(f.scale R a:ℝ) →
          ∃ j, dist (point x j) z ≤ (1/(f.scale R a:ℝ)^2)/2 ∧
            dist (point x j) x = 16*(f.scale R a:ℝ)) →
      ∀ m, 100*R^2 < m → ∀ (i : I) (x : Cell d) (M : ℕ), m+1 ≤ M →
      let N := M+R^2
      ∀ P : CoverPolicy T i R N x (f.tests R x), ∀ U : Finset (Cell d),
      f.Enumerates R x U →
      let supports := f.escapeSupportAt rateQ R x par (U := U)
      ∀ l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2),
        f.listReady P point l b supports →
        ∀ tm : f.Timing P point l A₀ b,
          f.RemainingLeg P point l A₀ b tm ν β
            (fun a F j z w => supports a F j z w ∧
              ∀ k h, l.2.1 k = some h → h ∈ F)

/-- This contains only the inner-hit continuation. The motion and all gate
couplings are supplied to the proof. The two Brownian prices are separate. -/
def ContinuationWork (S : Table (Cell d) I L) (o : I)
    (R0 : ℕ) (b : f.WeightConstants) (A₀ J : ℝ) (par : FineEscapeParams) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ (v : ℝ≥0∞) (M : ℕ), v < 1 ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → v ≤ a →
      let ν := tickLaw I L a ha
      ∀ r ≥ M, let q := horizonForm S ν o (4*r^2)
        (∀ j ≤ 4*r^2, SpliceStage S ν j ∧ GreenBound S a ha C j) →
        (∀ j ≥ R0, j < r → ChildPolicyBounds S a ha (Pstar d) j (f.tests j)) →
        f.EntranceInputs S ν r J → RealizedRate q →
        ∀ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
          f.GateSupply q S ν r J A₀ β → f.ContinuationAt q S ν r b A₀ par β

/-- The two Brownian estimates may have different scale thresholds.
They only need to hold at the chosen scalar constants. -/
theorem gate_work_of_estimates (hd : 1 ≤ d) (S : Table (Cell d) I L) (o : I)
    (R0 : ℕ) (b : f.WeightConstants) (A₀ J : ℝ) (par : FineEscapeParams)
    (exit : ∀ᶠ e : ℕ in atTop, ∀ (Ξ : Type) (_ : MeasurableSpace Ξ)
      (β : OccupationBrownian d Ξ), GateExit β e A₀ b.C)
    (hit : ∀ᶠ e : ℕ in atTop, ∀ (Ξ : Type) (_ : MeasurableSpace Ξ)
      (β : OccupationBrownian d Ξ), GateInward β e A₀ b.c)
    (leg : f.ContinuationWork S o R0 b A₀ J par) :
    f.GateWork S o R0 b A₀ J par := by
  obtain ⟨N,prices⟩ := eventually_atTop.mp (exit.and hit)
  obtain ⟨M,large⟩ := eventually_atTop.mp (f.entrance_tags hd N)
  intro C cp
  obtain ⟨v,L₀,lt,go⟩ := leg C cp
  refine ⟨v,max L₀ M,lt,?_⟩
  intro a ha half weak ν r big q prior earlier entry rate Ξ ms β supply
  have fit (t) := prices (f.scale r t) (large r ((le_max_right ..).trans big) t).1
  exact ⟨fun t => (fit t).1 Ξ ms β,fun t => (fit t).2 Ξ ms β,
    go a ha half weak r ((le_max_left ..).trans big) prior earlier entry rate Ξ ms β supply⟩

end OuterEntrance.Family
end ORRW.Theorem11.Coupling
