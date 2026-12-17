import TangentGateAssembly
import EscapeListSupply
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
namespace OuterEntrance.Family
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
variable {I L : Type*}
variable [MeasurableSpace L] (f : Family d)


/-- The two Brownian inputs are independent of the list and policy.
Only the continuation retains the list quantifiers and the slot condition. -/
structure TrialRemainder (rateQ : Cell d → ℝ≥0) (T : Table (Cell d) I L) (ν : Measure (Rows I L))
    (R : ℕ) (b : f.WeightConstants) (A₀ : ℝ) (par : FineEscapeParams)
    {Ξ : Type} [MeasurableSpace Ξ] (β : OccupationBrownian d Ξ) : Prop where
  cost : ∀ tag, GateExit β (f.scale R tag) A₀ b.C
  inward : ∀ tag, GateInward β (f.scale R tag) A₀ b.c
  continuation :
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

def ResidualAt (rateQ : Cell d → ℝ≥0) (T : Table (Cell d) I L) (ν : Measure (Rows I L))
    (R : ℕ) (b : f.WeightConstants) (A₀ J : ℝ) (par : FineEscapeParams) : Prop :=
  ∀ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
    f.GateSupply rateQ T ν R J A₀ β →
    f.TrialRemainder rateQ T ν R b A₀ par β

theorem lists_of_gate_supply {rateQ : Cell d → ℝ≥0} {T : Table (Cell d) I L}
    {ν : Measure (Rows I L)} {R : ℕ} {b : f.WeightConstants} {A₀ J : ℝ} {par : FineEscapeParams}
    {Ξ : Type} [MeasurableSpace Ξ] (β : OccupationBrownian d Ξ)
    (supplied : f.GateSupply rateQ T ν R J A₀ β)
    (rem : f.TrialRemainder rateQ T ν R b A₀ par β) :
    f.ListsAt rateQ T ν R b A₀ par := by
  intro n point grid m big i x M step N μ P U enum supports l ready tm
  have motion := supplied.2.2 i x N P U enum n point l b par ready tm
  have leg := rem.continuation n point grid m big i x M step P U enum l ready tm
  exact ⟨Ξ,_,β,supplied.1,f.afterEntrance_of_gate_motion P point l A₀ b tm ν β motion
    (rem.cost l.1) (rem.inward l.1) leg⟩

variable {F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F] [MeasurableSingletonClass L]

theorem lists_after_marked_comparison (hd : 1 ≤ d) {T : Table (Cell d) I L}
    (G : Geometry F T) (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (lat : TableInLattice T f.e) (b : f.WeightConstants) (par : FineEscapeParams)
    (A₀ : ℝ) (ha₀ : 0 < A₀) (fit : A₀ ≤ 4*(f.g.Q:ℝ)^2)
    (R0 : ℕ) (Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ (a₁ : ℝ≥0∞) (Rmin : ℕ), 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧ R0 ≤ Rmin ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
    ∀ R ≥ Rmin, let ν := tickLaw I L a ha
    let q := horizonForm T ν G.root (4*R^2)
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    (∀ j ≥ R0, j < R → ChildPolicyBounds T a ha (Pstar d) j (f.tests j)) →
    RealizedRate q →
    (∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
      f.GateSupply q T ν R G.step A₀ β) ∧
    (f.ResidualAt q T ν R b A₀ G.step par → f.ListsAt q T ν R b A₀ par) := by
  obtain ⟨a₁,M,half,lt,bound,go⟩ := f.marked_gate_comparison hd G noLoop holdHalf step lat b.cv
    A₀ ha₀ fit R0 Cg hCg
  refine ⟨a₁,M,half,lt,bound,?_⟩
  intro a ha near R big ν q prior earlier realized
  obtain ⟨Ξ,ms,β,supply⟩ := go a ha near R big prior earlier realized
  exact ⟨⟨Ξ,ms,β,supply⟩,fun rem => f.lists_of_gate_supply β supply (rem Ξ ms β supply)⟩
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
