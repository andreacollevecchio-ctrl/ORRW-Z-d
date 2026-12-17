import TangentCrossingChoice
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

/-- Restrict only the trial tag. All other tests and the slot condition
remain exactly those of ContinuationAt. -/
def ContinuationAtFor (select : Option f.g.Tag → Prop) (rateQ : Cell d → ℝ≥0) (T : Table (Cell d) I L) (ν : Measure (Rows I L))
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
        select l.1 → f.listReady P point l b supports →
        ∀ tm : f.Timing P point l A₀ b,
          f.RemainingLeg P point l A₀ b tm ν β
            (fun a F j z w => supports a F j z w ∧
              ∀ k h, l.2.1 k = some h → h ∈ F)

/-- This contains only the inner-hit continuation. The motion and all gate
couplings are supplied to the proof. The two Brownian prices are separate. -/
def ContinuationWorkFor (select : Option f.g.Tag → Prop) (S : Table (Cell d) I L) (o : I)
    (R0 : ℕ) (b : f.WeightConstants) (A₀ J : ℝ) (par : FineEscapeParams) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ (v : ℝ≥0∞) (M : ℕ), v < 1 ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → v ≤ a →
      let ν := tickLaw I L a ha
      ∀ r ≥ M, let q := horizonForm S ν o (4*r^2)
        (∀ j ≤ 4*r^2, SpliceStage S ν j ∧ GreenBound S a ha C j) →
        (∀ j ≥ R0, j < r → ChildPolicyBounds S a ha (Pstar d) j (f.tests j)) →
        f.EntranceInputs S ν r J → RealizedRate q →
        ∀ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
          f.GateSupply q S ν r J A₀ β → f.ContinuationAtFor select q S ν r b A₀ par β


variable (S : Table (Cell d) I L) (o : I) (R0 : ℕ)
    (b : f.WeightConstants) (A J : ℝ) (par : FineEscapeParams)

def CoarseContinuation : Prop :=
  f.ContinuationWorkFor (fun tag => tag = none) S o R0 b A J par

def FineContinuation : Prop :=
  f.ContinuationWorkFor (fun tag => tag ≠ none) S o R0 b A J par

theorem restrict_continuation (select : Option f.g.Tag → Prop)
    (leg : f.ContinuationWork S o R0 b A J par) :
    f.ContinuationWorkFor select S o R0 b A J par := by
  intro C cp
  obtain ⟨v,M,lt,go⟩ := leg C cp
  refine ⟨v,M,lt,?_⟩
  intro a ha half near ν r big q prior earlier entry rate Ξ ms β supply
    n point grid m high i x M₀ time N policy U enum supports l _ ready tm
  exact go a ha half near r big prior earlier entry rate Ξ ms β supply
    n point grid m high i x M₀ time policy U enum l ready tm

/-- The two scales may choose different cutoffs after the Green
constant. They must work for the same parameters and selected weights. -/
theorem continuation_iff_coarse_and_fine :
    f.ContinuationWork S o R0 b A J par ↔
    f.CoarseContinuation S o R0 b A J par ∧ f.FineContinuation S o R0 b A J par := by
  constructor
  · intro h
    exact ⟨f.restrict_continuation S o R0 b A J par _ h,
      f.restrict_continuation S o R0 b A J par _ h⟩
  rintro ⟨coarse,fine⟩ C cp
  obtain ⟨u,M,ult,h₀⟩ := coarse C cp
  obtain ⟨v,L₀,vlt,h₁⟩ := fine C cp
  refine ⟨max u v,max M L₀,max_lt ult vlt,?_⟩
  intro a ha half near ν r big q prior earlier entry rate Ξ ms β supply
    n point grid m high i x M₀ time N policy U enum supports l ready tm
  by_cases tag : l.1 = none
  · exact h₀ a ha half ((le_max_left ..).trans near) r ((le_max_left ..).trans big)
      prior earlier entry rate Ξ ms β supply n point grid m high i x M₀ time policy U enum
      l tag ready tm
  · exact h₁ a ha half ((le_max_right ..).trans near) r ((le_max_right ..).trans big)
      prior earlier entry rate Ξ ms β supply n point grid m high i x M₀ time policy U enum
      l tag ready tm

/-- At valid prices the remaining list requirement is equivalent to
the two continuation estimates. In particular no radial input is hidden. -/
theorem gate_work_iff_continuations (hd : 4 ≤ d) (prices : CrossingBudget d A b.C b.c) :
    f.GateWork S o R0 b A J par ↔
    f.CoarseContinuation S o R0 b A J par ∧ f.FineContinuation S o R0 b A J par := by
  rw [← f.continuation_iff_coarse_and_fine S o R0 b A J par]
  refine ⟨?_,f.gate_work_of_continuation hd S o R0 b A J par prices⟩
  intro all C cp
  obtain ⟨v,M,lt,go⟩ := all C cp
  refine ⟨v,M,lt,?_⟩
  intro a ha half near ν r big q prior earlier entry rate Ξ ms β supply
  exact (go a ha half near r big prior earlier entry rate Ξ ms β supply).continuation

end OuterEntrance.Family
end ORRW.Theorem11.Coupling
