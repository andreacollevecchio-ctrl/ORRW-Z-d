import FirstReturnTransfer
import SelectedLocalController
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation

namespace Family
open Tangent
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ} {x : Cell d}
    (f : Family d) (P : CoverPolicy T i R N x (f.tests R x))
    {U : Finset (Cell d)} {n : ℕ} (point : Cell d → Fin n → Cell d)
    (l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2))
local notation "W" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "D" => f.test P U (Prod.fst l)
local notation "E" => f.scale R (Prod.fst l)
local notation "valU" => (fun j : U => (Subtype.val j))
local notation "ptU" => (fun j : U => point (Subtype.val j))
local notation "Y" => absoluteCell P
local notation "r" => (↑(E) : ℝ)
local notation "B" => (Real.rpow (r) (0.999:ℝ))
local notation "mB" => (⌈(B)^2⌉₊)
variable (A₀ : ℝ) (b : f.WeightConstants)
local notation "q" => f.schedule P point l A₀ (WeightConstants.c₀ b)
local notation "L₀" => (ORRW.ControllerTriggers.Test.spend (D))
local notation "M₀" => (visitCap f.Cv R)
variable (tm : f.Timing P point l A₀ b)
local notation "X" => f.observedList P point l A₀ b tm
local notation "Z" => f.observedInner P point l A₀ b tm
local notation "G" => f.gateTime P point l A₀ b tm
variable {supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop}
    (ready : f.listReady P point l b supports)
local notation "pathY" => policyPath T i R N x (f.tests R x) P
local notation "holes" => (Finset.image (fun z => z-x) (slotSet U (Prod.fst (Prod.snd l))))
local notation "kill" => (ObservedWeightedTrials.kill (X))

variable [MeasurableSpace L] {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure (Rows I L)) (β : OccupationBrownian d Ξ)
local notation "μ" => iid ν (N+1+(hScale (R:ℝ)+1))
/-- The first-exit version keeps the original price, slots, inner clock and list kill. -/
def FirstRemainingLeg (supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop) : Prop :=
  ∀ j < Fintype.card (Terms l) * L₀, ∀ v, v ∈ ((Z) j).occurred →
      ((Z) j).hit v < kill v → (μ) (histAtom ((Z) j).hit v) ≠ 0 →
      ∀ a, (X).label v ((X).start j v) = some a →
      ∀ F z, supports l.1 F (termCentre l a) z (roundedWeight l a) →
      dist ((Y) v (((Z) j).hit v)) z < 3*r →
      (∀ y ∈ holes, 16*r ≤ dist (z-x) y) →
      f.FirstTransfer P point l A₀ b tm (μ) β j v (f.scaledWeight l b a)

theorem first_leg_of_leg (leg : f.RemainingLeg P point l A₀ b tm ν β supports) :
    f.FirstRemainingLeg P point l A₀ b tm ν β supports := by
  intro j hj v hit live pos a lab F z sup near far
  exact f.first_transfer_of_transfer P point l A₀ b tm (μ) β j v _
    (leg j hj v hit live pos a lab F z sup near far)

variable [Fintype I] [Fintype L] [MeasurableSingletonClass L] [IsProbabilityMeasure ν]

set_option maxHeartbeats 2000000 in
/-- Recover the original observed list estimates without charging any hole after exit. -/
theorem local_of_first_leg {rateQ : Cell d → ℝ≥0} {J : ℝ} (par : FineEscapeParams)
    (enum : f.Enumerates R x U)
    (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par))
    (supply : f.CrossingSupply rateQ T ν R J A₀ b β)
    (entry : f.EntranceInputs T ν R J) (ha : 0 < A₀) (hc : b.c ≤ 1) (hC : 4 ≤ b.C)
    (leg : f.FirstRemainingLeg P point l A₀ b tm ν β
      (fun a F j z w => f.escapeSupportAt rateQ R x par a F j z w ∧
        ∀ k h, l.2.1 k = some h → h ∈ F)) :
    f.LocalEstimates P point l A₀ b tm (μ) := by
  refine f.local_of_first_transfer P point l A₀ b tm (supports :=
    fun a F j z w => f.escapeSupportAt rateQ R x par a F j z w ∧
      ∀ k h, l.2.1 k = some h → h ∈ F) ?_ (μ) β hc hC ?_ ?_ leg
  · obtain ⟨lo,tot,F,tracked,slots,clear,geo,supported⟩ := ok
    exact ⟨lo,tot,F,tracked,slots,clear,geo,fun i => ⟨supported i,slots⟩⟩
  · exact fun j _ u live nz => f.entrance_at_start_at_rate P point l A₀ b tm ν J entry
      rateQ par ok ha j u live nz
  · intro j hj v live pass pos
    obtain ⟨a,lab,_⟩ := (show weightedEligible ((X).label v) L₀ ((X).start j v) from weightedStart_eligible j live)
    exact f.marked_gate_duration_and_hit P point l A₀ b tm ν β par enum ok supply
      j v a lab pass pos

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock


namespace OuterEntrance.Family
variable (f : Family d)

/-- Fine lists with the wide return restricted to the first exit. -/
def FineFirstAt (rateQ : Cell d → ℝ≥0) (T : Table (Cell d) I L) (ν : Measure (Rows I L))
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
        l.1 ≠ none → f.listReady P point l b supports →
        ∀ tm : f.Timing P point l A₀ b,
          f.FirstRemainingLeg P point l A₀ b tm ν β
            (fun a F j z w => supports a F j z w ∧
              ∀ k h, l.2.1 k = some h → h ∈ F)

/-- This contains only the inner-hit continuation. The motion and all gate
couplings are supplied to the proof. The crossing has already been proved. -/
def FineFirstContinuation (S : Table (Cell d) I L) (o : I)
    (R0 : ℕ) (b : f.WeightConstants) (A₀ J : ℝ) (par : FineEscapeParams) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ (v : ℝ≥0∞) (M : ℕ), v < 1 ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → v ≤ a →
      let ν := tickLaw I L a ha
      ∀ r ≥ M, let q := horizonForm S ν o (4*r^2)
        (∀ j ≤ 4*r^2, SpliceStage S ν j ∧ GreenBound S a ha C j) →
        (∀ j ≥ R0, j < r → ChildPolicyBounds S a ha (Pstar d) j (f.tests j)) →
        f.EntranceInputs S ν r J → RealizedRate q →
        ∀ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
          f.GateSupply q S ν r J A₀ β → f.FineFirstAt q S ν r b A₀ par β


theorem fine_first_of_fine (S : Table (Cell d) I L) (o : I) (R0 : ℕ)
    (b : f.WeightConstants) (A J : ℝ) (par : FineEscapeParams)
    (old : f.FineContinuation S o R0 b A J par) :
    f.FineFirstContinuation S o R0 b A J par := by
  intro C cp
  obtain ⟨v,M,lt,go⟩ := old C cp
  refine ⟨v,M,lt,?_⟩
  intro a ha half near ν r big q prior earlier entry rate Ξ ms β supplied
    n point grid m high i x M₀ time N policy U enum supports l tag ready tm
  exact f.first_leg_of_leg policy point l A b tm ν β
    (go a ha half near r big prior earlier entry rate Ξ ms β supplied
      n point grid m high i x M₀ time policy U enum l tag ready tm)

end OuterEntrance.Family
end ORRW.Theorem11.Coupling
