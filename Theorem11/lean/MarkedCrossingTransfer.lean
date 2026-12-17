import MarkedTangentCrossing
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
/-- The observed schedule divides its parameter by two. The selected
parameter therefore gives the literal visit count in the trial lemma. -/
theorem crossing_schedule_reward {hd : 4 ≤ d}
    (param : b.c₀ = (crossingScalars d hd).c₀) :
    (q).reward = (R:ℝ)^2 / 100 := by
  change b.c₀ * (R:ℝ)^2 / 2 = (R:ℝ)^2 / 100
  rw [param]
  change (1/50:ℝ) * (R:ℝ)^2 / 2 = (R:ℝ)^2 / 100
  ring

local notation "L₀" => (ORRW.ControllerTriggers.Test.spend (D))
local notation "M₀" => (visitCap f.Cv R)
variable (tm : f.Timing P point l A₀ b)
local notation "X" => f.observedList P point l A₀ b tm
local notation "Z" => f.observedInner P point l A₀ b tm
local notation "G" => f.gateTime P point l A₀ b tm
local notation "pathY" => policyPath T i R N x (f.tests R x) P
local notation "holes" => (Finset.image (fun z => z-x) (slotSet U (Prod.fst (Prod.snd l))))
local notation "kill" => (ObservedWeightedTrials.kill (X))

local notation "mT" => (⌈A₀*r^2⌉₊)
local notation "outerRad" => (63*r/4-2*r^(0.992:ℝ))
local notation "center" => (fun j w a => f.tangentCentre P point l w (ObservedWeightedTrials.start (X) j w) a)

local notation "gap" => (fun j w => InnerHit.hit ((Z) j) w - (G) j w)
local notation "rad" => (fun j v a => center j v a - x)


variable [MeasurableSpace L] {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure (Rows I L)) (β : OccupationBrownian d Ξ)
local notation "μ" => iid ν (N+1+(hScale (R:ℝ)+1))
local notation "err" => ((mT:ℝ)^(0.492:ℝ))


variable {rateQ : Cell d → ℝ≥0} {J : ℝ} (par : FineEscapeParams)
    (enum : f.Enumerates R x U)
    (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par))
    (supply : f.CrossingSupply rateQ T ν R J A₀ b β)
include enum ok supply

set_option maxHeartbeats 1500000 in
/-- The original crossing field on the actual marked law. No continuation
hypothesis and no separately supplied radial or tracking estimates. -/
theorem crossing_on_marked_list :
    ∀ j < Fintype.card (Terms l) * L₀, ∀ v, (G) j v < ((Z) j).hit v →
    (μ) (histAtom ((G) j) v) ≠ 0 → ∀ a, (X).label v ((X).start j v) = some a →
    ∃ (π : Measure ((W) × Ξ)) (F : Set ((W) × Ξ)) (ε : ℝ) (exit : Ξ → ℕ) (S : Set Ξ),
      IsProbabilityMeasure π ∧ MeasurePreserving Prod.fst π (cond (μ) (histAtom ((G) j) v)) ∧
      MeasurePreserving Prod.snd π β.law ∧ MeasurableSet F ∧ π.real F ≤ ε ∧
      (∀ p ∉ F, tracksUntil β (pathY) kill (Metric.ball (rad j v a) outerRad)
        ((G) j v) mT p.1 p.2) ∧
      Integrable (fun w => (exit w:ℝ)/r^2) β.law ∧
      (∫ w, (exit w:ℝ)/r^2 ∂β.law) + ε*((mT:ℝ)/r^2) ≤ (b.C-4)*(B/r) ∧
      (∀ w, exit w < mT →
        outerRad + err ≤ dist ((pathY) v ((G) j v) + β.path (exit w) w) (rad j v a)) ∧
      MeasurableSet S ∧ b.c*(B/r) + ε ≤ β.law.real S ∧
      ∀ w ∈ S, ∃ k < mT,
        dist ((pathY) v ((G) j v) + β.path k w) (rad j v a) + err ≤ r/2 ∧
        ∀ i < k, dist ((pathY) v ((G) j v) + β.path i w) (rad j v a) + err < outerRad := by
  have motion := supply.active.1.2.2 i x N P U enum n point l b par ok tm
  exact f.crossing_of_gate_motion P point l A₀ b tm ν β motion (supply.exit l.1) (supply.inward l.1)

variable [Fintype I] [Fintype L] [MeasurableSingletonClass L] [IsProbabilityMeasure ν]

set_option maxHeartbeats 1600000 in
/-- Apply the original tangent transfer on each positive gate atom. -/
theorem marked_gate_duration_and_hit
    (j : ℕ) (v : W) (a : Terms l)
    (lab : (X).label v ((X).start j v) = some a)
    (pass : (G) j v < ((Z) j).hit v) (pos : (μ) (histAtom ((G) j) v) ≠ 0) :
    let ρ := cond (μ) (histAtom ((G) j) v)
    (∫ w, f.remainder P point l A₀ b tm j w ∂ρ) ≤ (b.C-4)*(B/r) ∧
      b.c*(B/r) ≤ ρ.real ((Z) j).occurred := by
  have motion := supply.active.1.2.2 i x N P U enum n point l b par ok tm
  exact f.tangent_of_gate_motion P point l A₀ b tm ok ν β motion (supply.exit l.1)
    (supply.inward l.1) j v a lab pass pos

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
