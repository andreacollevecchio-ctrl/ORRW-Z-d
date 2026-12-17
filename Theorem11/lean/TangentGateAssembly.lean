import TangentGateSupply
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation

section Prices
variable {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] (β : OccupationBrownian d Ξ)
  (e : ℕ) (A : ℝ)
local notation "ℓ" => (e:ℝ)
local notation "m" => (⌈A*ℓ^2⌉₊)
local notation "B" => (ℓ^(0.999:ℝ))
local notation "L₀" => (63*ℓ/4)
local notation "outerRad" => (L₀-2*ℓ^(0.992:ℝ))
local notation "err" => ((m:ℝ)^(0.492:ℝ))

/-- All the restrictions on the start follow from actual gate observations. -/
def GateStart (y z : Cell d) : Prop :=
  7*B/8 ≤ L₀-dist y z ∧ L₀-dist y z ≤ 9*B/8 ∧
    ℓ/2 < dist y z ∧ dist y z < outerRad

/-- Exit cost for the Brownian marginal, with the actual comparison price. -/
def GateExit (C : ℝ) : Prop :=
  ∀ y z : Cell d, GateStart e y z →
    ∃ exit : Ξ → ℕ, Integrable (fun w => (exit w:ℝ)/ℓ^2) β.law ∧
      (∫ w, (exit w:ℝ)/ℓ^2 ∂β.law) + (m:ℝ)^(-6:ℝ)*((m:ℝ)/ℓ^2) ≤ (C-4)*(B/ℓ) ∧
      ∀ w, exit w < m → outerRad + err ≤ dist (y + β.path (exit w) w) z

/-- The Brownian event already includes the finite time restriction. -/
def GateInward (c : ℝ) : Prop :=
  ∀ y z : Cell d, GateStart e y z →
    ∃ S : Set Ξ, MeasurableSet S ∧ c*(B/ℓ) + (m:ℝ)^(-6:ℝ) ≤ β.law.real S ∧
      ∀ w ∈ S, ∃ k < m, dist (y + β.path k w) z + err ≤ ℓ/2 ∧
        ∀ i < k, dist (y + β.path i w) z + err < outerRad
end Prices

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

local notation "mT" => (⌈A₀*r^2⌉₊)
local notation "outerRad" => (63*r/4-2*r^(0.992:ℝ))
local notation "center" => (fun j w a => f.tangentCentre P point l w (ObservedWeightedTrials.start (X) j w) a)

local notation "gap" => (fun j w => InnerHit.hit ((Z) j) w - (G) j w)
local notation "rad" => (fun j v a => center j v a - x)


variable [MeasurableSpace L] {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure (Rows I L)) (β : OccupationBrownian d Ξ)
local notation "μ" => iid ν (N+1+(hScale (R:ℝ)+1))
local notation "err" => ((mT:ℝ)^(0.492:ℝ))

/-- The exact second field of AfterEntrance, separated for later use. -/
def RemainingLeg (supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop) : Prop :=
  ∀ j < Fintype.card (Terms l) * L₀, ∀ v, v ∈ ((Z) j).occurred →
      ((Z) j).hit v < kill v → (μ) (histAtom ((Z) j).hit v) ≠ 0 →
      ∀ a, (X).label v ((X).start j v) = some a →
      ∀ F z, supports l.1 F (termCentre l a) z (roundedWeight l a) →
      dist ((Y) v (((Z) j).hit v)) z < 3*r →
      (∀ y ∈ holes, 16*r ≤ dist (z-x) y) →
      f.Transfer P point l A₀ b tm (μ) β j v (f.scaledWeight l b a)

set_option maxHeartbeats 1100000 in
/-- Discharge the entire crossing field once the two radial Brownian
estimates are available, independently of any continuation. -/
theorem crossing_of_gate_motion (motion : f.GateMotion P point l A₀ b tm ν β)
    (cost : GateExit β E A₀ b.C) (inward : GateInward β E A₀ b.c) :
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
  intro j _ v pass nz a lab
  have start : GateStart E ((pathY) v ((G) j v)) (rad j v a) :=
    (motion.2.2 j v pass nz a lab).1
  obtain ⟨π,F,pr,walk,bm,mf,bad,track⟩ :=
    f.gate_tracking P point l A₀ b tm ν β motion j v pass nz a lab
  obtain ⟨exit,integrable,bound,away⟩ := cost _ _ start
  obtain ⟨S,ms,prob,hit⟩ := inward _ _ start
  exact ⟨π,F,(mT:ℝ)^(-6:ℝ),exit,S,pr,walk,bm,mf,bad,track,integrable,bound,away,ms,prob,hit⟩

theorem afterEntrance_of_gate_motion (motion : f.GateMotion P point l A₀ b tm ν β)
    (cost : GateExit β E A₀ b.C) (inward : GateInward β E A₀ b.c)
    (leg : f.RemainingLeg P point l A₀ b tm ν β supports) :
    f.AfterEntrance P point l A₀ b tm (μ) β supports :=
  ⟨f.crossing_of_gate_motion P point l A₀ b tm ν β motion cost inward,leg⟩

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
