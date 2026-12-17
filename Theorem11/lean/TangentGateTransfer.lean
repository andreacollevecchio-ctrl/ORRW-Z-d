import TangentGateAssembly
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

local notation "mT" => (⌈A₀*r^2⌉₊)
local notation "outerRad" => (63*r/4-2*r^(0.992:ℝ))
local notation "center" => (fun j w a => f.tangentCentre P point l w (ObservedWeightedTrials.start (X) j w) a)

local notation "gap" => (fun j w => InnerHit.hit ((Z) j) w - (G) j w)
local notation "rad" => (fun j v a => center j v a - x)


variable [MeasurableSpace L] {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure (Rows I L)) (β : OccupationBrownian d Ξ)
local notation "μ" => iid ν (N+1+(hScale (R:ℝ)+1))
local notation "err" => ((mT:ℝ)^(0.492:ℝ))


variable [Fintype I] [Fintype L] [MeasurableSingletonClass L] [IsProbabilityMeasure ν]

set_option maxHeartbeats 1500000 in
include ready in
/-- The gated conditional duration and probability, without any premise
on the continuation, the selected term in the future, or the final flags. -/
theorem tangent_of_gate_motion (motion : f.GateMotion P point l A₀ b tm ν β)
    (cost : GateExit β E A₀ b.C) (inward : GateInward β E A₀ b.c)
    (j : ℕ) (v : W) (a : Terms l)
    (lab : (X).label v ((X).start j v) = some a)
    (pass : (G) j v < ((Z) j).hit v) (pos : (μ) (histAtom ((G) j) v) ≠ 0) :
    let ρ := cond (μ) (histAtom ((G) j) v)
    (∫ w, f.remainder P point l A₀ b tm j w ∂ρ) ≤ (b.C-4)*(B/r) ∧
      b.c*(B/r) ≤ ρ.real ((Z) j).occurred := by
  have start : GateStart E ((pathY) v ((G) j v)) (rad j v a) :=
    (motion.2.2 j v pass pos a lab).1
  obtain ⟨π,F,pr,walk,bm,mf,bad,track⟩ :=
    f.gate_tracking P point l A₀ b tm ν β motion j v pass pos a lab
  obtain ⟨exit,integrable,bound,away⟩ := cost _ _ start
  obtain ⟨S,ms,prob,hit⟩ := inward _ _ start
  exact f.tangent_of_comparison P point l A₀ b tm ready (μ) j v a lab pass pos β π
    walk bm F mf _ bad track exit integrable bound away S ms prob
    (start.2.2.1.trans start.2.2.2) hit

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
