import FineEndpointReturn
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
variable [Fintype I] [Fintype L] [MeasurableSingletonClass L]
variable (par : FineEscapeParams) (tag : f.g.Tag)
local notation "θ" => (Mesh.theta (Family.g f) tag)
local notation "dest" => excEntry holes (θ-f.g.ξ) par.D₁ E R
local notation "pδ" => (tubeP d 2 (2*f.g.δ))

set_option maxHeartbeats 2600000 in
/-- The two-stage certificate is built on the original list and the
actual marked path. The inner cell and the selected fine witness may
depend on the history. The tube factor does not. -/
theorem fine_actual_transfer (hd : 4 ≤ d) (eq : l.1 = some tag)
    (fit : ReturnFit f.g par R (rScale d R))
    (reward : b.c₀ ≤ 1/50) (factor : b.factor (some tag) = returnFactor d f.g.δ)
    {rateQ : Cell d → ℝ≥0} (rate : β.rate = rateQ)
    (motion : f.PairedMotion T ν R β)
    (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par)) :
    f.FirstRemainingLeg P point l A₀ b tm ν β
      (fun a F j z w => f.escapeSupportAt rateQ R x par a F j z w ∧
        ∀ k h, l.2.1 k = some h → h ∈ F) := by
  intro j _ v hit live _ a lab F z sup near far
  let s := ((Z) j).hit v
  let y := (Y) v s
  let m := par.T₁*E^2
  let cfg := f.candidate R x tag (slotSet U l.2.1)
  let τ := clock P cfg
  have later : ∀ w, kill w ≤ τ w := f.kill_le_fine_clock P point l tag eq
  have size : E = rScale d R := f.fine_scale_eq l tag eq
  have data : ReturnFit f.g par R E := size.symm ▸ fit
  have site := f.fine_hit_site P point l A₀ b tm ok tag eq j v hit live a lab
  have st := f.fine_site_start l tag par data site near far
  have cells := f.fine_slot_centres P point l b ok tag eq
  have pair := motion i N x P tag (slotSet U l.2.1) (slotSet_card ..)
  dsimp only at pair
  rw [cells,← size] at pair
  obtain ⟨short,long⟩ := pair
  have support : FineSupportAt rateQ par F E z (roundedWeight l a) := by
    obtain ⟨h,_⟩ := sup
    rw (occs := .pos [1]) [eq] at h
    rw [eq]
    exact h
  let ev := {w | fineEscapeEvent β F r z par.D₁ par.M₁ m y w}
  have prob : roundedWeight l a ≤ β.law.real ev :=
    support.2 Ξ _ β rate y (Metric.mem_closedBall.mpr near.le)
  refine ⟨excRegion holes θ f.g.ξ E R,τ,m,ev,later,short,st,data.low,
    data.high.trans (by omega),fineEvent_measurable ..,Or.inr ?_⟩
  refine ⟨dest,roundedWeight l a/2,pδ/2,(half_pos (tubeP_pos ..)).le,?_,?_,?_,?_,?_⟩
  · linarith only [tubeP_le_one d 2 (2*f.g.δ)]
  · unfold scaledWeight
    rw [eq,factor,returnFactor]
    exact le_of_eq (by ring)
  · have w := (ok.1 a).1
    change roundedWeight l a/2 + ((par.T₁*E^2:ℕ):ℝ)^(-6:ℝ) ≤ _
    linarith only [w,data.cost,prob]
  · intro w hw k hk u close
    exact f.fine_narrow_geometry l tag β par data site near sup.2 hw k hk u close
  · intro u _ pass alive pos
    exact f.fine_endpoint_return P point l A₀ b tm (μ) β par tag hd data reward τ later
      short long s m data.high u (pass.2 alive) alive pos

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
