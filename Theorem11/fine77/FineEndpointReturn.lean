import FineNarrowSite
import FinePairedMotion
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

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L)) (β : OccupationBrownian d Ξ)
    (par : FineEscapeParams) (tag : f.g.Tag)
local notation "θ" => (Mesh.theta (Family.g f) tag)
local notation "dest" => excEntry holes (θ-f.g.ξ) par.D₁ E R
local notation "pδ" => (tubeP d 2 (2*f.g.δ))
local notation "cmp" => StoppedOccupationComparison μ (fun t w => policyHist R w t) (pathY)

set_option maxHeartbeats 2200000 in
/-- At any successful live endpoint, condition only on the history through
that deterministic tick. In particular the coupling of the narrow leg
is not conditioned again. -/
theorem fine_endpoint_return (hd : 4 ≤ d) (fit : ReturnFit f.g par R E)
    (reward : b.c₀ ≤ 1/50)
    (τ : (W) → ℕ) (later : ∀ w, kill w ≤ τ w)
    (short : cmp τ (excRegion holes θ f.g.ξ E R) E R β)
    (long : cmp τ (excRegion holes θ f.g.δ E R) (bandStart R) R β)
    (s m : ℕ) (time : m ≤ R^2) (u : W)
    (endpt : (pathY) u (s+m) ∈ dest) (live : s+m < kill u)
    (pos : μ (histAtom (fun _ => s+m) u) ≠ 0) :
    f.FirstReturnData P point l A₀ b tm μ β s m dest u (pδ/2) := by
  let outer := Metric.closedBall (0:Cell d) ((θ+f.g.δ)*R)
  let y := (pathY) u (s+m)
  let A := histAtom (fun _ => s+m) u
  let ev := excTube β ((2*f.g.δ)*R/8) R (2*R^2) y
  have inc : dest ⊆ outer := by
    intro z hz
    exact Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (by linarith only [f.g.pos,f.g.delta_pos] :
        θ-f.g.ξ ≤ θ+f.g.δ) (Nat.cast_nonneg _)) hz.1
  have foot : ‖y‖ ≤ (θ-f.g.ξ)*R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using endpt.1
  have bound : ‖y‖ ≤ θ*R := foot.trans (mul_le_mul_of_nonneg_right
    (by linarith only [f.g.pos]) (Nat.cast_nonneg _))
  obtain ⟨m0,params⟩ := fit.holes
  have small : ‖y‖ ≤ 2*(R:ℝ) := bound.trans (mul_le_mul_of_nonneg_right
    (by linarith only [(f.g.range tag).2]) (Nat.cast_nonneg _))
  have mass : pδ ≤ β.law.real ev :=
    tubeMass_uniform (show 1 ≤ d by omega) (by linarith [f.g.delta_pos] : 0 < 2*f.g.δ)
      β fit.tube y small
  have price : b.c₀*(R:ℝ)^2/2 ≤ (R:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right reward (sq_nonneg (R:ℝ)),sq_nonneg (R:ℝ)]
  refine ⟨outer,τ,bandStart R,2*R^2,ev,pδ/4,later,by have := fit.long; omega,
    by omega,long,inc,excTube_measurable ..,?_,?_,?_⟩
  · linarith only [mass,params.tail,tubeP_pos d 2 (2*f.g.δ)]
  · intro w hw
    exact return_shadow β fit.pos f.g.delta_pos f.g.delta_le bound fit.wide price hw
  have hall (S : Set (W)) : MeasurableSet S := (Set.to_countable S).measurableSet
  have null : (cond μ A).real Aᶜ = 0 := by
    rw [measureReal_def,cond_apply (hall _)]
    simp
  have hx (v) (hv : v ∈ A) : (pathY) v (s+m) = y := by
    have hist : stoppedProposalHistory (fun _ => s+m) v =
        stoppedProposalHistory (fun _ => s+m) u := hv
    exact policyPath_hist T i R N x _ P _ v u (congrArg Prod.snd hist) _ le_rfl
  have sn : y ∈ excRegion holes θ f.g.ξ E R :=
    excEntry_subset holes E R (show 0 ≤ f.g.ξ by exact f.g.pos.le)
      (by linarith [params.Lh500] : 5 ≤ par.D₁)
      ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact bound,endpt.2⟩
  have sw : y ∈ excRegion holes θ f.g.δ E R := ⟨inc endpt,sn.2⟩
  have cn : AtomCoupling (cond μ A) β (pathY) τ (excRegion holes θ f.g.ξ E R) (s+m) E R :=
    short (fun _ => s+m) (fun _ _ _ => rfl) u (live.trans_le (later u)) sn pos
  have cw : AtomCoupling (cond μ A) β (pathY) τ (excRegion holes θ f.g.δ E R)
      (s+m) (bandStart R) R :=
    long (fun _ => s+m) (fun _ _ _ => rfl) u (live.trans_le (later u)) sw pos
  have card : (holes).card ≤ f.g.holes :=
    Finset.card_image_le.trans (slotSet_card U l.2.1)
  exact mixed_hole_bound (narrow:=excRegion holes θ f.g.ξ E R) (wide:=excRegion holes θ f.g.δ E R) hall hd holes card params
    (ρ:=(θ+f.g.ξ)*R) (gap:=f.g.ξ*R)
    (fun z hz h => ⟨by rwa [Metric.mem_closedBall,dist_zero_right],hz.2⟩)
    later later cn cw fit.short (by have := fit.long; omega) null hx endpt.2
    (mul_nonneg f.g.pos.le (Nat.cast_nonneg _)) (by linarith only [foot,fit.switch]) fit.early

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
