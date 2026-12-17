import TangentFirstReturn
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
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
local notation "B" => ((r)^(0.999:ℝ))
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
    {Ξ : Type*} [MeasurableSpace Ξ]

local notation "passed" => f.entrancePass P point l A₀ b tm
local notation "delay" => f.remainder P point l A₀ b tm
variable (μ : Measure (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L)) (β : OccupationBrownian d Ξ)

/-- Only exits through a hole are charged. The stopping clock and the
conditioning atom are those of the original return estimate. -/
def FirstReturnData (s m : ℕ) (target : Set (Cell d)) (u : W) (p : ℝ) : Prop :=
  ∃ (outer : Set (Cell d)) (τ : (W) → ℕ) (hmin len : ℕ) (S : Set Ξ) (loss : ℝ),
    (∀ w, kill w ≤ τ w) ∧ hmin^2 ≤ len ∧ m+len ≤ 4*R^2 ∧
    StoppedOccupationComparison μ (fun t w => policyHist R w t) (pathY) τ
      (outer ∩ outsideHoles holes (5*r)) hmin R β ∧
    target ⊆ outer ∧ MeasurableSet S ∧ p + loss + (len:ℝ)^(-6:ℝ) ≤ β.law.real S ∧
    (∀ w ∈ S, Shadow outer ∅ r R ((len:ℝ)^(0.492:ℝ)) (b.c₀*(R:ℝ)^2/2)
      (fun k => (pathY) u (s+m) + β.path k w) len) ∧
    (cond μ (histAtom (fun _ => s+m) u)).real
      (excHoleFirst holes E (pathY) (X).kill (outer ∩ outsideHoles holes (5*r)) (s+m) len) ≤ loss

/-- Data at a live inner site. Either one comparison pays for all visits,
or a narrow comparison ends at an observed site admitting a wide return. -/
def FirstTransfer (j : ℕ) (v : W) (price : ℝ) : Prop :=
  let s := ((Z) j).hit v
  ∃ (region : Set (Cell d)) (τ : (W) → ℕ) (m : ℕ) (S : Set Ξ),
    (∀ w, kill w ≤ τ w) ∧
    StoppedOccupationComparison μ (fun t w => policyHist R w t) (pathY) τ region E R β ∧
    (pathY) v s ∈ region ∧ (E)^2 ≤ m ∧ m ≤ 4*R^2 ∧ MeasurableSet S ∧
    ((∃ (len : ℕ) (O : Set Ξ), len ≤ m ∧ MeasurableSet O ∧
      price + ((m:ℝ)^(-6:ℝ) + β.law.real O) ≤ β.law.real S ∧
      ∀ w ∈ S, w ∉ O → Shadow region holes r R ((m:ℝ)^(0.492:ℝ)) (b.c₀*(R:ℝ)^2/2)
        (fun k => (pathY) v s + β.path k w) len) ∨
     (∃ (target : Set (Cell d)) (a p : ℝ), 0 ≤ p ∧ p ≤ 1 ∧ price ≤ p*a ∧
      a + (m:ℝ)^(-6:ℝ) ≤ β.law.real S ∧
      (∀ w ∈ S, ∀ k ≤ m, ∀ y,
        dist y ((pathY) v s + β.path k w) ≤ (m:ℝ)^(0.492:ℝ) →
        y ∈ region ∧ avoidsAt holes (5*r) y ∧ (k = m → y ∈ target)) ∧
      ∀ u ∈ histAtom ((Z) j).hit v,
        u ∈ f.clearLeg P point l A₀ b tm s m target → s+m < kill u →
        μ (histAtom (fun _ => s+m) u) ≠ 0 → f.FirstReturnData P point l A₀ b tm μ β s m target u p))

omit [Fintype I] [Fintype L] [MeasurableSingletonClass L] in
/-- Every original transfer certificate is still sufficient. -/
theorem first_transfer_of_transfer (j : ℕ) (v : W) (price : ℝ)
    (old : f.Transfer P point l A₀ b tm μ β j v price) :
    f.FirstTransfer P point l A₀ b tm μ β j v price := by
  obtain ⟨region,τ,m,S,later,cmp,st,lo,hi,ms,one|two⟩ := old
  · exact ⟨region,τ,m,S,later,cmp,st,lo,hi,ms,Or.inl one⟩
  obtain ⟨target,a,p,p0,p1,budget,cost,tube,returns⟩ := two
  refine ⟨region,τ,m,S,later,cmp,st,lo,hi,ms,Or.inr
    ⟨target,a,p,p0,p1,budget,cost,tube,?_⟩⟩
  intro u hu pass al pos
  obtain ⟨outer,σ,hmin,len,F,loss,late,low,fit,wide,inside,mf,prob,event,hole⟩ :=
    returns u hu pass al pos
  refine ⟨outer,σ,hmin,len,F,loss,late,low,fit,wide,inside,mf,prob,event,?_⟩
  exact le_trans (measureReal_mono (excHoleFirst_subset _ _ _ _ _ _ _) (measure_ne_top _ _)) hole

variable [IsProbabilityMeasure μ]

set_option maxHeartbeats 1600000 in
include ready in
theorem escape_of_first_transfer (j : ℕ) (v : W) (occ : v ∈ ((Z) j).occurred)
    (live : ((Z) j).hit v < kill v) (nz : μ (histAtom ((Z) j).hit v) ≠ 0)
    (price : ℝ) (data : f.FirstTransfer P point l A₀ b tm μ β j v price) :
    price ≤ (cond μ (histAtom ((Z) j).hit v)).real ((Z) j).cont := by
  obtain ⟨region,τ,m,S,later,cmp,st,low,high,ms,one|two⟩ := data
  · obtain ⟨len,O,fit,mo,cost,tube⟩ := one
    exact f.continuation_of_shadow P point l A₀ b tm ready μ j v occ live nz β region τ
      later cmp st m len low high fit S O ms mo price cost tube
  · obtain ⟨target,a,p,p0,p1,budget,cost,tube,returns⟩ := two
    have first := f.narrow_leg P point l A₀ b tm μ j v live nz β region target τ later cmp
      st m low high S ms a cost tube
    refine budget.trans (f.combine_legs P point l A₀ b tm ready μ j v occ nz target m high
      a p p0 p1 first ?_)
    intro u hu pass al pos
    obtain ⟨outer,σ,hmin,len,F,loss,late,lo,fit,wide,inside,mf,prob,event,hole⟩ :=
      returns u hu pass al pos
    exact f.wide_return_first P point l A₀ b tm ready μ j _ m target u (atom_take_eq _ hu).1
      ((((Z) j).occurred_det _ _ hu).mpr occ) pass al pos β outer σ late hmin len lo fit
      wide inside F mf p loss prob event hole

include ready in
theorem local_of_first_transfer
    (csmall : b.c ≤ 1)
    (Cbig : 4 ≤ b.C)
    (tube : ∀ j < Fintype.card (Terms l) * L₀, ∀ u, (X).start j u < (X).kill u →
    μ (histAtom ((X).start j) u) ≠ 0 →
    r^(-0.0001:ℝ) ≤ (cond μ (histAtom ((X).start j) u)).real ((passed) j))
    (tangent : ∀ j < Fintype.card (Terms l) * L₀, ∀ v, (X).start j v < (X).kill v →
    (G) j v < ((Z) j).hit v → μ (histAtom ((G) j) v) ≠ 0 →
    let ρ := cond μ (histAtom ((G) j) v)
    (∫ w, (delay) j w ∂ρ) ≤ (b.C-4)*(B/r) ∧ b.c*(B/r) ≤ ρ.real ((Z) j).occurred)
    (cert : ∀ j < Fintype.card (Terms l) * L₀, ∀ v, v ∈ ((Z) j).occurred →
      ((Z) j).hit v < kill v → μ (histAtom ((Z) j).hit v) ≠ 0 →
      ∀ a, (X).label v ((X).start j v) = some a →
      ∀ F z, supports l.1 F (termCentre l a) z (roundedWeight l a) →
      dist ((Y) v (((Z) j).hit v)) z < 3*r →
      (∀ y ∈ holes, 16*r ≤ dist (z-x) y) →
      f.FirstTransfer P point l A₀ b tm μ β j v (f.scaledWeight l b a)) :
    f.LocalEstimates P point l A₀ b tm μ := by
  refine ⟨csmall,Cbig,tube,tangent,?_⟩
  intro j hj v occ live nz a lab
  obtain ⟨F,z,sup,near,far⟩ := f.inner_location P point l A₀ b tm ready j v occ live lab
  exact f.escape_of_first_transfer P point l A₀ b tm ready μ β j v occ live nz _
    (cert j hj v occ live nz a lab F z sup near far)
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

