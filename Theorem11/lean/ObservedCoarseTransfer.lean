import ObservedEscapeShadow
import TangentCertificate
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

variable [MeasurableSpace L]
    {Ξ : Type} [MeasurableSpace Ξ]

local notation "passed" => f.entrancePass P point l A₀ b tm
local notation "delay" => f.remainder P point l A₀ b tm
variable (μ : Measure (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L)) (β : OccupationBrownian d Ξ)

theorem measurable_coarse_event (c : Cell d) (F : Finset U) (ell : ℝ) (t : ℕ) (y : Cell d) :
    MeasurableSet {w | coarseEscapeEvent β c R F ell t y w} := by
  unfold coarseEscapeEvent
  rw [Set.setOf_and]
  apply MeasurableSet.inter
  · simp only [Set.setOf_forall,Set.setOf_and]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.inter
      (measurableSet_le (((measurable_const.add (β.measurablePath _)).sub
        measurable_const).norm) measurable_const) ?_
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((measurable_const.add (β.measurablePath _)).dist measurable_const)
  · simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_le
        ((measurable_const.add (β.measurablePath _)).sub measurable_const).norm measurable_const

local notation "horizon" => (4*R^2 : ℕ)
local notation "err" => ((horizon:ℝ)^(0.492:ℝ))

set_option maxHeartbeats 1200000 in
theorem transfer_of_coarse_support (j : ℕ) (v : W) (a : Terms l)
    (F : Finset U) (z : Cell d) (price : ℝ)
    (listed : ∀ k u, l.2.1 k = some u → u ∈ F)
    (sup : CoarseSupport x R F r (termCentre l a).val z (roundedWeight l a))
    (near : dist ((Y) v (((Z) j).hit v)) z < 3*r)
    (region : Set (Cell d)) (τ : (W) → ℕ) (later : ∀ w, kill w ≤ τ w)
    (cmp : StoppedOccupationComparison μ (fun t w => policyHist R w t) (pathY) τ region E R β)
    (start : (pathY) v (((Z) j).hit v) ∈ region)
    (inside : ∀ q, ‖q‖ ≤ 1.9*R → avoidsAt holes (5*r) q → q ∈ region)
    (fit : (E)^2 ≤ horizon) (he : err ≤ r) (mar : 1.85*R+err ≤ 1.9*R)
    (interior : 0.8*R+err < R) (reward : b.c₀*(R:ℝ)^2/2 ≤ (R:ℝ)^2/25-1)
    (cost : price + (horizon:ℝ)^(-6:ℝ) ≤ roundedWeight l a) :
    f.Transfer P point l A₀ b tm μ β j v price := by
  obtain ⟨t,lo,hi,prob⟩ := sup.2.2 Ξ _ β
  let y := (Y) v (((Z) j).hit v)
  have ht : t ≤ horizon := by
    have h : (t:ℝ) ≤ 4*(R:ℝ)^2 := by nlinarith
    exact_mod_cast h
  refine ⟨region,τ,horizon,{w | coarseEscapeEvent β x R F r t y w},later,cmp,start,fit,
    le_rfl,measurable_coarse_event β x F _ t y,Or.inl ⟨t,∅,ht,MeasurableSet.empty,?_,?_⟩⟩
  · simpa using cost.trans (prob y (Metric.mem_closedBall.mpr near.le))
  · intro w hw _
    exact shadow_of_coarse_event listed (zero_lt_one.trans_le tm.scale) he mar interior reward
      inside lo (show coarseEscapeEvent β x R F r t y w from hw)
end Family
end ORRW.Theorem11.Coupling.OuterEntrance
