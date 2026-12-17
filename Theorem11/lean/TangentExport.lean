import TangentRestartLaw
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

local notation "S₀" => f.searchTime P point l A₀ b tm
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {Ξ : Type*} [MeasurableSpace Ξ]

local notation "err" => ((mT:ℝ)^(0.492:ℝ))

/-- Sufficient data on the actual observed atoms. No input refers to the
conditional mean of the report or the probability of its success. -/
structure ComparisonData (μ : Measure (W)) (β : OccupationBrownian d Ξ)
    (supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop) (J : ℝ) : Prop where
  csmall : b.c ≤ 1
  Cbig : 4 ≤ b.C
  hj : 0 ≤ J
  step : ∀ row z, dist (tick T row z).1 z.1 ≤ J
  sr : E ≤ R
  move : (hScale r:ℝ)*J ≤ r
  spare : 2*hScale r ≤ visitCap f.Cv E
  sep : 2*r^(0.992:ℝ) < 7*B/8
  time : 0 < mT
  margin : r/2 < outerRad
  parent : ∀ j < Fintype.card (Terms l) * L₀, ∀ v, (X).start j v < kill v →
    dist ((Y) v ((X).start j v)) x ≤ 2*R
  directedMass : ∀ j < Fintype.card (Terms l) * L₀, ∀ u, (S₀) j u < kill u →
    f.restartAt P l u ((X).start j u) ((S₀) j u) → μ (histAtom ((S₀) j) u) ≠ 0 →
    r^(-0.0001:ℝ) ≤ (cond μ (histAtom ((S₀) j) u)).real (f.directed P point l A₀ b tm j)
  crossing : ∀ j < Fintype.card (Terms l) * L₀, ∀ v, (G) j v < ((Z) j).hit v →
    μ (histAtom ((G) j) v) ≠ 0 → ∀ a, (X).label v ((X).start j v) = some a →
    ∃ (π : Measure ((W) × Ξ)) (F : Set ((W) × Ξ)) (ε : ℝ) (exit : Ξ → ℕ) (S : Set Ξ),
      IsProbabilityMeasure π ∧ MeasurePreserving Prod.fst π (cond μ (histAtom ((G) j) v)) ∧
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
        ∀ i < k, dist ((pathY) v ((G) j v) + β.path i w) (rad j v a) + err < outerRad
  continuation : ∀ j < Fintype.card (Terms l) * L₀, ∀ v, v ∈ ((Z) j).occurred →
      ((Z) j).hit v < kill v → μ (histAtom ((Z) j).hit v) ≠ 0 →
      ∀ a, (X).label v ((X).start j v) = some a →
      ∀ F z, supports l.1 F (termCentre l a) z (roundedWeight l a) →
      dist ((Y) v (((Z) j).hit v)) z < 3*r →
      (∀ y ∈ holes, 16*r ≤ dist (z-x) y) →
      f.Transfer P point l A₀ b tm μ β j v (f.scaledWeight l b a)

set_option maxHeartbeats 1500000 in
include ready in
theorem local_of_comparisons (μ : Measure (W)) [IsProbabilityMeasure μ]
    (β : OccupationBrownian d Ξ) (J : ℝ)
    (h : f.ComparisonData P point l A₀ b tm μ β supports J) :
    f.LocalEstimates P point l A₀ b tm μ := by
  refine f.local_of_transfer P point l A₀ b tm ready μ β h.csmall h.Cbig ?_ ?_ h.continuation
  · intro j hj v live pos
    exact f.tube_of_relaxed P point l A₀ b tm ready μ J h.hj h.step h.sr h.move h.spare
      h.sep h.time j v live (h.parent j hj v live) pos (fun u _ => h.directedMass j hj u)
  · intro j hj v live pass pos
    obtain ⟨a,lab,_⟩ := (show weightedEligible ((X).label v) L₀ ((X).start j v) from
      weightedStart_eligible j live)
    obtain ⟨π,F,ε,exit,S,pr,walk,bm,mf,bad,track,integ,cost,away,ms,prob,inward⟩ :=
      h.crossing j hj v pass pos a lab
    haveI : IsProbabilityMeasure π := pr
    exact f.tangent_of_comparison P point l A₀ b tm ready μ j v a lab pass pos β π walk bm
      F mf ε bad track exit integ cost away S ms prob h.margin inward

noncomputable def listTrials_of_comparisons (μ : Measure (W)) [IsProbabilityMeasure μ]
    (β : OccupationBrownian d Ξ) (J : ℝ) (ok : f.listReady P point l b supports)
    (h : f.ComparisonData P point l A₀ b tm μ β supports J) :
    ListTrials μ valU ptU (D) l (f.extra P l) M₀ b.H (b.c₀*(R:ℝ)^2/2) b.C b.c (b.factor l.1) :=
  f.actualListTrials P point l A₀ b tm μ ok
    (f.local_of_comparisons P point l A₀ b tm ok μ β J h)
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

