import DirectedComparison
import EscapeUniformity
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

local notation "S₀" => f.searchTime P point l A₀ b tm
local notation "err" => ((mT:ℝ)^(0.492:ℝ))

theorem ready_centre_at_rate (rateQ : Cell d → ℝ≥0) (par : FineEscapeParams)
    (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par)) (a : Terms l) :
    dist (termCentre l a).val x ≤ 1.8*R := by
  obtain ⟨_,_,flags,tracked,_,_,geo,cert⟩ := ok
  have sup := cert a
  have mem := tracked (geo.centres a)
  cases htag : l.1 with
  | none =>
    rw (occs := .pos [1]) [htag] at sup
    exact sup.2.1
  | some tag =>
    rw [htag] at mem
    have yes : f.eligible R x (some tag) (termCentre l a).val :=
      (Finset.mem_filter.mp mem).2
    have bound : ‖(termCentre l a).val-x‖ ≤ (f.g.theta tag-2*f.g.ξ)*R := yes.2
    rw [dist_eq_norm]
    exact bound.trans (mul_le_mul_of_nonneg_right
      (by linarith only [(f.g.range tag).2,f.g.pos]) (Nat.cast_nonneg _))

theorem ready_parent_at_rate (rateQ : Cell d → ℝ≥0) (par : FineEscapeParams)
    (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par)) (small : r ≤ 0.2*R)
    (j : ℕ) (u : W) (live : (X).start j u < kill u) :
    dist ((Y) u ((X).start j u)) x ≤ 2*R := by
  obtain ⟨a,lab,_⟩ := (show weightedEligible ((X).label u) L₀ ((X).start j u) from
    weightedStart_eligible j live)
  have ep := zero_lt_one.trans_le tm.scale
  have near : dist ((Y) u ((X).start j u)) (termCentre l a).val < r :=
    Metric.mem_ball.mp ((f.same_visits P point l ok ep u _ a).mp lab)
  have centre := f.ready_centre_at_rate P point l b rateQ par ok a
  exact (dist_triangle _ (termCentre l a).val _).trans (by linarith only [near,small,centre])
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {Ξ : Type*} [MeasurableSpace Ξ]

/-- Uniformly over every positive live search history of a ready list. -/
theorem directed_at_search_at_rate (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (J : ℝ) (input : f.EntranceInputs T ν R J)
    (rateQ : Cell d → ℝ≥0) (par : FineEscapeParams) (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par))
    (j : ℕ) (u : W) (live : (S₀) j u < kill u)
    (positive : iid ν (N+1+(hScale (R:ℝ)+1)) (histAtom ((S₀) j) u) ≠ 0) :
    r^(-0.0001:ℝ) ≤ (cond (iid ν (N+1+(hScale (R:ℝ)+1))) (histAtom ((S₀) j) u)).real
      (f.directed P point l A₀ b tm j) := by
  have restart := (f.search_bounds P point l A₀ b tm j u).2.2 live
  exact f.directed_mass P point l A₀ b tm ok ν (input.flight l.1) J input.hj input.step
    (input.smaller l.1) (input.sizes l.1).move j u live restart
    (f.ready_parent_at_rate P point l A₀ b tm rateQ par ok (input.inside l.1) j u (restart.1.trans_lt live))
    positive

/-- Transfer from the search clock back to the actual eligible start.
Includes interruption during the search and during the directed leg. -/
theorem entrance_at_start_at_rate (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (J : ℝ) (input : f.EntranceInputs T ν R J)
    (rateQ : Cell d → ℝ≥0) (par : FineEscapeParams) (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par))
    (ha : 0 < A₀) (j : ℕ) (u : W) (live : (X).start j u < kill u)
    (positive : iid ν (N+1+(hScale (R:ℝ)+1)) (histAtom ((X).start j) u) ≠ 0) :
    r^(-0.0001:ℝ) ≤ (cond (iid ν (N+1+(hScale (R:ℝ)+1))) (histAtom ((X).start j) u)).real
      (f.entrancePass P point l A₀ b tm j) := by
  have size := input.sizes l.1
  have ep := zero_lt_one.trans_le tm.scale
  exact f.tube_of_relaxed P point l A₀ b tm ok _ J input.hj input.step (input.smaller l.1)
    (f.search_moves l J size) size.spare size.sep (Nat.ceil_pos.mpr (by positivity)) j u live
    (f.ready_parent_at_rate P point l A₀ b tm rateQ par ok (input.inside l.1) j u live) positive
    (fun v _ al _ pos => f.directed_at_search_at_rate P point l A₀ b tm ν J input rateQ par ok j v al pos)

set_option maxHeartbeats 1200000 in
theorem comparisons_after_entrance_at_rate (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (J : ℝ) (input : f.EntranceInputs T ν R J)
    (rateQ : Cell d → ℝ≥0) (par : FineEscapeParams) (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par))
    (ha : 0 < A₀) (hc : b.c ≤ 1) (hC : 4 ≤ b.C)
    (β : OccupationBrownian d Ξ)
    (rest : f.AfterEntrance P point l A₀ b tm (iid ν (N+1+(hScale (R:ℝ)+1))) β supports) :
    f.ComparisonData P point l A₀ b tm (iid ν (N+1+(hScale (R:ℝ)+1))) β supports J := by
  have size := input.sizes l.1
  have ep := zero_lt_one.trans_le tm.scale
  exact ⟨hc,hC,input.hj,input.step,input.smaller l.1,f.search_moves l J size,
    size.spare,size.sep,Nat.ceil_pos.mpr (by positivity),size.margin,
    fun j _ u live => f.ready_parent_at_rate P point l A₀ b tm rateQ par ok (input.inside l.1) j u live,
    fun j _ u live _ pos => f.directed_at_search_at_rate P point l A₀ b tm ν J input rateQ par ok j u live pos,
    rest.crossing,rest.continuation⟩
end Family
end ORRW.Theorem11.Coupling.OuterEntrance
