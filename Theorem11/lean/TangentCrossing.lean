import TangentProfile
import TangentCost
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

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {Ξ : Type*} [MeasurableSpace Ξ]

local notation "err" => ((mT:ℝ)^(0.492:ℝ))

/- The coupling is needed only on this gate atom and up to first exit.
The Brownian time bound may be truncated at the exact trial horizon. -/
set_option maxHeartbeats 2200000 in
include ready in
theorem tangent_of_comparison (μ : Measure (W)) [IsProbabilityMeasure μ]
    (j : ℕ) (v : W) (a : Terms l)
    (lab : (X).label v ((X).start j v) = some a)
    (pass : (G) j v < ((Z) j).hit v) (pos : μ (histAtom ((G) j) v) ≠ 0)
    (β : OccupationBrownian d Ξ)
    (π : Measure ((W) × Ξ)) [IsProbabilityMeasure π]
    (walk : MeasurePreserving Prod.fst π (cond μ (histAtom ((G) j) v)))
    (bm : MeasurePreserving Prod.snd π β.law)
    (F : Set ((W) × Ξ)) (mf : MeasurableSet F) (ε : ℝ) (bad : π.real F ≤ ε)
    (track : ∀ p ∉ F, tracksUntil β (pathY) kill (Metric.ball (rad j v a) outerRad)
      ((G) j v) mT p.1 p.2)
    (exit : Ξ → ℕ) (integrable : Integrable (fun w => (exit w:ℝ)/r^2) β.law)
    (cost : (∫ w, (exit w:ℝ)/r^2 ∂β.law) + ε*((mT:ℝ)/r^2) ≤ (b.C-4)*(B/r))
    (away : ∀ w, exit w < mT →
      outerRad + err ≤ dist ((pathY) v ((G) j v) + β.path (exit w) w) (rad j v a))
    (S : Set Ξ) (ms : MeasurableSet S) (prob : b.c*(B/r) + ε ≤ β.law.real S)
    (margin : r/2 < outerRad)
    (inward : ∀ w ∈ S, ∃ k < mT,
      dist ((pathY) v ((G) j v) + β.path k w) (rad j v a) + err ≤ r/2 ∧
      ∀ i < k, dist ((pathY) v ((G) j v) + β.path i w) (rad j v a) + err < outerRad) :
    let ρ := cond μ (histAtom ((G) j) v)
    (∫ w, f.remainder P point l A₀ b tm j w ∂ρ) ≤ (b.C-4)*(B/r) ∧
      b.c*(B/r) ≤ ρ.real ((Z) j).occurred := by
  intro ρ
  let A := histAtom ((G) j) v
  let s := (G) j v
  let z := rad j v a
  let y := (pathY) v s
  have ma := (Set.to_countable A).measurableSet
  have profile := f.gate_profile P point l A₀ b tm ready j v a lab pass
  have close (p : (W) × Ξ) (hp : p ∉ F) (ha : p.1 ∈ A)
      (i : ℕ) (hi : i ≤ gap j p.1) :
      dist ((pathY) p.1 (s+i)) (y + β.path i p.2) ≤ err := by
    obtain ⟨cap,le,same,before,_⟩ := profile p.1 ha
    unfold y s
    rw [← same]
    exact track p hp i (hi.trans cap) ((Nat.add_le_add_left hi _).trans le)
      (fun k hk => Metric.mem_ball.mpr (before k (hk.trans_le hi)).2)
  constructor
  · have key (p : (W) × Ξ) (hp : p ∉ F) (ha : p.1 ∈ A) : gap j p.1 ≤ exit p.2 := by
      by_contra! lt
      obtain ⟨cap,_,_,before,_⟩ := profile p.1 ha
      have hi := (before _ lt).2
      have lo := away _ (lt.trans_le cap)
      have near := close p hp ha _ lt.le
      have tri := dist_triangle_left (y + β.path (exit p.2) p.2) z ((pathY) p.1 (s+exit p.2))
      rw [dist_comm (y + _),dist_comm z] at tri
      change dist ((pathY) p.1 (s+exit p.2)) z < outerRad at hi
      change outerRad + err ≤ dist (y + β.path (exit p.2) p.2) z at lo
      linarith only [tri,hi,lo,near]
    refine le_trans (coupling_cost walk bm A (ae_cond_mem ma) F mf
      (f.remainder P point l A₀ b tm j) _ Integrable.of_finite integrable
      (fun _ => by positivity) ((mT:ℝ)/r^2) ?_ ?_) ?_
    · exact fun u hu => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (profile u hu).1) (sq_nonneg _)
    · exact fun p hp ha => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (key p hp ha)) (sq_nonneg _)
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right bad (by positivity))).trans cost
  · let good := {u : W | u ∈ A → u ∈ ((Z) j).occurred}
    have key (p : (W) × Ξ) (hp : p ∉ F) (_ : p.2 ∉ (∅ : Set Ξ)) (event : p.2 ∈ S) :
        p.1 ∈ good := by
      intro ha
      obtain ⟨k,hk,inBall,all⟩ := inward p.2 event
      obtain ⟨_,_,_,before,after⟩ := profile p.1 ha
      have upper (i) (hi : i ≤ gap j p.1) :
          dist ((pathY) p.1 (s+i)) z ≤ dist (y + β.path i p.2) z + err := by
        rw [add_comm _ err]
        exact (dist_triangle _ (y + β.path i p.2) _).trans (add_le_add (close p hp ha i hi) le_rfl)
      rcases lt_or_ge k (gap j p.1) with lt|le
      · exact absurd ((upper k lt.le).trans inBall) (not_le.mpr (before _ lt).1)
      apply after (le.trans_lt hk)
      rcases le.lt_or_eq with lt|eq
      · exact (upper _ le_rfl).trans_lt (all _ lt)
      · have ib := (upper k eq.ge).trans inBall
        rw [← eq] at ib
        exact ib.trans_lt margin
    have est := coupling_lower walk bm good (Set.to_countable good).measurableSet
      S ∅ ms MeasurableSet.empty F key
    rw [measureReal_empty,add_zero] at est
    exact le_trans (by linarith only [est,bad,prob] : b.c*(B/r) ≤ ρ.real good)
      (cond_real_mono_on μ ma pos (fun u hu => hu.2 hu.1))
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

