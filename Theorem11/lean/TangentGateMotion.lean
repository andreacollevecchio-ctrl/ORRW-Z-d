import TangentGatePosition
import TangentLocalMotion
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


variable [MeasurableSpace L]
    (ν : Measure (Rows I L)) {Ξ : Type} [MeasurableSpace Ξ] (β : OccupationBrownian d Ξ)
local notation "μ₀" => iid ν (N+1+(hScale (R:ℝ)+1))

/-- Both the full manuscript radius and the actual smaller stopping
radius are supported. The same comparison works at every smaller radius. -/
def GateMotion : Prop :=
  (mT:ℝ)^(-6:ℝ) ≤ r^(-10:ℝ) ∧ (mT:ℝ)^(0.492:ℝ) < r^(0.986:ℝ) ∧
  ∀ (j : ℕ) (v : W), (G) j v < ((Z) j).hit v →
    (μ₀) (histAtom ((G) j) v) ≠ 0 → ∀ a, (X).label v ((X).start j v) = some a →
    let d₀ := dist ((pathY) v ((G) j v)) (rad j v a)
    (7*B/8 ≤ 63*r/4-d₀ ∧ 63*r/4-d₀ ≤ 9*B/8 ∧ r/2 < d₀ ∧ d₀ < outerRad) ∧
    AtomRetry P ν kill (Metric.ball (rad j v a) (63*r/4)) ((G) j) v mT ∧
    AtomTrack P ν kill (Metric.ball (rad j v a) (63*r/4)) ((G) j) v mT β

set_option maxHeartbeats 1700000 in
theorem gate_motion_of_tiles (lat : TableInLattice T f.e) (enum : f.Enumerates R x U)
    (rateQ : Cell d → ℝ≥0) (par : FineEscapeParams)
    (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par))
    (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (m₀ : ℕ) (fit : f.TrialFit R l.1 A₀ J m₀)
    (run : TiledMotion T ν R J f.tilePrice f.K m₀ β) :
    f.GateMotion P point l A₀ b tm ν β := by
  refine ⟨fit.time.failure,fit.time.error,?_⟩
  intro j v pass mass a lab d₀
  refine ⟨f.gate_radius_bounds P point l A₀ b tm ok j v a lab pass,?_⟩
  have active := pass.trans_le (f.gate_order P point l A₀ b tm j v).2.2
  have observed : ProposalStoppingRule kill := f.list_observed P U ptU l
  have bound : ∀ w, kill w ≤ N+1+(hScale (R:ℝ)+1) :=
    fun w => (f.kill_bound P point l w).trans (Nat.le_add_right ..)
  have hw : (hScale r:ℝ) ≤ r := by
    linarith only [fit.time.width,tm.scale,mul_nonneg hj (Nat.cast_nonneg (α:=ℝ) (hScale r))]
  have ball (y : Cell d) (hy : y-x ∈ Metric.ball (rad j v a) (63*r/4)) :
      dist y (center j v a) ≤ 16*r := by
    change dist (y-x) (center j v a-x) < 63*r/4 at hy
    rw [dist_sub_right] at hy
    linarith only [hy,tm.scale]
  exact run i N x _ P kill observed bound (Metric.ball (rad j v a) (63*r/4))
    (center j v a) (2*R) r (hScale r) mT fit.time.large fit.upper
    (f.tangent_parent_ball P point l A₀ b tm rateQ par ok fit.tiles.small j v a lab)
    (by linarith only [fit.tiles.parent,Nat.cast_nonneg (α:=ℝ) R]) tm.scale fit.logR hw
    (hScale_pos (zero_lt_one.trans_le tm.scale)) fit.time.tile fit.price ball
    (f.tangent_trace_tiles P point l A₀ b tm rateQ par ok enum lat J hj step fit.tiles
      _ (.inr ⟨le_rfl,fit.full⟩) j v a lab)
    ((G) j) (f.gate_rule P point l A₀ b tm j) v active mass

/-- Restrict the preceding coupling to the strict pre-exit conditions
in AfterEntrance.crossing. No additional exceptional event. -/
theorem gate_tracking (motion : f.GateMotion P point l A₀ b tm ν β)
    (j : ℕ) (v : W) (pass : (G) j v < ((Z) j).hit v)
    (mass : (μ₀) (histAtom ((G) j) v) ≠ 0) (a : Terms l)
    (lab : (X).label v ((X).start j v) = some a) :
    ∃ (π : Measure ((W) × Ξ)) (F : Set ((W) × Ξ)),
      IsProbabilityMeasure π ∧ MeasurePreserving Prod.fst π (cond (μ₀) (histAtom ((G) j) v)) ∧
      MeasurePreserving Prod.snd π β.law ∧ MeasurableSet F ∧ π.real F ≤ (mT:ℝ)^(-6:ℝ) ∧
      ∀ p ∉ F, tracksUntil β (pathY) kill (Metric.ball (rad j v a) outerRad)
        ((G) j v) mT p.1 p.2 := by
  obtain ⟨π,prob,hfst,hsnd,F,mf,small,track⟩ := (motion.2.2 j v pass mass a lab).2.2
  refine ⟨π,F,prob,hfst,hsnd,mf,small,?_⟩
  intro p hp t le live inside
  exact track p hp t le live (fun i hi => Metric.ball_subset_ball
    (sub_le_self _ (by positivity)) (inside i hi))

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
