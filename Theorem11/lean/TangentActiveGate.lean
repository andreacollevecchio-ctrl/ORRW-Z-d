import TangentGateSupply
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

/-- Comparison in the translated coordinates of the trial lemma.
The gate may coincide with the inner stopping time. Only list kill must
still be strictly in the future at the conditioning atom. -/
def ActiveGateMotion : Prop :=
  ∀ (j : ℕ) (v : W), (G) j v < kill v →
    (μ₀) (histAtom ((G) j) v) ≠ 0 → ∀ a, (X).label v ((X).start j v) = some a →
    let s := (G) j v
    let p := (Y) v ((X).start j v)
    let u := (termCentre l a).val
    let V := fun w k => u + ((Y) w k - p)
    let z := u + (63*r/4) • f.direction (R:=R) point l a
    (∀ w ∈ histAtom ((G) j) v, (G) j w = s ∧ (Y) w ((X).start j w) = p ∧
      (X).label w ((X).start j w) = some a ∧ V w s = V v s) ∧
    ∃ (π : Measure ((W) × Ξ)) (F : Set ((W) × Ξ)),
      IsProbabilityMeasure π ∧ MeasurePreserving Prod.fst π (cond (μ₀) (histAtom ((G) j) v)) ∧
      MeasurePreserving Prod.snd π β.law ∧ MeasurableSet F ∧ π.real F ≤ r^(-10:ℝ) ∧
      ∀ q ∉ F, ∀ k ≤ mT, s+k ≤ kill q.1 →
        (∀ i < k, dist (V q.1 (s+i)) z < 63*r/4) →
        dist (V q.1 (s+k)) (V q.1 s + β.path k q.2) < r^(0.986:ℝ)

set_option maxHeartbeats 2300000 in
theorem active_gate_of_tiles (lat : TableInLattice T f.e) (enum : f.Enumerates R x U)
    (rateQ : Cell d → ℝ≥0) (par : FineEscapeParams)
    (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par))
    (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (m₀ : ℕ) (fit : f.TrialFit R l.1 A₀ J m₀)
    (run : TiledMotion T ν R J f.tilePrice f.K m₀ β) :
    f.ActiveGateMotion P point l A₀ b tm ν β := by
  intro j v active mass a lab s p u V z
  constructor
  · intro w hw
    obtain ⟨time,take⟩ := atom_take_eq ((G) j) hw
    obtain ⟨hist,_⟩ := f.gate_facts P point l A₀ b tm j v w hw
    have eq : (X).start j w = (X).start j v := congrArg Prod.fst hist
    have pref := prefix_of_hist ((X).clockRules j).1
      (fun w => (show (X).start j w ≤ (X).kill w from weightedStart_le j).trans
        ((X).killBound w)) (w:=w) (v:=v) hist
    refine ⟨time,?_,?_,?_⟩
    · unfold p absoluteCell
      rw [eq,take_eq_of_prefix pref]
    · rw [eq,(X).labelKnown _ w v pref,lab]
    · unfold V s absoluteCell
      rw [take]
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
  obtain ⟨_,π,prob,walk,bm,F,mf,bad,track⟩ := run i N x _ P kill observed bound (Metric.ball (rad j v a) (63*r/4))
    (center j v a) (2*R) r (hScale r) mT fit.time.large fit.upper
    (f.tangent_parent_ball P point l A₀ b tm rateQ par ok fit.tiles.small j v a lab)
    (by linarith only [fit.tiles.parent,Nat.cast_nonneg (α:=ℝ) R]) tm.scale fit.logR hw
    (hScale_pos (zero_lt_one.trans_le tm.scale)) fit.time.tile fit.price ball
    (f.tangent_trace_tiles P point l A₀ b tm rateQ par ok enum lat J hj step fit.tiles
      _ (.inr ⟨le_rfl,fit.full⟩) j v a lab)
    ((G) j) (f.gate_rule P point l A₀ b tm j) v active mass

  refine ⟨π,F,prob,walk,bm,mf,bad.trans fit.time.failure,?_⟩
  intro q hq k le live before
  have inside (i : ℕ) (lt : i < k) :
      (pathY) q.1 (s+i) ∈ Metric.ball (rad j v a) (63*r/4) := by
    have h := before i lt
    unfold V z at h
    rw [dist_add_left] at h
    change dist ((Y) q.1 (s+i)-x) (center j v a-x) < 63*r/4
    rw [dist_sub_right,← dist_sub_right _ _ p]
    change dist ((Y) q.1 (s+i)-p) (p + (63*r/4) • f.direction (R:=R) point l a - p) < _
    rwa [add_sub_cancel_left]
  have close := (track q hq k le live inside).trans_lt fit.time.error
  change dist ((Y) q.1 (s+k)-x) ((Y) q.1 s-x+β.path k q.2) < _ at close
  rw [show (Y) q.1 s-x+β.path k q.2 = (Y) q.1 s+β.path k q.2-x by abel,dist_sub_right] at close
  unfold V
  rw [add_assoc u ((Y) q.1 s-p) (β.path k q.2),dist_add_left,show (Y) q.1 s-p+β.path k q.2 =
    (Y) q.1 s+β.path k q.2-p by abel,dist_sub_right]
  exact close

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
