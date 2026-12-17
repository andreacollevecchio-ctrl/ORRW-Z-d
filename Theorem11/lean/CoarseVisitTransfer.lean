import CoarseHistoryTiles
import CoarseContinuationFit
import TangentGateAssembly
import FixedRateCoarseTransfer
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
variable (A₀ : ℝ) (b : f.WeightConstants)
variable (tm : f.Timing P point l A₀ b)
local notation "X" => f.observedList P point l A₀ b tm
local notation "Z" => f.observedInner P point l A₀ b tm
variable {supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop}
    (ready : f.listReady P point l b supports)
local notation "pathY" => policyPath T i R N x (f.tests R x) P
local notation "holes" => (Finset.image (fun z => z-x) (slotSet U (Prod.fst (Prod.snd l))))
local notation "kill" => (ObservedWeightedTrials.kill (X))

variable {Ξ : Type} [MeasurableSpace Ξ]

/-- The support witness supplied to RemainingLeg need not use the original
point from the readiness proof. At *any* eligible start the comparison
event has positive mass, so its time-zero test forces the parent bound. -/
theorem coarse_start_of_support {rateQ : Cell d → ℝ≥0} {F : Finset U}
    {u z y : Cell d} {price ell : ℝ} (β : OccupationBrownian d Ξ)
    (compatible : β.rate = rateQ) (pos : 0 < price)
    (sup : CoarseSupportAt rateQ x R F ell u z price)
    (near : dist y z < 3*ell) :
    ‖y-x‖ ≤ 1.85*R := by
  obtain ⟨t,_,_,prob⟩ := sup.2.2 Ξ _ β compatible
  have h := pos.trans_le (prob y (Metric.mem_closedBall.mpr near.le))
  have nonempty : {w | coarseEscapeEvent β x R F ell t y w}.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro empty
    rw [empty,measureReal_empty] at h
    exact lt_irrefl _ h
  obtain ⟨w,hw⟩ := nonempty
  have path : coarseEscapeEvent β x R F ell t y w := hw
  simpa only [Nat.cast_zero,β.zero,add_zero] using (path.1 0 (Nat.zero_le _)).1

/-- Pay the failure from the minimum positive grid weight. The factor
is applied after rounding. -/
theorem coarse_rounded_loss (tag : l.1 = none) (half : b.factor none = 1/2)
    (ok : f.listReady P point l b supports) {J : ℝ} (fit : f.CoarseFit R l.1 J)
    (a : Terms l) :
    0 < roundedWeight l a ∧
      f.scaledWeight l b a + ((4*R^2:ℕ):ℝ)^(-6:ℝ) ≤ roundedWeight l a := by
  have low : 1/((2*f.g.holes+2:ℕ):ℝ) ≤ roundedWeight l a := (ok.1 a).1
  refine ⟨lt_of_lt_of_le (by positivity) low,?_⟩
  unfold scaledWeight
  rw [tag,half]
  linarith only [low,fit.loss]

variable [MeasurableSpace L] (ν : Measure (Rows I L)) (β : OccupationBrownian d Ξ)
local notation "μ" => iid ν (N+1+(hScale (R:ℝ)+1))

set_option maxHeartbeats 1600000 in
/-- Fixed-rate transfer on the list clock. In particular the region and
the clock do not depend on a future choice of successful escape event. -/
theorem coarse_remaining_of_comparison {rateQ : Cell d → ℝ≥0} (par : FineEscapeParams)
    (compatible : β.rate = rateQ) (tag : l.1 = none) (half : b.factor none = 1/2)
    (c₀ : b.c₀ = 1/50) (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par))
    {J : ℝ} (fit : f.CoarseFit R l.1 J)
    (cmp : StoppedOccupationComparison (μ) (fun t w => policyHist R w t) (pathY)
      kill (coarseRegion R r holes) E R β) :
    f.RemainingLeg P point l A₀ b tm ν β
      (fun a F j z w => f.escapeSupportAt rateQ R x par a F j z w ∧
        ∀ k h, l.2.1 k = some h → h ∈ F) := by
  intro j _ v _ _ _ a _ F z support near clear
  obtain ⟨sup,listed⟩ := support
  have coarse : CoarseSupportAt rateQ x R F r (termCentre l a).val z (roundedWeight l a) := by
    rw [tag] at sup ⊢
    exact sup
  obtain ⟨pos,loss⟩ := f.coarse_rounded_loss P point l b tag half ok fit a
  let y := (Y) v (((Z) j).hit v)
  have start : y-x ∈ coarseRegion R r holes := by
    have first := coarse_start_of_support β compatible pos coarse near
    refine ⟨first.trans (by linarith only [Nat.cast_nonneg (α:=ℝ) R]),?_⟩
    intro u hu
    have tri := dist_triangle (z-x) (y-x) u
    rw [dist_sub_right,dist_comm z y] at tri
    change dist y z < 3*r at near
    linarith only [clear u hu,tri,near,tm.scale]
  exact f.transfer_of_coarse_support_at P point l A₀ b tm (μ) β compatible j v a F z
    (f.scaledWeight l b a) listed coarse near (coarseRegion R r holes) kill
    (fun _ => le_rfl) cmp start (fun _ bound avoid => ⟨bound,avoid⟩) fit.upper
    fit.error fit.margin fit.interior (by rw [c₀]; exact fit.reward) loss

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
