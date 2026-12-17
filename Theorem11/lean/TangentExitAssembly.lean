import TangentExitGate
import DirectedComparison

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling.TangentExit
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Arithmetic for an estimate with timeout still included. No disjointness
is needed. The extra c pays for the comparison error even at the full cap. -/
theorem Fits.subtract_timeout {A r c u p t : ℝ} (fit : Fits d A r)
    (large : 1 ≤ c*r) (budget : 2*c + 10/A ≤ u)
    (combined : u*(width r/r) ≤ p + t) (debit : t ≤ (10/A)*(width r/r)) :
    c*(width r/r) + (cap A r:ℝ)^(-6:ℝ) ≤ p := by
  have one : 1 ≤ r := by linarith only [fit.1]
  have rp := zero_lt_one.trans_le one
  have wb : 1 ≤ width r := Real.one_le_rpow one (by norm_num)
  have ep : 0 ≤ (cap A r:ℝ)^(-6:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have cm : r^2 ≤ (cap A r:ℝ) := (le_mul_of_one_le_left (sq_nonneg r) fit.2.1).trans
    (Nat.le_ceil _)
  have small : (cap A r:ℝ)^(-6:ℝ) ≤ c*(width r/r) := by
    apply le_of_mul_le_mul_right _ (show 0 < r^2 by positivity)
    refine (mul_le_mul_of_nonneg_left cm ep).trans ((error_payment fit.cap_one le_rfl).trans ?_)
    have eq : c*(width r/r)*r^2 = c*r*width r := by
      field_simp
      ring
    rw [eq]
    exact one_le_mul_of_one_le_of_one_le large wb
  have pos := div_nonneg (zero_le_one.trans wb) rp.le
  linarith only [small,combined,debit,mul_le_mul_of_nonneg_right budget pos]

end ORRW.Theorem11.Coupling.TangentExit

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace Family
open Tangent TangentExit
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ} {x : Cell d}
    (f : Family d) (P : CoverPolicy T i R N x (f.tests R x))
    {U : Finset (Cell d)} {n : ℕ} (point : Cell d → Fin n → Cell d)
    (l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2))
local notation "W" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "D" => f.test P U (Prod.fst l)
local notation "E" => f.scale R (Prod.fst l)
local notation "Y" => absoluteCell P
local notation "r" => (↑(E) : ℝ)
local notation "B" => (Real.rpow (r) (0.999:ℝ))
variable (A₀ : ℝ) (b : f.WeightConstants)
local notation "L₀" => (ORRW.ControllerTriggers.Test.spend (D))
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

local notation "rad" => (fun j v a => center j v a - x)

/-- One parent cutoff for all coarse and fine tags, for fixed A₀ and
positive comparison coefficient. -/
theorem tangent_exit_scales (hd : 4 ≤ d) (ha : 1 ≤ A₀) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, ∀ tag, Fits d A₀ (f.scale R tag) ∧ 1 ≤ c*(f.scale R tag:ℝ) := by
  have big : ∀ᶠ n : ℕ in atTop, 1/c ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((fits_eventually_nat d ha).and big)
  filter_upwards [f.entrance_tags (by omega : 1 ≤ d) M] with R size
  intro tag
  obtain ⟨ok,le⟩ := hM _ (size tag).1
  exact ⟨ok,by rw [mul_comm]; exact (div_le_iff₀ hc).mp le⟩

variable [MeasurableSpace L]
    {Ξ : Type*} [MeasurableSpace Ξ]

local notation "err" => ((mT:ℝ)^(0.492:ℝ))

/- Consumer assembly only. The walk coupling, combined inward-plus-timeout
mass and post-hit continuation remain inputs of the parallel arguments. -/
set_option maxHeartbeats 2200000 in
include ready in
theorem afterEntrance_of_tangent_exit (μ : Measure (W)) (β : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) (fit : Fits d A₀ r) (large : 1 ≤ b.c*r) (hC : 14 ≤ b.C)
    (u : ℝ) (budget : 2*b.c + 10/A₀ ≤ u)
    (couple : ∀ j < Fintype.card (Terms l) * L₀, ∀ v, (G) j v < ((Z) j).hit v →
      μ (histAtom ((G) j) v) ≠ 0 → ∀ a, (X).label v ((X).start j v) = some a →
      ∃ (π : Measure ((W) × Ξ)) (F : Set ((W) × Ξ)),
        IsProbabilityMeasure π ∧ MeasurePreserving Prod.fst π (cond μ (histAtom ((G) j) v)) ∧
        MeasurePreserving Prod.snd π β.law ∧ MeasurableSet F ∧ π.real F ≤ (mT:ℝ)^(-6:ℝ) ∧
        ∀ p ∉ F, tracksUntil β (pathY) kill (Metric.ball (rad j v a) outerRad)
          ((G) j v) mT p.1 p.2)
    (combined : ∀ y z : Cell d, 7*B/8 ≤ 63*r/4 - dist y z →
      63*r/4 - dist y z ≤ 9*B/8 → ∃ S : Set Ξ, MeasurableSet S ∧
      u*(B/r) ≤ β.law.real S +
        β.law.real {w | ∀ i < mT, dist (y + β.path i w) z + err < outerRad} ∧
      ∀ w ∈ S, ∃ k < mT, dist (y + β.path k w) z + err ≤ r/2 ∧
        ∀ i < k, dist (y + β.path i w) z + err < outerRad)
    (continuation : ∀ j < Fintype.card (Terms l) * L₀, ∀ v, v ∈ ((Z) j).occurred →
      ((Z) j).hit v < kill v → μ (histAtom ((Z) j).hit v) ≠ 0 →
      ∀ a, (X).label v ((X).start j v) = some a →
      ∀ F z, supports l.1 F (termCentre l a) z (roundedWeight l a) →
      dist ((Y) v (((Z) j).hit v)) z < 3*r →
      (∀ y ∈ holes, 16*r ≤ dist (z-x) y) →
      f.Transfer P point l A₀ b tm μ β j v (f.scaledWeight l b a)) :
    f.AfterEntrance P point l A₀ b tm μ β supports := by
  refine ⟨?_,continuation⟩
  intro j hj v pass pos a lab
  let y := (pathY) v ((G) j v)
  let z := rad j v a
  obtain ⟨π,F,ip,walk,bm,mf,bad,track⟩ := couple j hj v pass pos a lab
  obtain ⟨lo,hi⟩ := f.gate_tangent_depth P point l A₀ b tm ready j v a lab pass
  obtain ⟨S,ms,prob,inward⟩ := combined y z lo hi
  have tout := f.gate_timeout P point l A₀ b tm ready j v a lab pass β hd fit
  have net := fit.subtract_timeout large budget prob tout.2.2
  obtain ⟨ig,cost,away⟩ := f.gate_exit_inputs P point l A₀ b tm ready j v a lab pass β
    hd fit hC (le_refl ((mT:ℝ)^(-6:ℝ)))
  exact ⟨π,F,(mT:ℝ)^(-6:ℝ),TangentExit.exitTime β (y-z) A₀ r,S,ip,walk,bm,mf,bad,
    track,ig,cost,away,ms,net,inward⟩

end Family
end ORRW.Theorem11.Coupling.OuterEntrance


