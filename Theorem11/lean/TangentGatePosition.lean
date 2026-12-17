import TangentScaleSelection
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


include ready in
theorem tangent_unit (a : Terms l) (ep : 0 < r) :
    ‖f.direction (R:=R) point l a‖ = 1 := by
  obtain ⟨_,_,_,_,_,_,geo,_⟩ := ready
  unfold direction
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm]
  have radius : dist (termPoint ptU l a) (termCentre l a).val = 16*r := geo.sphere a
  rw [radius,inv_mul_cancel₀ (by positivity)]

set_option maxHeartbeats 1100000 in
include ready in
/-- At a live gate the observed entrance tests force the manuscript
starting interval for the radial Brownian estimates. -/
theorem gate_radius_bounds (j : ℕ) (v : W) (a : Terms l)
    (lab : (X).label v ((X).start j v) = some a)
    (pass : (G) j v < ((Z) j).hit v) :
    let d₀ := dist ((pathY) v ((G) j v)) (rad j v a)
    7*B/8 ≤ 63*r/4-d₀ ∧ 63*r/4-d₀ ≤ 9*B/8 ∧ r/2 < d₀ ∧ d₀ < outerRad := by
  intro d₀
  let t := (X).start j v
  let s := (G) j v
  let p := (Y) v t
  let y := p + B • f.direction (R:=R) point l a
  let z := center j v a
  let u := (Y) v s
  have ep := zero_lt_one.trans_le tm.scale
  have bp := Real.rpow_pos_of_pos ep (0.999:ℝ)
  have sm : B ≤ r := (Real.rpow_le_rpow_of_exponent_le tm.scale
    (by norm_num : (0.999:ℝ) ≤ 1)).trans (Real.rpow_one _).le
  have eqd : d₀ = dist u z := dist_sub_right u z x
  have near : dist u y ≤ B/8 := by
    obtain ⟨k,st,eq⟩ := f.gate_ready P point l A₀ b v t pass
    change s = k+mB at eq
    have kp := st.1
    have mp : 0 < mB := Nat.ceil_pos.mpr (pow_pos bp 2)
    have no := (firstRecordTick_spec ((q).ended v t) ((q).kill v)).2.1 s pass
    exact le_of_not_gt fun gt => no ⟨by omega,.inr (.inl (.inr
      ⟨k,by omega,st,.inr (.inl ⟨eq,a,lab,gt⟩)⟩))⟩
  have length : dist z y = 63*r/4-B := by
    unfold z y p t tangentCentre
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,f.tangent_unit P point l b ready a ep,
      mul_one,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  rw [eqd]
  have sides := (f.before_cut P point l A₀ b tm j v a lab pass _ le_rfl pass).2
  refine ⟨?_,?_,sides⟩
  · linarith only [dist_triangle_right u z y,near,length,dist_comm y z]
  · linarith only [dist_triangle_left z y u,near,length,dist_comm u z,dist_comm y u]

variable (rateQ : Cell d → ℝ≥0) (par : FineEscapeParams)
    (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par))

include ok in
theorem tangent_parent_ball (small : 33*r ≤ 0.2*R)
    (j : ℕ) (v : W) (a : Terms l) (lab : (X).label v ((X).start j v) = some a)
    (y : Cell d) (inside : y ∈ Metric.ball (rad j v a) (63*r/4)) : ‖y‖ ≤ 2*R := by
  let p := (Y) v ((X).start j v)
  let u := (termCentre l a).val
  let z := center j v a
  have ep := zero_lt_one.trans_le tm.scale
  have near : dist p u < r := Metric.mem_ball.mp
    ((f.same_visits P point l ok ep v _ a).mp lab)
  have base : dist u x ≤ 1.8*R := f.ready_centre_at_rate P point l b rateQ par ok a
  have reach : dist z p = 63*r/4 := by
    unfold z tangentCentre p
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,f.tangent_unit P point l b ok a ep,
      mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have within : dist y (z-x) < 63*r/4 := inside
  have bound := norm_sub_norm_le y (z-x)
  rw [← dist_eq_norm,← dist_eq_norm] at bound
  linarith only [dist_triangle z p x,dist_triangle p u x,within,reach,near,base,
    small,bound,ep]

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
