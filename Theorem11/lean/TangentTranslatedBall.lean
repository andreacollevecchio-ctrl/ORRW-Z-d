import TangentFullRadius
import FixedRateEntrance
import TangentWindowCore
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


open private policy_cell_in_lattice from ControllerTracePacking

theorem translated_lattice {u v w : Cell d} (hu : u ∈ f.lattice) (hv : v ∈ f.lattice)
    (hw : w ∈ f.lattice) : u + (v-w) ∈ f.lattice := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b',hb⟩ := hv
  obtain ⟨c,hc⟩ := hw
  exact ⟨a+(b'-c), by rw [map_add,map_sub,ha,hb,hc,latticePoint_add,latticePoint_sub]⟩

theorem trial_cell_lattice (lat : TableInLattice T f.e) (w : W) (t : ℕ) :
    (Y) w t ∈ f.lattice := policy_cell_in_lattice T f.e lat i R N x (f.tests R x) P _

/-- The buffer in the actual stopping rule gives strict forbidden-ball
clearance without any lower bound on nonzero lattice spacings. -/
theorem buffered_translation {u z y p : Cell d} {ℓ : ℝ} (one : 1 ≤ ℓ)
    (sphere : dist z u = 16*ℓ) (start : dist p u < ℓ)
    (inside : dist y (p+(63*ℓ/4) • ((16*ℓ)⁻¹ • (z-u))) < 63*ℓ/4-2*ℓ^(0.992:ℝ)) :
    dist y (u+(y-p)) < ℓ ∧ dist (u+(y-p)) z < 16*ℓ-1/ℓ^2 ∧
    dist (u+(y-p)) u ≤ 32*ℓ ∧ dist y u ≤ 33*ℓ := by
  have ep := zero_lt_one.trans_le one
  have scale : 63*ℓ/4*(16*ℓ)⁻¹ = 63/64 := by field_simp; ring
  have shift : dist y (u+(y-p)) = dist p u := by
    rw [dist_eq_norm,dist_eq_norm,show y-(u+(y-p)) = p-u by abel]
  let t := u+(63/64:ℝ) • (z-u)
  have clearance : dist t z = ℓ/4 := by
    rw [dist_eq_norm,show t-z = -(1/64:ℝ) • (z-u) by unfold t; module,
      norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/64),
      ← dist_eq_norm,sphere]
    ring
  rw [smul_smul,scale] at inside
  have close : dist (u+(y-p)) t < 63*ℓ/4-2*ℓ^(0.992:ℝ) := by
    unfold t
    rw [dist_add_left,dist_eq_norm, ← sub_add_eq_sub_sub, ← dist_eq_norm]
    exact inside
  have high : 1 ≤ ℓ^(0.992:ℝ) := Real.one_le_rpow one (by norm_num)
  have inv : 1/ℓ^2 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one)
  have forbidden : dist (u+(y-p)) z < 16*ℓ-1/ℓ^2 := by
    linarith only [dist_triangle (u+(y-p)) t z,close,clearance,inv,high]
  have reach : dist (u+(y-p)) u ≤ 32*ℓ := by
    linarith only [dist_triangle (u+(y-p)) z u,forbidden,sphere,
      show 0 ≤ 1/ℓ^2 by positivity]
  exact ⟨shift.trans_lt start,forbidden,reach,by
    linarith only [dist_triangle y (u+(y-p)) u,shift,start,reach]⟩

variable (rateQ : Cell d → ℝ≥0) (par : FineEscapeParams)
    (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par))

set_option maxHeartbeats 1400000 in
include ok in
theorem tangent_location (lat : TableInLattice T f.e)
    (ρ : ℝ) (mode : ρ ≤ outerRad ∨
      (ρ ≤ 63*r/4 ∧ 2016*‖f.e.symm.toContinuousLinearMap‖^2 ≤ r))
    (small : 33*r ≤ 0.2*R)
    (j : ℕ) (v : W) (a : Terms l)
    (lab : (X).label v ((X).start j v) = some a)
    (y : Cell d) (ly : y ∈ f.lattice) (inside : dist y (center j v a) < ρ) :
    let u := (termCentre l a).val
    let p := (Y) v ((X).start j v)
    dist y (u+(y-p)) < r ∧ dist (u+(y-p)) (termPoint ptU l a) < 16*r-1/r^2 ∧
    dist (u+(y-p)) x ≤ 2*R ∧ dist y x ≤ 2*R ∧ dist y u ≤ 33*r := by
  intro u p
  have near : dist p u < r := Metric.mem_ball.mp
    ((f.same_visits P point l ok (zero_lt_one.trans_le tm.scale) v _ a).mp lab)
  have base := f.ready_centre_at_rate P point l b rateQ par ok a
  obtain ⟨_,_,_,_,_,_,geo,_⟩ := ok
  have sphere : dist (termPoint ptU l a) u = 16*r := geo.sphere a
  have data : dist y (u+(y-p)) < r ∧ dist (u+(y-p)) (termPoint ptU l a) < 16*r-1/r^2 ∧
      dist (u+(y-p)) u ≤ 32*r ∧ dist y u ≤ 33*r := by
    rcases mode with sub|⟨sub,big⟩
    · exact buffered_translation tm.scale sphere near (inside.trans_le sub)
    · exact f.full_translation tm.scale big ly (f.trial_cell_lattice P lat v _)
        sphere near (inside.trans_le sub)
  obtain ⟨h1,h2,h3,h4⟩ := data
  change dist u x ≤ 1.8*R at base
  exact ⟨h1,h2,(dist_triangle _ u x).trans (by linarith only [base,small,h3,tm.scale]),
    (dist_triangle _ u x).trans (by linarith only [base,small,h4]),h4⟩

set_option maxHeartbeats 1400000 in
include ok in
theorem tangent_window_choice (enum : f.Enumerates R x U) (lat : TableInLattice T f.e)
    (ρ : ℝ) (mode : ρ ≤ outerRad ∨
      (ρ ≤ 63*r/4 ∧ 2016*‖f.e.symm.toContinuousLinearMap‖^2 ≤ r))
    (small : 33*r ≤ 0.2*R) (fine : 33*(rScale d R:ℝ) ≤ f.g.ξ*R)
    (j : ℕ) (v : W) (a : Terms l) (lab : (X).label v ((X).start j v) = some a)
    (y : Cell d) (ly : y ∈ f.lattice) (inside : dist y (center j v a) < ρ) :
    (∃ z : U, z ∈ (D).tracked ∧ dist y z.val < r ∧
        dist z.val (termPoint ptU l a) < 16*r-1/r^2) ∨
    ∃ tag, l.1 = some tag ∧ (f.frame R tag).band x (5*f.g.ξ) y := by
  let u := (termCentre l a).val
  let p := (Y) v ((X).start j v)
  let z := u+(y-p)
  obtain ⟨near,clear,parent,_,close⟩ :=
    f.tangent_location P point l A₀ b tm rateQ par ok lat ρ mode small j v a lab y ly inside
  have lu := ((enum u).mp (termCentre l a).property).2
  have lz := f.translated_lattice lu ly (f.trial_cell_lattice P lat v ((X).start j v))
  let i' : U := ⟨z,(enum z).mpr ⟨parent,lz⟩⟩
  by_cases tr : i' ∈ (D).tracked
  · exact .inl ⟨i',tr,near,clear⟩
  right
  obtain ⟨_,_,_,tracked,_,_,geo,_⟩ := ok
  have mem := tracked (geo.centres a)
  cases htag : l.1 with
  | none =>
    rw [htag] at tr
    exact (tr (Finset.mem_univ _)).elim
  | some tag =>
    rw [htag] at tr mem
    have hu : f.eligible R x (some tag) u := (Finset.mem_filter.mp mem).2
    have ux : ‖u-x‖ ≤ (f.g.theta tag - 2*f.g.ξ)*R := hu.2
    have zx : (f.g.theta tag - 2*f.g.ξ)*R < ‖z-x‖ := lt_of_not_ge fun le =>
      tr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,show f.eligible R x (some tag) z from ⟨lz,le⟩⟩)
    have tagEq : (E) = rScale d R := by rw [htag]; rfl
    change dist y z < r at near
    change dist y u ≤ 33*r at close
    rw [tagEq] at near close
    rw [← dist_eq_norm] at ux zx
    refine ⟨tag,rfl,?_⟩
    change |‖y-x‖ - f.g.theta tag*R| ≤ 5*f.g.ξ*R
    rw [← dist_eq_norm,abs_le]
    constructor <;> linarith only [dist_triangle y u x,dist_triangle_left z x y,dist_comm z y,
      dist_comm x y,near,close,ux,zx,fine,Nat.cast_nonneg (α:=ℝ) (rScale d R)]

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
