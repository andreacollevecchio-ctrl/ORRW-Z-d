import FirstReturnWork
import FineReturnFit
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

variable (tag : f.g.Tag) (eq : l.1 = some tag)
local notation "θ" => (Mesh.theta (Family.g f) tag)

include eq in
theorem fine_scale_eq : E = rScale d R := by rw [eq]; rfl

include ready eq in
theorem fine_slot_centres :
    (f.candidate R x tag (slotSet U l.2.1)).centres = holes := by
  obtain ⟨_,_,_,tracked,slots,_⟩ := ready
  have h : (slotSet U l.2.1).filter ((f.frame R tag).tracked x) = slotSet U l.2.1 := by
    apply Finset.filter_true_of_mem
    intro y hy
    obtain ⟨k,rfl⟩ := decode_slot hy
    have hs : l.2.1 k.val = some (readSlot l.2.1 k) := (Option.some_get k.property).symm
    have mem := tracked (slots _ _ hs)
    rw [eq] at mem
    exact (Finset.mem_filter.mp mem).2
  exact congrArg (Finset.image (fun y => y-x)) h

include ready eq in
/-- Bound the actual cell via the trial centre. A support witness
used later need only be close to this cell. -/
theorem fine_hit_site (j : ℕ) (v : W) (hit : v ∈ ((Z) j).occurred)
    (live : ((Z) j).hit v < kill v) (a : Terms l)
    (lab : (X).label v ((X).start j v) = some a) :
    dist ((Y) v (((Z) j).hit v)) x ≤ (θ-2*f.g.ξ)*R+18*r := by
  let t := (X).start j v
  let s := ((Z) j).hit v
  let p := (Y) v t
  let u := (termCentre l a).val
  let z := f.tangentCentre P point l v t a
  have ep := zero_lt_one.trans_le tm.scale
  have near : dist p u < r := Metric.mem_ball.mp ((f.same_visits P point l ready ep v t a).mp lab)
  have inner : f.innerStage P point l v t s := hit.2.resolve_left (not_le.mpr live)
  obtain ⟨_,a',lab',small⟩ := inner
  have e : a' = a := Option.some.inj (lab'.symm.trans lab)
  subst a'
  have reach : dist z p = 63*r/4 := by
    unfold z tangentCentre p
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,f.tangent_unit P point l b ready a ep,
      mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
  obtain ⟨_,_,_,tracked,_,_,geo,_⟩ := ready
  have mem := tracked (geo.centres a)
  rw [eq] at mem
  have yes : (f.frame R tag).tracked x u := (Finset.mem_filter.mp mem).2
  have base : dist u x ≤ (θ-2*f.g.ξ)*R := by rw [dist_eq_norm]; exact yes.2
  change dist ((Y) v s) z ≤ r/2 at small
  change dist ((Y) v s) x ≤ _
  linarith only [dist_triangle ((Y) v s) z x,dist_triangle z p x,dist_triangle p u x,
    small,reach,near,base,ep]


variable [MeasurableSpace L] {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure (Rows I L)) (β : OccupationBrownian d Ξ)

variable (par : FineEscapeParams) (fit : ReturnFit f.g par R (f.scale R l.1))

include fit in
theorem fine_site_start {y z : Cell d} (site : dist y x ≤ (θ-2*f.g.ξ)*R+18*r)
    (near : dist y z < 3*r) (far : ∀ u ∈ holes, 16*r ≤ dist (z-x) u) :
    y-x ∈ excRegion holes θ f.g.ξ E R := by
  have rp := (dist_nonneg.trans_lt near)
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm]
    linarith only [site,fit.small,rp,mul_nonneg par.M₁_pos.le (Nat.cast_nonneg (α:=ℝ) (E))]
  · intro u hu
    have d' := dist_triangle (z-x) (y-x) u
    rw [dist_sub_right,dist_comm z] at d'
    linarith only [d',far u hu,near,rp]

set_option maxHeartbeats 1200000 in
include fit in
theorem fine_narrow_geometry {y z : Cell d} (site : dist y x ≤ (θ-2*f.g.ξ)*R+18*r)
    (near : dist y z < 3*r) {F : Finset U} (slots : ∀ k h, l.2.1 k = some h → h ∈ F)
    {w : Ξ} (ev : fineEscapeEvent β F r z par.D₁ par.M₁ (par.T₁*E^2) y w)
    (k : ℕ) (hk : k ≤ par.T₁*E^2) (u : Cell d)
    (close : dist u (y-x+β.path k w) ≤ ((par.T₁*E^2:ℕ):ℝ)^(0.492:ℝ)) :
    u ∈ excRegion holes θ f.g.ξ E R ∧ avoidsAt holes (5*r) u ∧
      (k = par.T₁*E^2 → u ∈ excEntry holes (θ-f.g.ξ) par.D₁ E R) := by
  have rp : 0 < 3*r := dist_nonneg.trans_lt near
  have close' : dist u (y+β.path k w-x) ≤ r := by
    rw [sub_add_eq_add_sub] at close
    exact close.trans fit.error
  have margin : ‖u‖ ≤ (θ-f.g.ξ)*R := by
    have a := walk_norm_le close' le_rfl
    rw [← dist_eq_norm] at a
    linarith only [a,dist_triangle (y+β.path k w) z x,dist_triangle z y x,
      dist_comm z y,(ev.1 k hk).1,near,site,fit.small,rp]
  have av : avoidsAt holes (5*r) u := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i,rfl⟩ := decode_slot ha
    have hs : l.2.1 i.val = some (readSlot l.2.1 i) := (Option.some_get i.property).symm
    have gap := (ev.1 k hk).2 _ (slots _ _ hs)
    have h := dist_triangle_left (y+β.path k w-x) ((readSlot l.2.1 i).val-x) u
    rw [dist_sub_right] at h
    linarith only [gap,h,rp,close']
  refine ⟨⟨?_,av⟩,av,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    linarith only [margin,mul_nonneg f.g.pos.le (Nat.cast_nonneg (α:=ℝ) R)]
  · rintro rfl
    refine ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using margin,?_⟩
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i,rfl⟩ := decode_slot ha
    have hs : l.2.1 i.val = some (readSlot l.2.1 i) := (Option.some_get i.property).symm
    have gap := ev.2 _ (slots _ _ hs)
    have h := dist_triangle_left (y+β.path (par.T₁*E^2:ℕ) w-x) ((readSlot l.2.1 i).val-x) u
    rw [dist_sub_right] at h
    obtain ⟨_,param⟩ := fit.holes
    linarith only [gap,h,rp,close',mul_le_mul_of_nonneg_right param.Lh500
      (Nat.cast_nonneg (α:=ℝ) (E))]

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
