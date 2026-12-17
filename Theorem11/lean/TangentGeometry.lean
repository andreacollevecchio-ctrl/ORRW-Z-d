import TangentAtoms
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
local notation "B" => ((r)^(0.999:ℝ))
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

include ready in
theorem outside_no_label (w : W) (s : ℕ) (clear : avoidsAt holes (5*r) ((pathY) w s))
    (ep : 0 < r) : f.visitLabel P l w s = none := by
  cases he : f.visitLabel P l w s with
  | none => rfl
  | some j =>
    have hj := (f.same_visits P point l ready ep w s j).mp he
    obtain ⟨_,_,F,_,_,clean,geo,_⟩ := ready
    obtain ⟨k,z,hz,near⟩ := clean.1 _ (geo.centres j)
    have zz := clear (z.val-x) (Finset.mem_image.mpr ⟨z.val,slot_mem _ _ _ hz,rfl⟩)
    change 5*r < dist ((Y) w s - x) (z.val-x) at zz
    rw [dist_sub_right] at zz
    have h1 : dist ((Y) w s) (termCentre l j).val < r := Metric.mem_ball.mp hj
    have h2 : dist (termCentre l j).val z.val < r/10 := near
    linarith [dist_triangle ((Y) w s) (termCentre l j).val z.val]

theorem decode_slot {α : Type*} {V : Finset α} {h : ℕ} {w : Fin h → Option V} {y : α}
    (mem : y ∈ slotSet V w) : ∃ k : Occupied w, (readSlot w k).val = y := by
  obtain ⟨k,_,eq⟩ := Finset.mem_image.mp mem
  exact ⟨k,eq⟩

include ready in
theorem inner_location (j : ℕ) (w : W) (occ : w ∈ ((Z) j).occurred)
    (live : ((Z) j).hit w < (X).kill w)
    {a : Terms l} (lab : (X).label w ((X).start j w) = some a) :
    ∃ F z, supports l.1 F (termCentre l a) z (roundedWeight l a) ∧
      dist ((Y) w (((Z) j).hit w)) z < 3*r ∧
      (∀ y ∈ holes, 16*r ≤ dist (z-x) y) := by
  let t := (X).start j w
  let s := ((Z) j).hit w
  have inner : f.innerStage P point l w t s := occ.2.resolve_left (not_le.mpr live)
  obtain ⟨_,j',lab',small⟩ := inner
  have e : j' = a := Option.some.inj (lab'.symm.trans lab)
  subst j'
  have one := tm.scale
  have ep := zero_lt_one.trans_le one
  have near : dist ((Y) w t) (termCentre l a).val < r :=
    Metric.mem_ball.mp ((f.same_visits P point l ready ep w t a).mp lab)
  obtain ⟨_,_,F,_,slots,_,geo,weights⟩ := ready
  let z := termPoint ptU l a
  let y := (termCentre l a).val
  have radius : ‖z-y‖ = 16*r := by rw [← dist_eq_norm]; exact geo.sphere a
  have split : f.tangentCentre P point l w t a - z =
      ((Y) w t - y) - (1/64:ℝ) • (z-y) := by
    have coeff : 63*r/4 * (16*r)⁻¹ = 63/64 := by field_simp; ring
    unfold tangentCentre direction
    rw [smul_smul,coeff]
    change (Y) w t + (63/64:ℝ) • (z-y) - z = _
    module
  have margin : dist (f.tangentCentre P point l w t a) z ≤ r+r/4 := by
    rw [dist_eq_norm,split]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/64),radius,← dist_eq_norm]
    change dist ((Y) w t) y < r at near
    linarith
  refine ⟨F,geo.original a,weights a,?_,?_⟩
  · have h := dist_triangle ((Y) w s) (f.tangentCentre P point l w t a) z
    have sn : dist z (geo.original a) ≤ (1/r^2)/2 := geo.snap a
    apply (dist_triangle ((Y) w s) z _).trans_lt
    rw [show (1/r^2)/2 = 1/(2*r^2) by ring] at sn
    linarith only [small,h,margin,sn,start_margin r one]
  · intro u hu
    obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨k,rfl⟩ := decode_slot hy'
    rw [dist_sub_right]
    have hs : l.2.1 k.val = some (readSlot l.2.1 k) := (Option.some_get k.property).symm
    exact geo.outside a _ (slots _ _ hs)
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

