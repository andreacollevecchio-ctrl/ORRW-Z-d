import TangentRadius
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

set_option maxHeartbeats 1500000 in
include ready in
theorem gate_profile (j : ℕ) (v : W) (a : Terms l)
    (lab : (X).label v ((X).start j v) = some a)
    (pass : (G) j v < ((Z) j).hit v) (u : W) (hu : u ∈ histAtom ((G) j) v) :
    let s := (G) j v
    let z := rad j v a
    let n := gap j u
    n ≤ mT ∧ s+n ≤ kill u ∧ (pathY) u s = (pathY) v s ∧
    (∀ i < n, r/2 < dist ((pathY) u (s+i)) z ∧ dist ((pathY) u (s+i)) z < outerRad) ∧
    (n < mT → dist ((pathY) u (s+n)) z < outerRad → u ∈ ((Z) j).occurred) := by
  intro s z n
  obtain ⟨time,take⟩ := atom_take_eq ((G) j) hu
  obtain ⟨hist,h,_⟩ := f.gate_facts P point l A₀ b tm j v u hu
  have pu := h.mpr pass
  have eq : (X).start j u = (X).start j v := congrArg Prod.fst hist
  have pref := prefix_of_hist ((X).clockRules j).1
    (fun w => (show (X).start j w ≤ (X).kill w from weightedStart_le j).trans
      ((X).killBound w)) (w:=u) (v:=v) hist
  have lab' : (X).label u ((X).start j u) = some a := by
    rw [eq,(X).labelKnown _ u v pref,lab]
  have ce : center j u a = center j v a := by
    change f.tangentCentre P point l u ((X).start j u) a =
      f.tangentCentre P point l v ((X).start j v) a
    unfold tangentCentre absoluteCell
    rw [eq,take_eq_of_prefix pref]
  have distEq (k) : dist ((pathY) u k) z = dist ((Y) u k) (center j u a) := by
    rw [ce]
    exact dist_sub_right _ _ _
  have endeq : s+n = ((Z) j).hit u := by
    change (G) j v + (((Z) j).hit u - (G) j u) = _
    rw [← time,Nat.add_sub_of_le pu.le]
  have su : (G) j u = s := time
  have pre (i : ℕ) (hi : i < n) := f.before_cut P point l A₀ b tm j u a lab' pu
    (s+i) (by omega) (by omega)
  refine ⟨le_of_not_gt (fun gt => ?_),endeq.le.trans (f.gate_order P point l A₀ b tm j u).2.2,
    ?_,fun i hi => ?_,fun early small => ?_⟩
  · have hlt := (pre mT gt).1
    omega
  · change (pathY) u ((G) j v) = _
    unfold policyPath
    rw [take]
  · rw [distEq]; exact (pre i hi).2
  · rw [distEq,endeq] at small
    exact f.cut_inside P point l A₀ b tm ready j u a lab' pu small (by omega)
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

