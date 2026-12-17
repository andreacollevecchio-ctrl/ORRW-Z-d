import TangentCrossing
import TangentExitEstimates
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

variable {Ξ : Type*} [MeasurableSpace Ξ]

local notation "err" => ((mT:ℝ)^(0.492:ℝ))

/- The successful gate test gives the full stated depth band.
The policy path and the tangent centre are both shifted by x. -/
set_option maxHeartbeats 1800000 in
include ready in
theorem gate_tangent_depth (j : ℕ) (v : W) (a : Terms l)
    (lab : (X).label v ((X).start j v) = some a)
    (pass : (G) j v < ((Z) j).hit v) :
    7*B/8 ≤ 63*r/4 - dist ((pathY) v ((G) j v)) (rad j v a) ∧
    63*r/4 - dist ((pathY) v ((G) j v)) (rad j v a) ≤ 9*B/8 := by
  let t := (X).start j v
  let s := (G) j v
  obtain ⟨k,st,eq⟩ := f.gate_ready P point l A₀ b v t pass
  change s = k+mB at eq
  have kp := st.1
  have ep := zero_lt_one.trans_le tm.scale
  have mp : 0 < mB := Nat.ceil_pos.mpr (pow_pos (Real.rpow_pos_of_pos ep _) _)
  have no := (firstRecordTick_spec ((q).ended v t) ((q).kill v)).2.1 s pass
  have near : dist ((Y) v s) ((Y) v t + B • f.direction (R:=R) point l a) ≤ B/8 := by
    apply le_of_not_gt
    intro bad
    have fail : f.failedStage P point l A₀ v t s :=
      Or.inr ⟨k,by omega,st,Or.inr (Or.inl ⟨eq,a,lab,bad⟩)⟩
    exact no ⟨by omega,Or.inr (Or.inl fail)⟩
  have coord : dist ((pathY) v ((G) j v)) (rad j v a) =
      dist ((Y) v s) (f.tangentCentre P point l v t a) := dist_sub_right _ _ _
  rw [coord]
  obtain ⟨_,_,_,_,_,_,geo,_⟩ := ready
  have sm : B ≤ r := (Real.rpow_le_rpow_of_exponent_le tm.scale
      (by norm_num : (0.999:ℝ) ≤ 1)).trans (Real.rpow_one _).le
  let y := (Y) v t + B • f.direction (R:=R) point l a
  let z := f.tangentCentre P point l v t a
  have unit : ‖f.direction (R:=R) point l a‖ = 1 := by
    unfold direction
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm]
    have radius : dist (termPoint ptU l a) (termCentre l a).val = 16*r := geo.sphere a
    rw [radius,inv_mul_cancel₀ (by positivity)]
  have sep : dist z y = 63*r/4-B := by
    unfold z y tangentCentre
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,unit,mul_one,
      Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  change dist ((Y) v s) y ≤ B/8 at near
  change 7*B/8 ≤ 63*r/4 - dist ((Y) v s) z ∧ 63*r/4 - dist ((Y) v s) z ≤ 9*B/8
  constructor
  · linarith only [sep,near,dist_triangle_right ((Y) v s) z y]
  · linarith only [sep,near,dist_triangle_left z y ((Y) v s),dist_comm ((Y) v s) z,
      dist_comm y ((Y) v s)]

/- This supplies the four exit slots of tangent_of_comparison on the
actual live gate record, including the start-to-centre translation. -/
include ready in
theorem gate_exit_inputs
    (j : ℕ) (v : W) (a : Terms l)
    (lab : (X).label v ((X).start j v) = some a)
    (pass : (G) j v < ((Z) j).hit v) (β : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) (fit : Fits d A₀ r)
    (hC : 14 ≤ b.C) {ε : ℝ} (he : ε ≤ (mT:ℝ)^(-6:ℝ)) :
    let exit := TangentExit.exitTime β ((pathY) v ((G) j v) - rad j v a) A₀ r
    Integrable (fun w => (exit w:ℝ)/r^2) β.law ∧
    (∫ w, (exit w:ℝ)/r^2 ∂β.law) + ε*((mT:ℝ)/r^2) ≤ (b.C-4)*(B/r) ∧
    ∀ w, exit w < mT →
      outerRad + err ≤ dist ((pathY) v ((G) j v) + β.path (exit w) w) (rad j v a) := by
  have depth := f.gate_tangent_depth P point l A₀ b tm ready j v a lab pass
  exact fit.exit_inputs β hd ((pathY) v ((G) j v)) (rad j v a) depth.2 hC he

include ready in
theorem gate_timeout
    (j : ℕ) (v : W) (a : Terms l)
    (lab : (X).label v ((X).start j v) = some a)
    (pass : (G) j v < ((Z) j).hit v) (β : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) (fit : Fits d A₀ r) :
    let y := (pathY) v ((G) j v)
    let z := rad j v a
    let T₀ := {w | ∀ i < mT, dist (y+β.path i w) z + err < outerRad}
    MeasurableSet T₀ ∧ T₀ ⊆ {w | TangentExit.exitTime β (y-z) A₀ r w = mT} ∧
      β.law.real T₀ ≤ (10/A₀)*(B/r) := by
  have depth := f.gate_tangent_depth P point l A₀ b tm ready j v a lab pass
  exact fit.translated_timeout β hd ((pathY) v ((G) j v)) (rad j v a) depth.2

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

/- Actual application. The inputs remaining on this atom are the
coupling with its error and the inward event with its mass. -/
set_option maxHeartbeats 2200000 in
include ready in
theorem tangent_of_comparison_with_exit (μ : Measure (W)) [IsProbabilityMeasure μ]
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
    (hd : 4 ≤ d) (fit : Fits d A₀ r) (hC : 14 ≤ b.C) (he : ε ≤ (mT:ℝ)^(-6:ℝ))
    (S : Set Ξ) (ms : MeasurableSet S) (prob : b.c*(B/r) + ε ≤ β.law.real S)
    (inward : ∀ w ∈ S, ∃ k < mT,
      dist ((pathY) v ((G) j v) + β.path k w) (rad j v a) + err ≤ r/2 ∧
      ∀ i < k, dist ((pathY) v ((G) j v) + β.path i w) (rad j v a) + err < outerRad) :
    let ρ := cond μ (histAtom ((G) j) v)
    (∫ w, f.remainder P point l A₀ b tm j w ∂ρ) ≤ (b.C-4)*(B/r) ∧
      b.c*(B/r) ≤ ρ.real ((Z) j).occurred := by
  obtain ⟨ig,cost,away⟩ := f.gate_exit_inputs P point l A₀ b tm ready j v a lab pass β hd fit hC he
  exact f.tangent_of_comparison P point l A₀ b tm ready μ j v a lab pass pos β π walk bm F mf ε
    bad track (TangentExit.exitTime β ((pathY) v ((G) j v) - rad j v a) A₀ r) ig cost away
    S ms prob fit.margin inward

end Family
end ORRW.Theorem11.Coupling.OuterEntrance


