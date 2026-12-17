import TangentCertificate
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

theorem restart_unique (w : W) (t k k' : ℕ)
    (h : f.restartAt P l w t k) (h' : f.restartAt P l w t k') : k = k' := by
  rcases lt_trichotomy k k' with lt|eq|gt
  · exact absurd h.2.2.1 (h'.2.2.2 _ h.1 lt)
  · exact eq
  · exact absurd h'.2.2.1 (h.2.2.2 _ h'.1 gt)

theorem before_cut (j : ℕ) (w : W) (a : Terms l)
    (lab : (X).label w ((X).start j w) = some a)
    (pass : (G) j w < ((Z) j).hit w) (s : ℕ) (lo : (G) j w ≤ s) (hi : s < ((Z) j).hit w) :
    s < (G) j w + mT ∧ r/2 < dist ((Y) w s) (center j w a) ∧
      dist ((Y) w s) (center j w a) < outerRad := by
  let t := (X).start j w
  obtain ⟨k,st,eq⟩ := f.gate_ready P point l A₀ b w t pass
  change (G) j w = k+mB at eq
  have kp := st.1
  have mp : 0 < mB := Nat.ceil_pos.mpr (pow_pos
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le tm.scale) _) _)
  have no := (firstRecordTick_spec ((q).ended w t) ((q).kill w)).2.1 s hi
  have stop (fail : f.failedStage P point l A₀ w t s) : False :=
    no ⟨by omega,Or.inr (Or.inl fail)⟩
  refine ⟨lt_of_not_ge (fun h => stop (Or.inr ⟨k,by omega,st,Or.inr (Or.inr
    ⟨by omega,Or.inl (by omega)⟩)⟩)),?_,?_⟩
  · exact lt_of_not_ge (fun h => no ⟨by omega,Or.inr (Or.inr (Or.inl
      ⟨⟨k,by omega,st,by omega⟩,a,lab,h⟩))⟩)
  · exact lt_of_not_ge (fun h => stop (Or.inr ⟨k,by omega,st,Or.inr (Or.inr
      ⟨by omega,Or.inr ⟨a,lab,h⟩⟩)⟩))

set_option maxHeartbeats 1400000 in
include ready in
theorem cut_inside (j : ℕ) (w : W) (a : Terms l)
    (lab : (X).label w ((X).start j w) = some a)
    (pass : (G) j w < ((Z) j).hit w)
    (small : dist ((Y) w (((Z) j).hit w)) (center j w a) < outerRad)
    (early : ((Z) j).hit w < (G) j w + mT) :
    w ∈ ((Z) j).occurred := by
  let t := (X).start j w
  let s := ((Z) j).hit w
  obtain ⟨k,st,eq⟩ := f.gate_ready P point l A₀ b w t pass
  change (G) j w = k+mB at eq
  have kp := st.1
  have kh := st.2.1
  refine ⟨(f.gate_order P point l A₀ b tm j w).1.trans_lt pass,?_⟩
  rcases le_or_gt (kill w) s with dead|live
  · exact Or.inl dead
  right
  obtain ⟨_,timeout|fail|hit|other⟩ :=
    (firstRecordTick_spec ((q).ended w t) ((q).kill w)).2.2 live
  · change t+(hScale r + mB + mT) ≤ s at timeout
    omega
  · change f.failedStage P point l A₀ w t s at fail
    rcases fail with ⟨_,none⟩|⟨k',_,st',bad⟩
    · exact (none ⟨k,by omega,st⟩).elim
    have e := f.restart_unique P l w t k' k st' st
    subst k'
    rcases bad with ⟨_,_⟩|⟨_,_⟩|⟨_,time|⟨i',li,ge⟩⟩
    · omega
    · omega
    · omega
    · have same := Option.some.inj (li.symm.trans lab)
      subst i'
      exact absurd ge (not_le.mpr small)
  · exact hit
  · obtain ⟨c,lc,ne⟩ := other
    have ep := zero_lt_one.trans_le tm.scale
    have start := (f.same_visits P point l ready ep w t a).mp lab
    have later := (f.same_visits P point l ready ep w s c).mp lc
    obtain ⟨_,_,_,_,_,_,geo,_⟩ := ready
    have rad : ‖termPoint ptU l a - (termCentre l a).val‖ = 16*r := by
      rw [← dist_eq_norm]; exact geo.sphere a
    have far : dist ((Y) w t) (center j w a) = 63*r/4 := by
      rw [dist_comm,dist_eq_norm]
      change ‖(Y) w t + (63*r/4) • f.direction (R:=R) point l a - (Y) w t‖ = _
      unfold direction
      rw [add_sub_cancel_left,norm_smul,norm_smul,rad,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (by positivity),abs_of_pos (by positivity)]
      field_simp
    have move : dist ((Y) w t) ((Y) w s) ≤ 32*r := by
      have tri := dist_triangle_right ((Y) w t) ((Y) w s) (center j w a)
      change dist ((Y) w s) (center j w a) < outerRad at small
      linarith only [tri,small,far,ep,Real.rpow_nonneg ep.le (0.992:ℝ)]
    have eq' : a = c := weightedShort_sameBall (fun k : Terms l => (termCentre l k).val)
      _ ep geo.apart (Metric.mem_ball.mp start).le (Metric.mem_ball.mp later).le move
    exact absurd (lab.trans (congrArg some eq')) ne
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

