import TangentGeometry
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

theorem visits_add (label : ℕ → Option (Terms l)) (a : Terms l) (t h : ℕ) :
    weightedBallVisits label a (t+h) ≤ weightedBallVisits label a t + h := by
  induction h with
  | zero => simp
  | succ h ih =>
    unfold weightedBallVisits at *
    rw [← Nat.add_assoc,Finset.range_succ,Finset.filter_insert]
    split
    · exact (Finset.card_insert_le ..).trans (by omega)
    · omega

/- A completed live search window contains the first actual relaxed tick.
Eligibility concerns visits strictly before t, and the half cap is not a failure. -/
set_option maxHeartbeats 1200000 in
include ready in
theorem live_restart (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (sr : E ≤ R) (move : (hScale r:ℝ)*J ≤ r)
    (spare : 2*hScale r ≤ visitCap f.Cv E)
    (w : W) (t k : ℕ) (ends : t+hScale r = k+1)
    (alive : k < (X).kill w) (parent : dist ((Y) w t) x ≤ 2*R)
    (elig : weightedEligible ((X).label w) L₀ t) :
    ∃ z, f.restartAt P l w t z := by
  have ep := zero_lt_one.trans_le tm.scale
  have hp : 0 < hScale r := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ep _)
  have le : t ≤ k := by omega
  obtain ⟨a,lab,old⟩ := elig
  let y := (termCentre l a).val
  have near : dist ((Y) w t) y < r :=
    Metric.mem_ball.mp ((f.same_visits P point l ready ep w t a).mp lab)
  let V := f.tests E y
  let A := Metric.closedBall y (4*r)
  let full := through P w k
  let recd := childTrace A full
  have noCap : ¬ cpConc V recd := by
    have v := f.visits_add l (f.visitLabel P l w) a t (hScale r)
    rw [ends,f.spent_count P point l ready ep w k a] at v
    change (f.monitor P U E w).visitsThrough k (termCentre l a) ≤ _ at v
    rw [monitor_visits] at v
    have count : weightedBallVisits (f.visitLabel P l w) a t < visitCap f.Cv E / 2 := old
    apply not_le.mpr
    exact lt_of_le_of_lt v (by change _ < visitCap f.Cv E; omega)
  have noFail : ¬ ordFail V recd := by
    have clean := (firstRecordTick_spec (listInterrupt valU ptU (D) l (f.extra P l w) w)
      ((D).stop valU w)).2.1 k alive
    intro bad
    apply clean
    refine Or.inr (Or.inr (Or.inl ⟨a,k,le_rfl,?_⟩))
    change BeforeCapFail (flConc V) (cpConc V) recd
    refine ⟨recd.length,le_rfl,by rw [List.take_length]; exact Or.inl bad,?_⟩
    intro j small cap
    apply noCap
    simpa using cpConc_mono V recd small cap
  have pass : ¬ FailsAt (f.tests E x) full (f.tests E x).S.p t (hScale r) := by
    intro bad
    let p := full.take t
    let q' := full.drop t
    have len : full.length = k+1 := through_length P w k
    have lp : p.length = t := by simp only [p,List.length_take,len]; omega
    have lq : q'.length = hScale r := by simp only [q',List.length_drop,len]; omega
    have split : p++q' = full := List.take_append_drop ..
    have close := band_displacement P w E (hScale r) t k J hj step sr move ends parent
    have radius (z) (hz : z ∈ q') : dist z.1 y ≤ 2*r := by
      linarith only [dist_triangle z.1 ((Y) w t) y,close z hz,near]
    have inside : ∀ z ∈ q', z.1 ∈ A := fun z hz =>
      Metric.mem_closedBall.mpr (by linarith only [radius z hz,ep])
    have interior : ∀ z ∈ q', Metric.ball z.1 (V.rho*V.S.R) ⊆ A := by
      intro z hz u hu
      change dist u z.1 < (1/100:ℝ)*r at hu
      apply Metric.mem_closedBall.mpr
      linarith only [dist_triangle u z.1 y,hu,radius z hz,ep]
    have transferred := transfer_bad_window V A p q' [] _ _ lq inside interior
      (by rw [split,lp]; exact through_get P w le) (by rw [split,lp]; exact bad)
    rw [List.append_nil,split] at transferred
    exact noFail ⟨_,transferred.1,⟨_,transferred.2.1,Metric.mem_ball.mpr near⟩,transferred.2.2⟩
  let Q := fun j => t ≤ j ∧ Relaxed (f.tests E x) (through P w j) j
  let z := firstRecordTick Q (t+hScale r)
  obtain ⟨bound,before,first⟩ := firstRecordTick_spec Q (t+hScale r)
  rcases bound.lt_or_eq with lt|eq
  · exact ⟨z,(first lt).1,lt,(first lt).2,fun j hj h' rel => before j h' ⟨hj,rel⟩⟩
  · exfalso
    apply pass
    unfold FailsAt
    rw [Finset.sum_eq_zero]
    · have pp : 0 < relaxedFraction r := by
        unfold relaxedFraction
        have := Real.log_nonneg tm.scale
        positivity
      exact mul_pos pp (by exact_mod_cast hp)
    · intro j hj'
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hj'
      rw [if_neg]
      intro rel
      apply before j (by rw [eq]; exact hi)
      refine ⟨lo,?_⟩
      rw [← through_take P w (show j ≤ k by omega)]
      exact (relaxed_take _ full (Nat.lt_succ_self _)).mpr rel
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

