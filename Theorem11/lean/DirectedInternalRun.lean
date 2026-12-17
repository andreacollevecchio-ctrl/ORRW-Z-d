import DirectedTubeLaw
import PolicyRetryMarkSupport
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}
local notation "Row" => Rows I L
variable {T : Table (Cell d) I L} {i : I} {R N : ℕ} {x : Cell d} {C : Conc (Cell d)}
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Row

/-- The full policy cannot make a first differing step out of the restricted
marking while its restricted trajectory has more than one step of clearance. -/
theorem confined_policy_run (P : CoverPolicy T i R N x C) (p u : List Row)
    (D : Set (Cell d)) (J : ℝ) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (child : D ⊆ Metric.closedBall x (4*(R:ℝ)))
    (inside : ∀ k ≤ u.length,
      let z := (run T (internalState D (policyAt P p).1) (u.take k)).1
      z ∈ D ∧ ∀ y, dist y z ≤ J → y ∈ D) :
    internalState D (policyAt P (p++u)).1 =
      run T (internalState D (policyAt P p).1) u := by
  induction u using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton q row ih =>
    have prev := ih (fun k hk => by
      simpa only [List.take_append_of_le_length hk] using inside k (by simp; omega))
    have land := inside q.length (by simp)
    rw [List.take_append_of_le_length le_rfl,List.take_length,← prev] at land
    have next := land.2 _ (step row (policyAt P (p++q)).1)
    rw [← List.append_assoc,policyAt_step (freshSetup T _) _ _ P _ _ (child next),
      run_snoc,← prev, internal_tick T D (policyAt P (p++q)).1 row land.1 next]
    rfl

theorem exact_relaxation_bound (V : Conc (Cell d)) (q : CRec (Cell d) I)
    (ready : Relaxed V (q.2 ++ [q.1]) q.2.length) :
    potentialAt ((policyCells q).filter (· ∈ Metric.ball q.1.1 (V.rho*V.S.R))) q.1.1 ≤
      V.K * Real.log V.S.R := by
  obtain ⟨z,hz,weight⟩ := ready
  have ez : z = q.1 := by simpa using hz.symm
  subst z
  have cells : cellsThrough (q.2 ++ [q.1]) q.2.length = policyCells q := by
    ext y; simp [cellsThrough,policyCells,List.take_append,or_comm]
  rw [cells] at weight
  simpa only [pot,potentialAt,dist_eq_norm,inv_pow] using weight

/-- The exact relaxation ball, without a bound on the rest of the trace. -/
theorem local_mark_support (P : CoverPolicy T i R N x C) (w : Word)
    (k : ℕ) (fit : k ≤ N+1+(hScale (R:ℝ)+1)) (V : Conc (Cell d))
    (rel : Relaxed V (through P w k) k) :
    let s := (policyAt P ((List.ofFn w).take k)).1
    let D := Metric.ball s.1 (V.rho*V.S.R)
    D ⊆ Metric.closedBall x (4*(R:ℝ)) →
    ∃ A : Finset (Cell d), MarkSupport (A : Set (Cell d)) (internalState D s).2.2 ∧
      retryPotential A ≤ V.K * Real.log V.S.R := by
  intro s D child
  let q := policyAt P ((List.ofFn w).take k)
  have hrec : through P w k = q.2 ++ [q.1] := through_eq_policy_record P w k fit
  have len := through_length P w k
  rw [hrec,List.length_append,List.length_singleton] at len
  have ready : Relaxed V (q.2 ++ [q.1]) q.2.length := by
    rw [Nat.add_right_cancel len,← hrec]; exact rel
  obtain ⟨A,hA,eq⟩ := policy_internal_support T i R N x C P ((List.ofFn w).take k) D child
  exact ⟨A,hA,eq.le.trans (exact_relaxation_bound V q ready)⟩

theorem tube_follows_policy (P : CoverPolicy T i R N x C) (p : List Row)
    (b J r : ℝ) (room : 3*b/2 + J < r) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J) (v : Cell d)
    {m : ℕ} (u : Fin m → Row) :
    let s := (policyAt P p).1
    let D := Metric.ball s.1 r
    let H := (internalState D s).2.2
    D ⊆ Metric.closedBall x (4*(R:ℝ)) →
    u ∈ tubeEvent T s.2.1 m b v ∩ retryJointAgreement T s.2.1 H H m →
    ∀ j ≤ m, (policyAt P (p ++ (List.ofFn u).take j)).1.1 =
      s.1 + pos T s.2.1 (List.ofFn u) j := by
  intro s D H child good j hjm
  have same (k : ℕ) (hk : k ≤ m) :
      (run T (internalState D s) ((List.ofFn u).take k)).1 =
        s.1 + pos T s.2.1 (List.ofFn u) k := by
    have e : (run T (0,s.2.1,H) ((List.ofFn u).take k)).1 =
        pos T s.2.1 (List.ofFn u) k :=
      congrArg (fun t : Cell d × I => t.1) (good.2 k hk).1
    have tr := congrArg (fun z => z.1)
      (translatedRun T s.1 (0,s.2.1,H) ((List.ofFn u).take k))
    simp only [translate,add_zero,e] at tr
    exact tr
  have follow := confined_policy_run P p ((List.ofFn u).take j) D J step child (by
    intro k hk
    have kj : k ≤ j := hk.trans (List.length_take_le ..)
    have km := kj.trans hjm
    rw [List.take_take,min_eq_left kj,same k km]
    have small : dist (s.1 + pos T s.2.1 (List.ofFn u) k) s.1 ≤ 3*b/2 := by
      rw [dist_eq_norm,add_sub_cancel_left]
      exact good.1.1 k km
    refine ⟨Metric.mem_ball.mpr (by linarith),?_⟩
    intro y near
    exact Metric.mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith only [small,near,room])))
  exact (congrArg (fun z => z.1) follow).trans (same j hjm)
end OuterEntrance
end ORRW.Theorem11.Coupling
