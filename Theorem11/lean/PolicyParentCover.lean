/-
  Task 55.  From the cover of the failure event to `ChildEstimateAt`.

  * `visitTime_eq_of_visit`  : the zero-based `k`-th visit time of `ORRW.ParentWindowVisitBound` is the
                               start `s` of a window, for `k` the number of earlier visits.
  * `trig_budget`            : the trigger bound `3 R^{-(P+1+5)}` plus an occupation exception of the same
                               size fits in `3 R^{-(P+5)}`.
  * `childEstimate_of_cover` : for a policy `A` of `ChildEstimateAt`, the observed record `policyAt A`,
                               the cap `policyDepth` and the padded word, the inclusion
                               `Fail ⊆ Trig ∪ ⋃ k, windowFail k` and the trigger bound give the
                               `ChildEstimateAt` bound `R^{-Pc}`.  The padding, the legality of the
                               controller response (`step`) and the passage between the `N+1`-word and
                               the longer word are proved here.
-/
import PolicyObservedRecord

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

/-! ## 1. The `k`-th visit time -/

section Visits

variable {A : Type*}

/-- If `s < N` and the state at tick `s` is a visit, then `s` is the visit time of index
`k = #{i < s | visit at i}`. -/
theorem visitTime_eq_of_visit (hit : List A → Prop) (N s : ℕ) (p : List A) (hs : s < N)
    (hv : hit (p.take s)) :
    visitTime hit N (((Finset.range s).filter fun i => hit (p.take i)).card) p = s := by
  unfold visitTime
  rw [Nat.find_eq_iff]
  constructor
  · right
    have hnot : s ∉ (Finset.range s).filter (fun i => hit (p.take i)) := by simp
    unfold countThrough
    rw [Finset.range_succ, Finset.filter_insert]
    simp only [if_pos hv]
    rw [Finset.card_insert_of_not_mem hnot]
    exact Nat.lt_succ_self _
  · intro t ht
    push_neg
    refine ⟨by omega, ?_⟩
    unfold countThrough
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega

theorem cellVisits_eq_sum {X : Type*} (Y : ℕ → X) (u : X) :
    ∀ n, cellVisits Y u n = ∑ i ∈ Finset.range n, if Y i = u then 1 else 0 := by
  intro n
  induction n with
  | zero => simp [cellVisits]
  | succ n ih => rw [cellVisits, ih, Finset.sum_range_succ]

/-- The window count of `windowFail` is the count of `ordinary_window`'s hypothesis. -/
theorem cellVisits_window {X : Type*} (Y : ℕ → X) (u : X) (s h : ℕ) :
    cellVisits (fun j => Y (s + j)) u h =
      ((Finset.Ico s (s + h)).filter (fun j => Y j = u)).card := by
  rw [cellVisits_eq_sum, Finset.card_filter, Finset.sum_Ico_eq_sum_range]
  simp

end Visits

/-! ## 1b. The index inequalities of the induction -/

/-- **Where the controller step can use the child estimate.**  For `R ≥ Rs` the fine scale
`r = rScale d R` satisfies `R0 ≤ r < R`, so the recursive call is legal.  The residual finite range can be treated using the initial controller estimates of the manuscript
(`R0 ≤ R < Rs`), which are covered by the first-mismatch comparison, not by the induction. -/
theorem rScale_between {d : ℕ} (hd : 1 ≤ d) (R0 : ℕ) :
    ∃ Rs : ℕ, 3 ≤ Rs ∧ ∀ R : ℕ, Rs ≤ R → R0 ≤ rScale d (R:ℝ) ∧ rScale d (R:ℝ) < R := by
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ηpos : 0 < eta d := by
    unfold eta
    exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hdpos 2))
  have ηle : eta d ≤ 1 / 2 := by
    unfold eta
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [hd1])
  refine ⟨max 3 (⌈(R0:ℝ) ^ (1 / eta d)⌉₊ + 1), le_max_left _ _, fun R hR => ⟨?_, ?_⟩⟩
  · have hR1 : (⌈(R0:ℝ) ^ (1 / eta d)⌉₊ : ℝ) + 1 ≤ (R:ℝ) := by
      have := (le_max_right _ _).trans hR
      exact_mod_cast this
    have hR2 : (R0:ℝ) ^ (1 / eta d) ≤ (R:ℝ) :=
      (Nat.le_ceil _).trans (by linarith)
    have h3 : ((R0:ℝ) ^ (1 / eta d)) ^ eta d ≤ (R:ℝ) ^ eta d :=
      Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg R0) _) hR2 ηpos.le
    have h4 : ((R0:ℝ) ^ (1 / eta d)) ^ eta d = (R0:ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg R0), one_div, inv_mul_cancel₀ ηpos.ne', Real.rpow_one]
    have h5 : (R0:ℝ) ≤ (rScale d (R:ℝ) : ℝ) := by
      rw [h4] at h3
      exact h3.trans (Nat.le_ceil _)
    exact_mod_cast h5
  · have hR3 : (3:ℝ) ≤ (R:ℝ) := by
      have := (le_max_left _ _).trans hR
      exact_mod_cast this
    have hR1 : (1:ℝ) ≤ (R:ℝ) := by linarith
    have h1 : (R:ℝ) ^ eta d ≤ (R:ℝ) ^ (1 / (2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hR1 ηle
    have h2 : (R:ℝ) ^ (1 / (2:ℝ)) ≤ (R:ℝ) - 1 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hRn : 1 ≤ R := by exact_mod_cast hR1
    have h6 : rScale d (R:ℝ) ≤ R - 1 := by
      unfold rScale
      apply Nat.ceil_le.mpr
      rw [Nat.cast_sub hRn]
      simpa using h1.trans h2
    omega

/-! ## 2. Trigger budget with an occupation exception -/

theorem trig_budget (R P : ℝ) (hR : 2 ≤ R) :
    3 * R ^ (-(P + 1 + 5)) + R ^ (-(P + 1 + 5)) ≤ 3 * R ^ (-(P + 5)) := by
  have h0 : 0 < R := by linarith
  have e : R ^ (-(P + 1 + 5)) = R ^ (-(P + 5)) * R⁻¹ := by
    rw [show -(P + 1 + 5) = -(P + 5) + (-1) by ring, Real.rpow_add h0, Real.rpow_neg_one]
  have hp : 0 ≤ R ^ (-(P + 5)) := (Real.rpow_pos_of_pos h0 _).le
  have hinv : R⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hR
  have h1 : R ^ (-(P + 5)) * R⁻¹ ≤ R ^ (-(P + 5)) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hinv hp
  rw [e]
  linarith

/-! ## 3. The composition -/

section Compose

variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
  [MeasurableSingletonClass L]

/-- **The `ChildEstimateAt` bound from the cover of the failure event.**
`budget` is the ordinary-window budget `ParentBudget` for the table `T` at scale `R`; `inside` is the
buffer geometry of the ordinary windows; `Trig` and `cover` are the trigger event with its bound and
the inclusion of the failure event (lifted to the longer word) in `Trig` and the failing windows,
for the observed record `policyAt policy`, the cap `policyDepth` and the window length
`hScale R`. -/
theorem childEstimate_of_cover (T : Table (Cell d) I L) (ν : Measure (Rows I L))
    [IsProbabilityMeasure ν] (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (Cv Pc : ℝ)
    (_hR : (0:ℝ) ≤ R)
    (budget : ParentBudget T ν Cv Pc (R:ℝ))
    (inside : ∀ z : ORRW.ChildRestriction.St (Cell d) I, z.1 ∈ Metric.ball c (R:ℝ) →
      ∀ q : List (Rows I L), q.length ≤ hScale (R:ℝ) →
        (run T z q).1 ∈ Metric.ball c (1.01 * (R:ℝ)))
    (policy : ChildPolicy (childTest (freshSetup T (Metric.closedBall c (4*(R:ℝ))))
      (recTest (fun xs => flConc C xs ∧ ¬ cpConc C xs)) (recTest (cpConc C)))
      (N+1) ((0,i,∅),[]))
    (Trig : Set (Fin (N + 1 + (hScale (R:ℝ) + 1)) → Rows I L))
    (hTrig : (iid ν (N + 1 + (hScale (R:ℝ) + 1))).real Trig ≤ 3 * (R:ℝ) ^ (-(Pc + 5)))
    (cover : {w | childPolicyFails policy (padRestrict (N+1) (hScale (R:ℝ) + 1) w)} ⊆
      Trig ∪ ⋃ k ∈ Finset.range ⌈Cv * (R:ℝ)^2 * Real.log (R:ℝ)⌉₊,
        windowFail (fun p => (policyAt policy p).1) (Metric.ball c (R:ℝ)) (N+1) (hScale (R:ℝ)) k
          (fun w => policyDepth policy (padRestrict (N+1) (hScale (R:ℝ) + 1) w))) :
    (iid ν (N+1)).real {w | childPolicyFails policy w} ≤ (R:ℝ) ^ (-Pc) := by
  have step : ∀ (p : List (Rows I L)) (r : Rows I L),
      (tick T r ((fun p => (policyAt policy p).1) p)).1 ∈ Metric.ball c (1.01 * (R:ℝ)) →
        (fun p => (policyAt policy p).1) (p ++ [r]) =
          tick T r ((fun p => (policyAt policy p).1) p) := by
    intro p r hD
    apply policyAt_step (freshSetup T (Metric.closedBall c (4*(R:ℝ)))) _ _ policy p r
    exact (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))) hD
  have fail := budget (N+1) (fun p => (policyAt policy p).1) (Metric.ball c (1.01 * (R:ℝ)))
    (Metric.ball c (R:ℝ))
    (fun w => policyDepth policy (padRestrict (N+1) (hScale (R:ℝ) + 1) w))
    step inside Trig {w | childPolicyFails policy (padRestrict (N+1) (hScale (R:ℝ) + 1) w)}
    hTrig cover
  calc (iid ν (N+1)).real {w | childPolicyFails policy w}
      = (iid ν (N + 1 + (hScale (R:ℝ) + 1))).real
          {w | padRestrict (N+1) (hScale (R:ℝ) + 1) w ∈ {w | childPolicyFails policy w}} :=
        (iid_pad_real ν (N+1) (hScale (R:ℝ) + 1) {w | childPolicyFails policy w}).symm
    _ ≤ (R:ℝ) ^ (-Pc) := fail

end Compose

/-! ## 4. The residual obligation and `ChildData` -/

section Consumer

variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
  [MeasurableSingletonClass L]

/-- **The first remaining estimate**, specialized to the observed record of each policy.
For every policy of `ChildEstimateAt`: a trigger event of probability at most `3 R^{-(Pc+5)}` and the
inclusion of the lifted failure event in the trigger event and the failing ordinary windows of the
observed record `policyAt policy`, with cap `policyDepth`.  Proving it needs `ParentInputs` for the
observed record outside the trigger event (valid annulus, flags, `logEst`, `fineTest`). -/
def PolicyCover (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (Cv Pc : ℝ) : Prop :=
  ∀ policy : ChildPolicy (childTest (freshSetup T (Metric.closedBall c (4*(R:ℝ))))
      (recTest (fun xs => flConc C xs ∧ ¬ cpConc C xs)) (recTest (cpConc C))) (N+1) ((0,i,∅),[]),
    ∃ Trig : Set (Fin (N + 1 + (hScale (R:ℝ) + 1)) → Rows I L),
      (iid ν (N + 1 + (hScale (R:ℝ) + 1))).real Trig ≤ 3 * (R:ℝ) ^ (-(Pc + 5)) ∧
      {w | childPolicyFails policy (padRestrict (N+1) (hScale (R:ℝ) + 1) w)} ⊆
        Trig ∪ ⋃ k ∈ Finset.range ⌈Cv * (R:ℝ)^2 * Real.log (R:ℝ)⌉₊,
          windowFail (fun p => (policyAt policy p).1) (Metric.ball c (R:ℝ)) (N+1) (hScale (R:ℝ)) k
            (fun w => policyDepth policy (padRestrict (N+1) (hScale (R:ℝ) + 1) w))

omit [Nonempty L] in
theorem childEstimateAt_of_policyCover (T : Table (Cell d) I L) (ν : Measure (Rows I L))
    [IsProbabilityMeasure ν] (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (Cv Pc : ℝ)
    (hR : (0:ℝ) ≤ R) (budget : ParentBudget T ν Cv Pc (R:ℝ))
    (inside : ∀ z : ORRW.ChildRestriction.St (Cell d) I, z.1 ∈ Metric.ball c (R:ℝ) →
      ∀ q : List (Rows I L), q.length ≤ hScale (R:ℝ) →
        (run T z q).1 ∈ Metric.ball c (1.01 * (R:ℝ)))
    (cover : PolicyCover T ν i R N c C Cv Pc) :
    ChildEstimateAt T i ν R N c C Pc := by
  show ∀ policy : ChildPolicy (childTest (freshSetup T (Metric.closedBall c (4*(R:ℝ))))
      (recTest (fun xs => flConc C xs ∧ ¬ cpConc C xs)) (recTest (cpConc C))) (N+1) ((0,i,∅),[]),
    (iid ν (N+1)).real {w | childPolicyFails policy w} ≤ (R:ℝ) ^ (-Pc)
  intro policy
  obtain ⟨Trig, hTrig, hcov⟩ := cover policy
  exact childEstimate_of_cover T ν i R N c C Cv Pc hR budget inside policy Trig hTrig hcov

/-- **`ChildData` from the cover.**  The concrete test parameters `Cw` and the relations of
`ChildData` are inputs; the estimate at every start type, centre and padded horizon follows from
`PolicyCover`, the ordinary-window budget `ParentBudget` and the buffer geometry. -/
theorem childData_of_cover (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1) (Cv Pc Kc : ℝ) (j : ℕ)
    (Cw : Cell d → Conc (Cell d))
    (hu : ∀ u, (Cw u).S.u = u) (hR : ∀ u, (Cw u).S.R = (j:ℝ))
    (hh : ∀ u, (Cw u).S.h = freshh j) (hρ : ∀ u, (Cw u).rho = 1/100) (hK : ∀ u, (Cw u).K ≤ Kc)
    (hp : ∀ u, (3/4:ℝ) ≤ (Cw u).S.p) (hM : ∀ u, (Cw u).M = visitCap Cv j)
    (budget : ParentBudget T (tickLaw I L a ha) Cv Pc (j:ℝ))
    (inside : ∀ x : Cell d, ∀ z : ORRW.ChildRestriction.St (Cell d) I, z.1 ∈ Metric.ball x (j:ℝ) →
      ∀ q : List (Rows I L), q.length ≤ hScale (j:ℝ) →
        (run T z q).1 ∈ Metric.ball x (1.01 * (j:ℝ)))
    (cover : ∀ n, 100*j^2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
      PolicyCover T (tickLaw I L a ha) i j (M + j^2) x (Cw x) Cv Pc) :
    ChildData T a ha Cv Pc Kc j :=
  ⟨Cw, hu, hR, hh, hρ, hK, hp, hM, fun n hn i x M hM' =>
    childEstimateAt_of_policyCover T (tickLaw I L a ha) i j (M + j^2) x (Cw x) Cv Pc
      (Nat.cast_nonneg j) budget (inside x) (cover n hn i x M hM')⟩

end Consumer

#print axioms visitTime_eq_of_visit
#print axioms cellVisits_window
#print axioms rScale_between
#print axioms trig_budget
#print axioms childEstimate_of_cover
#print axioms childEstimateAt_of_policyCover
#print axioms childData_of_cover
end ORRW.Theorem11.Coupling
