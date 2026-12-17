import PolicyRetryEarlyDomain
import PolicyStoppedComparison

/-! # Task 67. From the suffix estimate to the quantifiers of `PolicyOffsetRetry`

Reads the late-crossing estimate of `PolicyLongWindowInterruption.lean` against the quantifiers of
`PolicyOffsetRetry` and its consumer `cmp_of_offsetRetry` in `PolicyStoppedComparison.lean`.

## Contents
1. `recordedOffset_restart`: the identity relating the offset of a restart at tick `e` (marked state at `e`,
   a new fresh walk of the type reached at `e`) to the original offset on the original fresh comparator:
   `X(e+t) = X(e) + X'(t) + restartDefect e t`, where `restartDefect` is the new fresh walk minus the
   increments of the original fresh walk over the same rows.  No probability bound for `restartDefect`
   is claimed.
2. Observability: `proposalStoppingRule_of_stop`, `policyViolationStop_stop` (the actual clock of the consumer
   is a `ProposalStoppingRule`, from `policyHistData`).
3. Suffix machinery: `suffixExtend`, `suffixTerminal` (the clock `min m (Tstop - σ w)` on the unread suffix
   is a `ProposalStoppingRule`), the lifted atom, and the pointwise inclusion of the `PolicyOffsetRetry`
   violation set in the suffix excess event.
4. `policyOffsetRetry_of_late_crossing`: `PolicyOffsetRetry` from the checked estimates and the single
   late-crossing hypothesis `LateCrossingBound` (stated on the padded word of `M + m` rows, so
   atoms with fewer than `m` unread rows are covered), and the consumer specialization
   `policyOffsetRetry_consumer_of_late_crossing`.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

universe u v
variable {d : ℕ} {I : Type u} {L : Type v} {F : Type*}
local notation "Row" => Rows I L

/-! ## 1. The restart identity -/

theorem run_append_eq (T : Table (Cell d) I L) (s : St (Cell d) I) (a b : List Row) :
    run T s (a ++ b) = run T (run T s a) b := by
  simp only [run, List.foldl_append]

/-- Restart at tick `e`: the new fresh walk (type reached by the marked walk at `e`, empty marks) minus the
increments of the original fresh walk over the same rows. -/
noncomputable def restartDefect (T : Table (Cell d) I L) (s : St (Cell d) I) (q : List Row)
    (e t : ℕ) : Cell d :=
  pos T (run T s (q.take e)).2.1 (q.drop e) t - (pos T s.2.1 q (e + t) - pos T s.2.1 q e)

/-- **Restart identity.**  The offset of the original pair at tick `e + t` is the offset at `e`, plus the offset
of the restarted pair (marked state at `e` against a new fresh walk), plus the restart defect. -/
theorem recordedOffset_restart (T : Table (Cell d) I L) (s : St (Cell d) I) (q : List Row) (e t : ℕ) :
    recordedOffset T s q (e + t) = recordedOffset T s q e +
      recordedOffset T (run T s (q.take e)) (q.drop e) t + restartDefect T s q e t := by
  have hrun : run T s (q.take (e + t)) = run T (run T s (q.take e)) ((q.drop e).take t) := by
    rw [List.take_add, run_append_eq]
  unfold restartDefect recordedOffset
  rw [hrun]
  abel

theorem recordedOffset_restart_norm (T : Table (Cell d) I L) (s : St (Cell d) I) (q : List Row)
    (e t : ℕ) :
    ‖recordedOffset T s q (e + t)‖ ≤ ‖recordedOffset T s q e‖ +
      ‖recordedOffset T (run T s (q.take e)) (q.drop e) t‖ + ‖restartDefect T s q e t‖ := by
  rw [recordedOffset_restart T s q e t]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)

theorem restartDefect_zero (T : Table (Cell d) I L) (s : St (Cell d) I) (q : List Row) (e : ℕ) :
    restartDefect T s q e 0 = 0 := by
  simp [restartDefect, pos, run]

/-! ## 2. Observability of the actual stopping clock -/

/-- A clock whose events `{T₀ ≤ n}` are decided by the first `n` rows is a stopping rule. -/
theorem proposalStoppingRule_of_stop {A : Type*} {M : ℕ} (T₀ : (Fin M → A) → ℕ)
    (hst : ∀ (n : ℕ) (w v : Fin M → A), (List.ofFn w).take n = (List.ofFn v).take n →
      (T₀ w ≤ n ↔ T₀ v ≤ n)) :
    ProposalStoppingRule T₀ := by
  intro w v h
  have hp : ∀ n ≤ T₀ w, (List.ofFn w).take n = (List.ofFn v).take n := fun n hn =>
    proposalReadPrefix_eq n w v (fun j hj => h j (by omega))
  have h1 : T₀ v ≤ T₀ w := (hst (T₀ w) w v (hp _ le_rfl)).1 le_rfl
  have h2 : T₀ w ≤ T₀ v := (hst (T₀ v) w v (hp _ h1)).2 le_rfl
  exact le_antisymm h1 h2

/-- The actual clock `Tstop = violationStop … (policyHorizon …)` of `cmp_of_offsetRetry` is a stopping rule
(from `policyHistData`). -/
theorem policyViolationStop_stop (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C) (sc : OccScale)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) :
    ProposalStoppingRule (violationStop sc (policyPath T i R N c C policy)
      (policyHorizon T i R N c C policy) centres) :=
  proposalStoppingRule_of_stop _ (fun n w v h =>
    (policyHistData T i R N c C policy sc centres).stop n w v h)

/-! ## 3. The unread suffix and its clock -/

theorem stop_min_eq {A : Type*} {M : ℕ} {τ : (Fin M → A) → ℕ} (hτ : ProposalStoppingRule τ)
    {x y : Fin M → A} {n : ℕ} (h : ∀ j : Fin M, j.val < n → x j = y j) :
    min (τ x) n = min (τ y) n := by
  by_cases hx : τ x ≤ n
  · have e : τ y = τ x := hτ x y (fun j hj => h j (lt_of_lt_of_le hj hx))
    rw [e]
  · by_cases hy : τ y ≤ n
    · have e : τ x = τ y := hτ y x (fun j hj => (h j (lt_of_lt_of_le hj hy)).symm)
      omega
    · omega

/-- The word `w` with its rows `k, …, k + m - 1` replaced by `u`. -/
def suffixExtend {A : Type*} {M : ℕ} (w : Fin M → A) (k m : ℕ) (u : Fin m → A) : Fin M → A :=
  fun j => if h : k ≤ j.val ∧ j.val - k < m then u ⟨j.val - k, h.2⟩ else w j

theorem suffixExtend_agree {A : Type*} {M : ℕ} (w v : Fin M → A) (k m : ℕ) (fit : k + m ≤ M)
    (hv : ∀ j : Fin M, j.val < k → v j = w j) :
    ∀ j : Fin M, j.val < k + m → suffixExtend w k m (proposalSuffix k m fit v) j = v j := by
  intro j hj
  by_cases h : k ≤ j.val ∧ j.val - k < m
  · have e : suffixExtend w k m (proposalSuffix k m fit v) j =
        proposalSuffix k m fit v ⟨j.val - k, h.2⟩ := dif_pos h
    rw [e]
    exact congrArg v (Fin.ext (by show k + (j.val - k) = j.val; omega))
  · have e : suffixExtend w k m (proposalSuffix k m fit v) j = w j := dif_neg h
    rw [e]
    exact (hv j (by omega)).symm

/-- The clock of the unread suffix: the original stopping tick, counted from the cut `k` and capped by `m`. -/
noncomputable def suffixTerminal {A : Type*} {M : ℕ} (Tstop : (Fin M → A) → ℕ) (w : Fin M → A)
    (k m : ℕ) (u : Fin m → A) : ℕ :=
  min m (Tstop (suffixExtend w k m u) - k)

theorem suffixTerminal_le {A : Type*} {M : ℕ} (Tstop : (Fin M → A) → ℕ) (w : Fin M → A) (k m : ℕ)
    (u : Fin m → A) : suffixTerminal Tstop w k m u ≤ m :=
  min_le_left _ _

theorem suffixTerminal_stop {A : Type*} {M : ℕ} {Tstop : (Fin M → A) → ℕ}
    (hT : ProposalStoppingRule Tstop) (w : Fin M → A) (k m : ℕ) :
    ProposalStoppingRule (suffixTerminal Tstop w k m) := by
  intro u u' h
  have agree : ∀ j : Fin M, j.val < k + suffixTerminal Tstop w k m u →
      suffixExtend w k m u j = suffixExtend w k m u' j := by
    intro j hj
    by_cases hc : k ≤ j.val ∧ j.val - k < m
    · have e1 : suffixExtend w k m u j = u ⟨j.val - k, hc.2⟩ := dif_pos hc
      have e2 : suffixExtend w k m u' j = u' ⟨j.val - k, hc.2⟩ := dif_pos hc
      rw [e1, e2]
      exact h ⟨j.val - k, hc.2⟩ (by
        show j.val - k < suffixTerminal Tstop w k m u
        omega)
    · have e1 : suffixExtend w k m u j = w j := dif_neg hc
      have e2 : suffixExtend w k m u' j = w j := dif_neg hc
      rw [e1, e2]
  have ht : suffixTerminal Tstop w k m u =
      min m (Tstop (suffixExtend w k m u) - k) := rfl
  have ht' : suffixTerminal Tstop w k m u' =
      min m (Tstop (suffixExtend w k m u') - k) := rfl
  by_cases hc : Tstop (suffixExtend w k m u) ≤ k + suffixTerminal Tstop w k m u
  · have e : Tstop (suffixExtend w k m u') = Tstop (suffixExtend w k m u) :=
      hT _ _ (fun j hj => agree j (lt_of_lt_of_le hj hc))
    rw [ht, ht', e]
  · by_contra hne
    have hlt : Tstop (suffixExtend w k m u') ≤ k + suffixTerminal Tstop w k m u := by omega
    have e : Tstop (suffixExtend w k m u) = Tstop (suffixExtend w k m u') :=
      hT _ _ (fun j hj => (agree j (lt_of_lt_of_le hj hlt)).symm)
    omega

theorem suffixTerminal_of_agree {A : Type*} {M : ℕ} {Tstop : (Fin M → A) → ℕ}
    (hT : ProposalStoppingRule Tstop) (w v : Fin M → A) (k m : ℕ) (fit : k + m ≤ M)
    (hv : ∀ j : Fin M, j.val < k → v j = w j) :
    suffixTerminal Tstop w k m (proposalSuffix k m fit v) = min m (Tstop v - k) := by
  have h1 := stop_min_eq hT (suffixExtend_agree w v k m fit hv)
  unfold suffixTerminal
  omega

/-! ## 4. The lifted atom and list identities -/

theorem lifted_atom_eq {A : Type*} {M M' : ℕ} (hM : M ≤ M') (σ : (Fin M → A) → ℕ)
    (w : Fin M → A) (w₀ : Fin M' → A) (hext : restrictWord hM w₀ = w) (hsM : σ w ≤ M) :
    stoppedProposalHistory (fun u : Fin M' → A => σ (restrictWord hM u)) ⁻¹'
        {stoppedProposalHistory (fun u : Fin M' → A => σ (restrictWord hM u)) w₀} =
      restrictWord hM ⁻¹' (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) := by
  have hσw₀ : σ (restrictWord hM w₀) = σ w := by rw [hext]
  have e0 : (List.ofFn w₀).take (σ w) = (List.ofFn w).take (σ w) := by
    have h1 := (ofFn_restrictWord_take hM w₀ (σ w) hsM).symm
    rw [hext] at h1
    exact h1
  ext u
  show (σ (restrictWord hM u), (List.ofFn u).take (σ (restrictWord hM u))) =
      (σ (restrictWord hM w₀), (List.ofFn w₀).take (σ (restrictWord hM w₀))) ↔
    (σ (restrictWord hM u), (List.ofFn (restrictWord hM u)).take (σ (restrictWord hM u))) =
      (σ w, (List.ofFn w).take (σ w))
  rw [hσw₀, Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1] at h2 ⊢
    rw [ofFn_restrictWord_take hM u (σ w) hsM, h2, e0]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1] at h2 ⊢
    rw [← ofFn_restrictWord_take hM u (σ w) hsM, h2, e0]

/-- The unread block of the padded word read through the restriction: first `j ≤ m` rows. -/
theorem suffix_take_restrict {A : Type*} {M M' : ℕ} (hM : M ≤ M') (u : Fin M' → A) (k m : ℕ)
    (fit : k + m ≤ M') (j : ℕ) (hj : j ≤ m) (hkj : k + j ≤ M) (k' : ℕ) (hk : k' = k) :
    (List.ofFn (proposalSuffix k m fit u)).take j =
      ((List.ofFn (restrictWord hM u)).drop k').take j := by
  have h := suffix_take u k m fit
  have h2 : (List.ofFn (proposalSuffix k m fit u)).take j = ((List.ofFn u).drop k).take j := by
    have h3 := congrArg (List.take j) h
    rw [List.take_take, List.take_take, min_eq_left hj] at h3
    exact h3.symm
  have e : ((List.ofFn (restrictWord hM u)).drop k).take j = ((List.ofFn u).drop k).take j := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro n hn hn'
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, restrictWord]
      all_goals rfl
  rw [hk, h2, e]

theorem recordedOffset_suffix_restrict (T : Table (Cell d) I L) (s : St (Cell d) I) {M M' : ℕ}
    (hM : M ≤ M') (u : Fin M' → Rows I L) (k m : ℕ) (fit : k + m ≤ M') (j : ℕ) (hj : j ≤ m)
    (hkj : k + j ≤ M) (k' : ℕ) (hk : k' = k) :
    recordedOffset T s (List.ofFn (proposalSuffix k m fit u)) j =
      recordedOffset T s ((List.ofFn (restrictWord hM u)).drop k') j := by
  have e := suffix_take_restrict hM u k m fit j hj hkj k' hk
  unfold recordedOffset pos
  rw [e]

/-- No exit from `Dset` before `j` on the restricted suffix and `j ≤ terminal` give `j ≤ kill`. -/
theorem kill_ge_of_stay (T : Table (Cell d) I L) (s : St (Cell d) I) (Dset : Set (Cell d))
    {m : ℕ} (terminal : (Fin m → Row) → ℕ) (x : Fin m → Row) (j : ℕ) (hj : j ≤ terminal x)
    (stay : ∀ k < j, (run T s ((List.ofFn x).take k)).1 ∈ Dset) :
    j ≤ policyRegionKill T s Dset terminal x := by
  by_contra hlt
  push_neg at hlt
  have hyes := (firstRecordTick_spec (fun t => (run T s ((List.ofFn x).take t)).1 ∉ Dset)
    (terminal x)).2.2
  have h1 : policyRegionKill T s Dset terminal x < terminal x := by omega
  exact hyes h1 (stay _ hlt)

/-- While the policy path stays in the region, the policy state is the ordinary marked run. -/
theorem stay_of_region (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (policy : CoverPolicy T i R N c C) (Jt ρ : ℝ)
    (hJ : ∀ (r : Rows I L) z, dist (tick T r z).1 z.1 ≤ Jt) (hρ : ρ + Jt ≤ 4 * (R : ℝ))
    (region : Set (Cell d)) (hreg : ∀ y ∈ region, ‖y‖ ≤ ρ)
    (v : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) (σ j : ℕ)
    (hpath : ∀ k < j, policyPath T i R N c C policy v (σ + k) ∈ region) :
    ∀ k < j, (run T (policyAt policy ((List.ofFn v).take σ)).1
        (((List.ofFn v).drop σ).take k)).1 - c ∈ region := by
  intro k hk
  have e := policyPath_eq_run T i R N c C policy Jt ρ hJ hρ v σ k
    (fun k' hk' => hreg _ (hpath k' (by omega)))
  rw [← e]
  exact hpath k hk

/-! ## 5. The remaining hypothesis and the bridge -/

/-- **The late-crossing hypothesis**, in the exact form consumed by `policy_excess_of_late_crossing` on the
padded word of `M + m` rows (`M = N + 1 + (hScale R + 1)`), for the atom of `σ` at the padded word `w₀`,
the clock `suffixTerminal` (the original clock `Tstop`, counted from the cut `σ w` and capped by `m`) and
the region `{x | x - c ∈ region}`:
`P(∃ e < t ≤ k, 4 J (t - e) > m^0.05 and ‖recordedOffset t‖ > m^0.05 | atom) ≤ m^-100 - m^-450`. -/
def LateCrossingFromBound [MeasurableSpace L] (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (K J : ℝ) (ν : Measure (Rows I L))
    (Tstop : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ) (region earlyDomain : Set (Cell d))
    (σ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ) (m : ℕ)
    (w₀ : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L)
    (fit : σ (restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀) + m ≤
      N + 1 + (hScale (R : ℝ) + 1) + m) : Prop :=
  (ProbabilityTheory.cond (iid ν (N + 1 + (hScale (R : ℝ) + 1) + m))
    (stoppedProposalHistory (fun u => σ (restrictWord
        (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) u)) ⁻¹'
      {stoppedProposalHistory (fun u => σ (restrictWord
        (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) u)) w₀})).real
    (proposalSuffix (σ (restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀)) m fit ⁻¹'
      policyLateCrossingFrom T i R N c C P
        ((List.ofFn w₀).take (σ (restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀)))
        K J
        (policyAt P ((List.ofFn w₀).take
          (σ (restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀)))).1
        earlyDomain {x | x - c ∈ region}
        (suffixTerminal (fun u => Tstop (restrictWord
          (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) u)) w₀
          (σ (restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀)) m)) ≤
    (m : ℝ) ^ (-100 : ℝ) - (m : ℝ) ^ (-450 : ℝ)

/-- Specialization in which both clocks use the full comparison region. -/
def LateCrossingBound [MeasurableSpace L] (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (K J : ℝ) (ν : Measure (Rows I L))
    (Tstop : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ) (region : Set (Cell d))
    (σ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ) (m : ℕ)
    (w₀ : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L)
    (fit : σ (restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀) + m ≤
      N + 1 + (hScale (R : ℝ) + 1) + m) : Prop :=
  LateCrossingFromBound T i R N c C P K J ν Tstop region {x | x - c ∈ region} σ m w₀ fit

/-- The violation set of `PolicyOffsetRetry` at the atom of `w`: words of the atom with a tick `j ≤ m`,
`σ w + j ≤ Tstop v`, strictly inside the region before `j`, at which the offset exceeds `m^0.05`. -/
def retryViolation (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (P : CoverPolicy T i R N c C)
    (Tstop : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ) (region : Set (Cell d))
    (σ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
    (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) (m : ℕ) :
    Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) :=
  {v | v ∈ stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w} ∧
    ∃ j ≤ m, σ w + j ≤ Tstop v ∧
      (∀ k < j, policyPath T i R N c C P v (σ w + k) ∈ region) ∧
      (m : ℝ) ^ (0.05 : ℝ) <
        ‖recordedOffset T (policyAt P ((List.ofFn w).take (σ w))).1
          ((List.ofFn v).drop (σ w)) j‖}

/-- **`PolicyOffsetRetry` from the checked estimates and the late-crossing hypothesis.**
Fixed inputs: the policy probability inputs of `policy_excess_of_late_crossing`.  Hypotheses at the consumer:
`Tstop` is a stopping rule bounded by `N + 2` (`policyViolationStop_stop` proves the first for the actual
clock), `2 ≤ R`, `rScale d R ^ 2 ≤ r ^ 2`, `m₀ ≤ r ^ 2`, the early domain lies in `ball c R` and the centered comparison region lies in `closedBall 0 ρ`
with `ρ + G.step ≤ 4 R`, the Green bound at `m - 1` for `r² ≤ m ≤ 4R²`, and `LateCrossingFromBound` for every
admissible `σ`, `w`, padded `w₀` over `w`.  Atoms with fewer than `m` unread rows are handled by padding
to `M + m` rows (`lifted_atom_eq`, `map_cond_restrictWord`). -/
theorem policyOffsetRetry_from_early_domain [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∃ m₀ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ (i : I) (R N : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C)
      (Tstop : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
      (region earlyDomain : Set (Cell d)) (ρ : ℝ) (r : ℕ),
    ProposalStoppingRule Tstop → (∀ v, Tstop v ≤ N + 2) → 2 ≤ R →
    rScale d (R : ℝ) ^ 2 ≤ r ^ 2 → m₀ ≤ r ^ 2 →
    earlyDomain ⊆ Metric.ball c (R : ℝ) → (∀ y ∈ region, ‖y‖ ≤ ρ) → ρ + G.step ≤ 4 * (R : ℝ) →
    (∀ m : ℕ, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 → GreenBound T a ha Cg (m - 1)) →
    (∀ m : ℕ, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 →
      ∀ σ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ,
      occupationStop (fun s w => policyHist R w s) σ →
      ∀ w, σ w < Tstop w → policyPath T i R N c C P w (σ w) ∈ region →
      (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
        (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0 →
      ∀ (w₀ : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L),
        restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀ = w →
      ∀ (fit : σ (restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀) + m ≤
          N + 1 + (hScale (R : ℝ) + 1) + m),
        LateCrossingFromBound T i R N c C P K G.step (tickLaw I L a ha) Tstop region earlyDomain σ m w₀ fit) →
    PolicyOffsetRetry T i R N c C P (tickLaw I L a ha) Tstop region r := by
  obtain ⟨a₁, half, lt, ev⟩ := policy_excess_of_late_crossing_from hd G noLoop holdHalf step
    Cv Kc K Cg hCv hKc hK hCg
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨a₁, half, lt, m₀, ?_⟩
  intro a ha hn i R N c count lat C P Tstop region earlyDomain ρ r hTs hT2 hR hrs hr0 hsub hregρ hρ green late
  unfold PolicyOffsetRetry
  intro σ hσ w hlt hmem hpos m hrm hm4
  have hrule : ProposalStoppingRule σ := stoppingRule_of_policyOccupationStop R σ hσ
  have hsM : σ w ≤ N + 1 + (hScale (R : ℝ) + 1) := by
    have h1 := hT2 w
    omega
  have hmm : m₀ ≤ m := hr0.trans hrm
  have hM : N + 1 + (hScale (R : ℝ) + 1) ≤ N + 1 + (hScale (R : ℝ) + 1) + m :=
    Nat.le_add_right _ _
  haveI : Nonempty (Rows I L) := ⟨fun _ => (Classical.arbitrary L, false)⟩
  obtain ⟨w₀, hext⟩ : ∃ w₀ : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L,
      restrictWord hM w₀ = w :=
    ⟨fun k => if h : k.val < N + 1 + (hScale (R : ℝ) + 1) then w ⟨k.val, h⟩
        else Classical.arbitrary (Rows I L), by
      funext k
      show (if h : k.val < N + 1 + (hScale (R : ℝ) + 1) then w ⟨k.val, h⟩
        else Classical.arbitrary (Rows I L)) = w k
      rw [dif_pos k.isLt]⟩
  have hσw₀ : σ (restrictWord hM w₀) = σ w := by rw [hext]
  have e0 : (List.ofFn w₀).take (σ w) = (List.ofFn w).take (σ w) := by
    have h1 := (ofFn_restrictWord_take hM w₀ (σ w) hsM).symm
    rw [hext] at h1
    exact h1
  have hs : (policyAt P ((List.ofFn w₀).take (σ (restrictWord hM w₀)))).1 =
      (policyAt P ((List.ofFn w).take (σ w))).1 := by
    rw [hσw₀, e0]
  have hatom := lifted_atom_eq hM σ w w₀ hext hsM
  have hrule' : ProposalStoppingRule (fun u : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L =>
      σ (restrictWord hM u)) := by
    intro u v huv
    exact hrule (restrictWord hM u) (restrictWord hM v) (fun j hj => huv (Fin.castLE hM j) hj)
  have hTs' : ProposalStoppingRule (fun u : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L =>
      Tstop (restrictWord hM u)) := by
    intro u v huv
    exact hTs (restrictWord hM u) (restrictWord hM v) (fun j hj => huv (Fin.castLE hM j) hj)
  have hEm : MeasurableSet (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) :=
    (Set.to_countable _).measurableSet
  have hmp := restrictWord_measurePreserving (tickLaw I L a ha) hM
  have hpos' : (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1) + m))
      (stoppedProposalHistory (fun u : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L =>
        σ (restrictWord hM u)) ⁻¹'
        {stoppedProposalHistory (fun u : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L =>
          σ (restrictWord hM u)) w₀}) ≠ 0 := by
    rw [hatom, ← Measure.map_apply hmp.measurable hEm, hmp.map_eq]
    exact hpos
  have fit : σ (restrictWord hM w₀) + m ≤ N + 1 + (hScale (R : ℝ) + 1) + m := by
    rw [hσw₀]
    omega
  have fine : rScale d (R : ℝ) ^ 2 ≤ m := hrs.trans hrm
  have bound := hm₀ m hmm a ha hn (green m hrm hm4) i R N
    (N + 1 + (hScale (R : ℝ) + 1) + m) c count lat P
    (fun u => σ (restrictWord hM u)) hrule' w₀ fit earlyDomain {x : Cell d | x - c ∈ region}
    (suffixTerminal (fun u => Tstop (restrictWord hM u)) w₀ (σ (restrictWord hM w₀)) m)
    hR fine hsub (suffixTerminal_stop hTs' w₀ _ m) (suffixTerminal_le _ w₀ _ m) hpos'
    (late m hrm hm4 σ hσ w hlt hmem hpos w₀ hext fit)
  have hDm : MeasurableSet (retryViolation T i R N c C P Tstop region σ w m) :=
    (Set.to_countable _).measurableSet
  refine ⟨retryViolation T i R N c C P Tstop region σ w m, ?_, ?_⟩
  · haveI : IsProbabilityMeasure (cond (words (tickLaw I L a ha)
        (N + 1 + (hScale (R : ℝ) + 1) + m))
        (stoppedProposalHistory (fun u : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L =>
          σ (restrictWord hM u)) ⁻¹'
          {stoppedProposalHistory (fun u : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L =>
            σ (restrictWord hM u)) w₀})) := cond_isProbabilityMeasure hpos'
    have hpush := map_cond_restrictWord (tickLaw I L a ha) hM
      (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) hEm
    have eq : (ProbabilityTheory.cond (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
        (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}))
          (retryViolation T i R N c C P Tstop region σ w m) =
      (ProbabilityTheory.cond (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1) + m))
        (restrictWord hM ⁻¹' (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w})))
        (restrictWord hM ⁻¹' retryViolation T i R N c C P Tstop region σ w m) := by
      rw [← hpush, Measure.map_apply hmp.measurable hDm]
    rw [← hatom] at eq
    have inc : restrictWord hM ⁻¹' retryViolation T i R N c C P Tstop region σ w m ⊆
        proposalSuffix (σ (restrictWord hM w₀)) m fit ⁻¹'
        {x | ∃ t ≤ policyRegionKill T (policyAt P ((List.ofFn w₀).take
              (σ (restrictWord hM w₀)))).1 {y : Cell d | y - c ∈ region}
              (suffixTerminal (fun u => Tstop (restrictWord hM u)) w₀ (σ (restrictWord hM w₀)) m) x,
          (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T (policyAt P ((List.ofFn w₀).take
              (σ (restrictWord hM w₀)))).1 (List.ofFn x) t‖} := by
      intro u hu
      obtain ⟨hvA, j, hjm, hjT, hreg', hoff⟩ := hu
      have hjM : σ w + j ≤ N + 1 + (hScale (R : ℝ) + 1) := by
        have h1 := hT2 (restrictWord hM u)
        omega
      have hu' : u ∈ stoppedProposalHistory (fun u : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) →
          Rows I L => σ (restrictWord hM u)) ⁻¹' {stoppedProposalHistory
          (fun u : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L => σ (restrictWord hM u)) w₀} := by
        rw [hatom]
        exact hvA
      have hat := atom_take_eq (fun u : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L =>
        σ (restrictWord hM u)) hu'
      have hrows : ∀ j' : Fin (N + 1 + (hScale (R : ℝ) + 1) + m),
          j'.val < σ (restrictWord hM w₀) → u j' = w₀ j' :=
        fun j' hj' => rows_eq_of_take_eq u w₀ (σ (restrictWord hM w₀)) hat.2 j' hj'
      have hterm : suffixTerminal (fun u => Tstop (restrictWord hM u)) w₀ (σ (restrictWord hM w₀)) m
          (proposalSuffix (σ (restrictWord hM w₀)) m fit u) =
          min m (Tstop (restrictWord hM u) - σ (restrictWord hM w₀)) :=
        suffixTerminal_of_agree hTs' w₀ u (σ (restrictWord hM w₀)) m fit hrows
      have hvtake : (List.ofFn (restrictWord hM u)).take (σ w) = (List.ofFn w).take (σ w) :=
        (atom_take_eq σ hvA).2
      have hs2 : (policyAt P ((List.ofFn w₀).take (σ (restrictWord hM w₀)))).1 =
          (policyAt P ((List.ofFn (restrictWord hM u)).take (σ w))).1 := by
        rw [hs, hvtake]
      have stay := stay_of_region T i R N c C P G.step ρ
        (fun rr z => by rw [dist_eq_norm]; exact step rr z) hρ region hregρ
        (restrictWord hM u) (σ w) j hreg'
      refine ⟨j, kill_ge_of_stay T _ _ _ _ j ?_ ?_, ?_⟩
      · rw [hterm]
        omega
      · intro k hk
        have e := suffix_take_restrict hM u (σ (restrictWord hM w₀)) m fit k (by omega)
          (by omega) (σ w) hσw₀.symm
        rw [e, hs2]
        exact stay k hk
      · rw [recordedOffset_suffix_restrict T _ hM u (σ (restrictWord hM w₀)) m fit j hjm
          (by omega) (σ w) hσw₀.symm, hs2, hvtake]
        exact hoff
    have h1 : (ProbabilityTheory.cond (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
        (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w})).real
          (retryViolation T i R N c C P Tstop region σ w m) =
      (ProbabilityTheory.cond (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1) + m))
        (stoppedProposalHistory (fun u : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L =>
          σ (restrictWord hM u)) ⁻¹'
          {stoppedProposalHistory (fun u : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L =>
            σ (restrictWord hM u)) w₀})).real
        (restrictWord hM ⁻¹' retryViolation T i R N c C P Tstop region σ w m) := by
      rw [measureReal_def, measureReal_def, eq]
    rw [h1]
    exact (measureReal_mono inc).trans bound
  · intro v hv hvD j hjm hjT hreg'
    apply le_of_not_gt
    intro excess
    exact hvD ⟨hv, j, hjm, hjT, hreg', excess⟩

/-- The original single-region bridge when the comparison region fits in the parent ball. -/
theorem policyOffsetRetry_of_late_crossing [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∃ m₀ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ (i : I) (R N : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C)
      (Tstop : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
      (region : Set (Cell d)) (ρ : ℝ) (r : ℕ),
    ProposalStoppingRule Tstop → (∀ v, Tstop v ≤ N + 2) → 2 ≤ R →
    rScale d (R : ℝ) ^ 2 ≤ r ^ 2 → m₀ ≤ r ^ 2 →
    (∀ y ∈ region, ‖y‖ < R) → (∀ y ∈ region, ‖y‖ ≤ ρ) → ρ + G.step ≤ 4 * (R : ℝ) →
    (∀ m : ℕ, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 → GreenBound T a ha Cg (m - 1)) →
    (∀ m : ℕ, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 →
      ∀ σ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ,
      occupationStop (fun s w => policyHist R w s) σ →
      ∀ w, σ w < Tstop w → policyPath T i R N c C P w (σ w) ∈ region →
      (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
        (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0 →
      ∀ (w₀ : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L),
        restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀ = w →
      ∀ (fit : σ (restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀) + m ≤
          N + 1 + (hScale (R : ℝ) + 1) + m),
        LateCrossingBound T i R N c C P K G.step (tickLaw I L a ha) Tstop region σ m w₀ fit) →
    PolicyOffsetRetry T i R N c C P (tickLaw I L a ha) Tstop region r := by
  obtain ⟨a₁, half, lt, m₀, bridge⟩ := policyOffsetRetry_from_early_domain hd G noLoop holdHalf
    step Cv Kc K Cg hCv hKc hK hCg
  refine ⟨a₁, half, lt, m₀, ?_⟩
  intro a ha hn i R N c count lat C P Tstop region ρ r hTs hT2 hR hrs hr0 hregR hregρ hρ green late
  apply bridge a ha hn i R N c count lat P Tstop region {x | x - c ∈ region} ρ r
    hTs hT2 hR hrs hr0 _ hregρ hρ green late
  intro x hx
  exact Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hregR _ hx)

/-! ## 6. The consumer -/

/-- **The consumer's instance.**  `Tstop = violationStop … (policyHorizon …)` and the region
`closedBall 0 ((t+ξ)R) ∩ outsideHoles centres (5r)` of `cmp_of_offsetRetry`.  The stopping-rule hypothesis is
discharged by `policyViolationStop_stop`.  New requirements beyond the checked consumer: `t + ξ < 1`
(the region lies in `ball 0 R`, which the checked policy estimates require), `(t+ξ)R + G.step ≤ 4R`
(the consumer has this with `Jt`), the Green bound at `m - 1` for `r² ≤ m ≤ 4R²`, `m₀ ≤ r²`,
`rScale d R ^ 2 ≤ r ^ 2` and `LateCrossingBound`. -/
theorem policyOffsetRetry_consumer_of_late_crossing [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (hd : 1 ≤ d) {T : Table (Cell d) I L}
    (G : Geometry F T) (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∃ m₀ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ (i : I) (R N : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C) (sc : OccScale)
      (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ : ℝ) (r : ℕ),
    2 ≤ R → rScale d (R : ℝ) ^ 2 ≤ r ^ 2 → m₀ ≤ r ^ 2 → t + ξ < 1 →
    (t + ξ) * (R : ℝ) + G.step ≤ 4 * (R : ℝ) →
    (∀ m : ℕ, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 → GreenBound T a ha Cg (m - 1)) →
    (∀ m : ℕ, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 →
      ∀ σ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ,
      occupationStop (fun s w => policyHist R w s) σ →
      ∀ w, σ w < violationStop sc (policyPath T i R N c C P) (policyHorizon T i R N c C P) centres w →
      policyPath T i R N c C P w (σ w) ∈
        Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r) →
      (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
        (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0 →
      ∀ (w₀ : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L),
        restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀ = w →
      ∀ (fit : σ (restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀) + m ≤
          N + 1 + (hScale (R : ℝ) + 1) + m),
        LateCrossingBound T i R N c C P K G.step (tickLaw I L a ha)
          (violationStop sc (policyPath T i R N c C P) (policyHorizon T i R N c C P) centres)
          (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) σ m w₀ fit) →
    PolicyOffsetRetry T i R N c C P (tickLaw I L a ha)
      (violationStop sc (policyPath T i R N c C P) (policyHorizon T i R N c C P) centres)
      (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r := by
  obtain ⟨a₁, half, lt, m₀, H⟩ := policyOffsetRetry_of_late_crossing hd G noLoop holdHalf step
    Cv Kc K Cg hCv hKc hK hCg
  refine ⟨a₁, half, lt, m₀, ?_⟩
  intro a ha hn i R N c count lat C P sc centres t ξ r hR hrs hr0 htξ hρ green late
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hlt : (t + ξ) * (R : ℝ) < R := by
    have := mul_pos (sub_pos.mpr htξ) hR0
    nlinarith
  have hball : ∀ y ∈ Metric.closedBall (0 : Cell d) ((t + ξ) * R) ∩ outsideHoles centres (5 * r),
      ‖y‖ ≤ (t + ξ) * (R : ℝ) := by
    intro y hy
    have h1 := hy.1
    rwa [Metric.mem_closedBall, dist_zero_right] at h1
  exact H a ha hn i R N c count lat P
    (violationStop sc (policyPath T i R N c C P) (policyHorizon T i R N c C P) centres)
    (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) ((t + ξ) * (R : ℝ)) r
    (policyViolationStop_stop T i R N c C P sc centres)
    (fun v => (violationStop_le sc _ _ centres v).trans (policyHorizon_le T i R N c C P v))
    hR hrs hr0 (fun y hy => lt_of_le_of_lt (hball y hy) hlt) hball hρ green late

/-- The residual estimate at every live positive-mass entrance atom, for the
outer occupation region with the parent ball used only for the early estimate. -/
def PolicyOuterLateBound [MeasurableSpace L] (T : Table (Cell d) I L) (i : I)
    (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (K J : ℝ) (ν : Measure (Rows I L)) (sc : OccScale)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ : ℝ) (r : ℕ) : Prop :=
  ∀ m : ℕ, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 →
      ∀ σ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ,
      occupationStop (fun s w => policyHist R w s) σ →
      ∀ w, σ w < violationStop sc (policyPath T i R N c C P) (policyHorizon T i R N c C P) centres w →
      policyPath T i R N c C P w (σ w) ∈
        Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r) →
      (words (ν) (N + 1 + (hScale (R : ℝ) + 1)))
        (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0 →
      ∀ (w₀ : Fin (N + 1 + (hScale (R : ℝ) + 1) + m) → Rows I L),
        restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀ = w →
      ∀ (fit : σ (restrictWord (Nat.le_add_right (N + 1 + (hScale (R : ℝ) + 1)) m) w₀) + m ≤
          N + 1 + (hScale (R : ℝ) + 1) + m),
        LateCrossingFromBound T i R N c C P K J (ν)
          (violationStop sc (policyPath T i R N c C P) (policyHorizon T i R N c C P) centres)
          (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r))
          ({x | x - c ∈ (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r))} ∩ Metric.ball c (R : ℝ)) σ m w₀ fit

/-- Full outer-region retry. Only the early half-threshold estimate stops on
exit from the parent ball. The residual must cover crossings all the way
through the original outer-region killing tick. -/
theorem policyOffsetRetry_outer_of_late_crossing [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (hd : 1 ≤ d) {T : Table (Cell d) I L}
    (G : Geometry F T) (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∃ m₀ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ (i : I) (R N : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C) (sc : OccScale)
      (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ : ℝ) (r : ℕ),
    2 ≤ R → rScale d (R : ℝ) ^ 2 ≤ r ^ 2 → m₀ ≤ r ^ 2 →
    (t + ξ) * (R : ℝ) + G.step ≤ 4 * (R : ℝ) →
    (∀ m : ℕ, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 → GreenBound T a ha Cg (m - 1)) →
    PolicyOuterLateBound T i R N c C P K G.step (tickLaw I L a ha) sc centres t ξ r →
    PolicyOffsetRetry T i R N c C P (tickLaw I L a ha)
      (violationStop sc (policyPath T i R N c C P) (policyHorizon T i R N c C P) centres)
      (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r := by
  obtain ⟨a₁, half, lt, m₀, H⟩ := policyOffsetRetry_from_early_domain hd G noLoop holdHalf step
    Cv Kc K Cg hCv hKc hK hCg
  refine ⟨a₁, half, lt, m₀, ?_⟩
  intro a ha hn i R N c count lat C P sc centres t ξ r hR hrs hr0 hρ green late
  have hball : ∀ y ∈ Metric.closedBall (0 : Cell d) ((t + ξ) * R) ∩ outsideHoles centres (5 * r),
      ‖y‖ ≤ (t + ξ) * (R : ℝ) := by
    intro y hy
    have h1 := hy.1
    rwa [Metric.mem_closedBall, dist_zero_right] at h1
  exact H a ha hn i R N c count lat P
    (violationStop sc (policyPath T i R N c C P) (policyHorizon T i R N c C P) centres)
    (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r))
    ({x | x - c ∈ (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r))} ∩ Metric.ball c (R : ℝ)) ((t + ξ) * (R : ℝ)) r
    (policyViolationStop_stop T i R N c C P sc centres)
    (fun v => (violationStop_le sc _ _ centres v).trans (policyHorizon_le T i R N c C P v))
    hR hrs hr0 Set.inter_subset_right hball hρ green late

/-- The occupation comparison on the full outer region, for the manuscript's
upper radius 1.45 R. The residual, previous Green bounds, splices and covariance
bounds remain explicit. Both scale thresholds precede the choice of radius. -/
theorem policy_stoppedComparison_of_outer_late_crossing [Fintype F] [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (hd : 1 ≤ d) {T : Table (Cell d) I L}
    (G : Geometry F T) (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∃ R₀ m₀ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ (i : I) (R N : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C) (sc : OccScale)
      (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ : ℝ) (r : ℕ),
    R₀ ≤ R → rScale d (R : ℝ) ^ 2 ≤ r ^ 2 → m₀ ≤ r ^ 2 →
    t + ξ ≤ 1.45 →
    Splices T (tickLaw I L a ha) (4 * R ^ 2) →
    (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤ (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ∧
      (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
    (∀ m : ℕ, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 → GreenBound T a ha Cg (m - 1)) →
    PolicyOuterLateBound T i R N c C P K G.step (tickLaw I L a ha) sc centres t ξ r →
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
      StoppedOccupationComparison (words (tickLaw I L a ha) (N + 1 + (hScale (R:ℝ) + 1)))
        (fun k w => policyHist R w k) (policyPath T i R N c C P)
        (violationStop sc (policyPath T i R N c C P) (policyHorizon T i R N c C P) centres)
        (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B := by
  obtain ⟨a₁, half, lt, m₁, retry⟩ := policyOffsetRetry_outer_of_late_crossing hd G noLoop holdHalf
    step Cv Kc K Cg hCv hKc hK hCg
  obtain ⟨m₂, compare⟩ := cmp_of_offsetRetry G
  refine ⟨a₁, half, lt, max 2 ⌈G.step⌉₊, max m₁ m₂, ?_⟩
  intro a ha hn i R N c count lat C P sc centres t ξ r hR hrs hr hrad splice spec green late
  have stepR : G.step ≤ (R : ℝ) :=
    (Nat.le_ceil G.step).trans (by exact_mod_cast (le_max_right 2 ⌈G.step⌉₊).trans hR)
  have fit : (t + ξ) * (R : ℝ) + G.step ≤ 4 * R := by
    linarith only [mul_le_mul_of_nonneg_right hrad (Nat.cast_nonneg R : 0 ≤ (R : ℝ)),
      stepR, (Nat.cast_nonneg R : 0 ≤ (R : ℝ))]
  have weak : (2:ℝ≥0∞)⁻¹ ≤ a := by
    apply (ENNReal.toReal_le_toReal (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top ha)).mp
    simpa using half.trans hn
  apply compare a ha weak i R N c C P sc centres G.step
    (fun row z => by rw [dist_eq_norm]; exact step row z) t ξ fit r
    ((le_max_right m₁ m₂).trans hr) splice spec
  exact retry a ha hn i R N c count lat P sc centres t ξ r
    ((le_max_left 2 _).trans hR) hrs ((le_max_left m₁ m₂).trans hr) fit green late

end ORRW.Theorem11.Coupling
