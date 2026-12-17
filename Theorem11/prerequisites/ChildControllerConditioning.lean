import ChildControllerRestriction

/-!
# Conditioning the restricted parent walk on the exterior data (Task 41, probability step)

Manuscript: `ORRW.tex`, "Re-entry into a ball".

## Contents
1. **The policy induced by the restricted walk.**  Fix the horizon `H`, the auxiliary data `ξ` and the
   exterior rows `outS`.  `pol` is a `ChildPolicy` (`JointChildFailure`) for the test
   `childTest M (recTest fl) (recTest cp)` on the records `CRec = (state, interior trace)`.
   * `pol` reads interior rows only through `ρ` at indices `< j` (`entryOf_congr`), `j` being the
     number of rows already read; the row just read, `r`, extends `ρ` at index `j`, and the
     continuation (`next r`) depends on the full row (`fails_pol_succ`).
   * Budget: `pol .. n ..` has type `ChildPolicy _ n _`, so at most `n` rows are read.
   * Failure / cap rules: a failed or capped entry state finishes (`not_live_of_failed`, `not_live_of_capped`).
   * Never enters / never returns before the horizon: if no child visit is left before `H`, the
     policy finishes at the pending state (`not_live_of_absent`), i.e. with no extension of the record.
2. **Comparison (`policy_counts_failure`).**  Every failure of the restricted record that is *completed*
   (`CompletedFail`: a prefix of the record fails, and no earlier prefix has hit the cap) is counted by the
   policy.  `completedFail_append`/`completedFail_horizon_mono` show that extending the record after its
   last child visit (forced re-entry, longer horizon) preserves every witnessed failure.
3. **Measurability** (`measurableSet_fail_joint`) of the failure event jointly in the exterior data
   `(ξ, outS)` and the interior rows, from `PcLvl M` (level sets of `pc` in the auxiliary data are
   measurable) and countability of the state and row spaces.  `Setup` itself assumes nothing about `pc`
   but `pc_mem` and `pc_marked`, so `PcLvl` is an extra hypothesis, used only in `lvl_drive`.
4. **Averaging** (`fubini_bound`, `Streams.joint_law`, `restricted_child_failure_bound`): if every
   deterministic `ChildPolicy` from `(s₀, [])` has failure probability `≤ q` under `iid ν n`, then for every
   event `F` measurable in the auxiliary data and the exterior rows,
   `P(F ∩ {restricted child fails}) ≤ q · P(F)`.  The policy is constructed for *every* exterior input and
   Fubini is applied to the product law, so null singletons need no separate treatment.

The strict-before-cap export `restricted_child_failure_before_cap` applies the deterministic bound
to the policy with failure predicate `fl xs ∧ ¬ cp xs`, giving the cap precedence at the endpoint.

## Remaining hypotheses
`hq` (the deterministic bound, i.e. the `D(child scale)` estimate for `ChildPolicy`s), `PcLvl M`,
countability of `St G I` and `Rows I L`, `MeasurableSingletonClass (Rows I L)`, the horizon/budget
condition `H ≤ n`, and the independence/law fields of `Streams`.  The tests `fl`, `cp` are arbitrary
predicates of the recorded trace (a list of full states, marks included); the identification of the
manuscript's window tests with a concrete `fl`, `cp` is an input, not proved here.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators Classical ENNReal

namespace ORRW.ChildRestriction

open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Occupation ORRW.Theorem11.Coupling

variable {G I L Ξ : Type*} [AddCommGroup G]

/-! ## 0. Arithmetic of visits and records -/

section Visits

variable (M : Setup G I L Ξ) (ξ : Ξ) (inS outS : ℕ → Rows I L) (s₀ : St G I)

theorem visits_mono {a b : ℕ} (h : a ≤ b) :
    visits M ξ inS outS s₀ a ≤ visits M ξ inS outS s₀ b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [visits_succ]
    exact ih.trans (Nat.le_add_right _ _)

theorem visits_le (t : ℕ) : visits M ξ inS outS s₀ t ≤ t := by
  unfold visits
  calc _ ≤ (range t).card := Finset.card_filter_le _ _
    _ = t := Finset.card_range t

theorem strict_after_child {t t' : ℕ} (hc : (drive M ξ inS outS s₀ t).s.1 ∈ M.child) (htt : t < t') :
    visits M ξ inS outS s₀ t + 1 ≤ visits M ξ inS outS s₀ t' := by
  have h1 := visits_succ M ξ inS outS s₀ t
  rw [if_pos hc] at h1
  have h2 : visits M ξ inS outS s₀ (t + 1) ≤ visits M ξ inS outS s₀ t' :=
    visits_mono M ξ inS outS s₀ (by omega)
  omega

/-- If `j` child visits are completed before the horizon, the `(j+1)`-th child tick occurs before it. -/
theorem exists_visit (j T : ℕ) (hj : j < visits M ξ inS outS s₀ T) :
    ∃ t, t < T ∧ (drive M ξ inS outS s₀ t).s.1 ∈ M.child ∧ visits M ξ inS outS s₀ t = j := by
  induction T with
  | zero => simp [visits] at hj
  | succ T ih =>
    rw [visits_succ] at hj
    by_cases hc : (drive M ξ inS outS s₀ T).s.1 ∈ M.child
    · rw [if_pos hc] at hj
      by_cases hlt : j < visits M ξ inS outS s₀ T
      · obtain ⟨t, ht, h1, h2⟩ := ih hlt
        exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2⟩
      · refine ⟨T, Nat.lt_succ_self _, hc, ?_⟩
        omega
    · rw [if_neg hc] at hj
      obtain ⟨t, ht, h1, h2⟩ := ih (by omega)
      exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2⟩

theorem interiorBefore_length (t : ℕ) :
    (interiorBefore M ξ inS outS s₀ t).length = visits M ξ inS outS s₀ t := by
  induction t with
  | zero => simp [interiorBefore, visits]
  | succ t ih =>
    rw [interiorBefore_succ, visits_succ, List.length_append, ih]
    by_cases h : (drive M ξ inS outS s₀ t).s.1 ∈ M.child <;> simp [h]

theorem interiorBefore_length_le (t : ℕ) :
    (interiorBefore M ξ inS outS s₀ t).length ≤ t := by
  rw [interiorBefore_length]
  exact visits_le M ξ inS outS s₀ t

theorem interiorBefore_prefix {a b : ℕ} (hab : a ≤ b) :
    ∃ y, interiorBefore M ξ inS outS s₀ b = interiorBefore M ξ inS outS s₀ a ++ y := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ b _ ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y ++ (if (drive M ξ inS outS s₀ b).s.1 ∈ M.child
      then [(drive M ξ inS outS s₀ b).s] else []), ?_⟩
    rw [interiorBefore_succ, hy, List.append_assoc]

/-- Two interior inputs that agree below `j` give the same drive up to any tick with at most `j` earlier
child visits. -/
theorem drive_congr_le (inS' : ℕ → Rows I L) (j : ℕ) (hin : ∀ k < j, inS k = inS' k) (t : ℕ)
    (hv : visits M ξ inS outS s₀ t ≤ j) :
    ∀ s ≤ t, drive M ξ inS outS s₀ s = drive M ξ inS' outS s₀ s :=
  fun s hs => drive_congr M ξ inS outS s₀ inS' j hin s
    ((visits_mono M ξ inS outS s₀ hs).trans hv)

theorem visits_congr (inS' : ℕ → Rows I L) (j : ℕ) (hin : ∀ k < j, inS k = inS' k) (t : ℕ)
    (hv : visits M ξ inS outS s₀ t ≤ j) :
    visits M ξ inS outS s₀ t = visits M ξ inS' outS s₀ t := by
  have hd := drive_congr_le M ξ inS outS s₀ inS' j hin t hv
  unfold visits
  congr 1
  apply Finset.filter_congr
  intro s hs
  rw [hd s (le_of_lt (Finset.mem_range.1 hs))]

theorem interiorBefore_congr (inS' : ℕ → Rows I L) (j : ℕ) (hin : ∀ k < j, inS k = inS' k) (t : ℕ)
    (hv : visits M ξ inS outS s₀ t ≤ j) :
    interiorBefore M ξ inS outS s₀ t = interiorBefore M ξ inS' outS s₀ t := by
  have hd := drive_congr_le M ξ inS outS s₀ inS' j hin t hv
  unfold interiorBefore
  have e : (List.range t).map (fun s => (drive M ξ inS outS s₀ s).s) =
      (List.range t).map (fun s => (drive M ξ inS' outS s₀ s).s) :=
    List.map_congr_left fun s hs => by rw [hd s (le_of_lt (List.mem_range.1 hs))]
  rw [e]

theorem cs_congr (inS' : ℕ → Rows I L) (j : ℕ) (hin : ∀ k < j, inS k = inS' k) (t : ℕ)
    (hv : visits M ξ inS outS s₀ t ≤ j) :
    cs M ξ inS outS s₀ t = cs M ξ inS' outS s₀ t := by
  have h1 := drive_congr_le M ξ inS outS s₀ inS' j hin t hv t le_rfl
  have h2 := interiorBefore_congr M ξ inS outS s₀ inS' j hin t hv
  unfold cs
  rw [h1, h2]

/-- The record through horizon `H` only reads the first `n ≥ H` interior rows. -/
theorem interiorBefore_trunc (inS' : ℕ → Rows I L) (H n : ℕ) (hH : H ≤ n)
    (hin : ∀ k < n, inS k = inS' k) :
    interiorBefore M ξ inS outS s₀ H = interiorBefore M ξ inS' outS s₀ H :=
  interiorBefore_congr M ξ inS outS s₀ inS' n hin H ((visits_le M ξ inS outS s₀ H).trans hH)

end Visits

/-! ## 1. Completed failure and its persistence -/

/-- A failure of the record is *completed* if some prefix of the record fails and no earlier prefix has
reached the cap. A simultaneous failure and cap is included here. -/
def CompletedFail {α : Type*} (fl cp : List α → Prop) (rec : List α) : Prop :=
  ∃ k ≤ rec.length, fl (rec.take k) ∧ ∀ i < k, ¬ cp (rec.take i)

/-- A prefix witnesses failure while the cap is still unspent at its final tick. -/
def BeforeCapFail {α : Type*} (fl cp : List α → Prop) (rec : List α) : Prop :=
  ∃ k ≤ rec.length, fl (rec.take k) ∧ ∀ i ≤ k, ¬ cp (rec.take i)

/-- The strict test uses the deterministic policy that gives the cap precedence on a tie. -/
theorem beforeCapFail_iff {α : Type*} (fl cp : List α → Prop) (rec : List α) :
    BeforeCapFail fl cp rec ↔ CompletedFail (fun xs => fl xs ∧ ¬ cp xs) cp rec := by
  constructor
  · rintro ⟨k, hk, hf, hc⟩
    exact ⟨k, hk, ⟨hf, hc k le_rfl⟩, fun i hi => hc i hi.le⟩
  · rintro ⟨k, hk, ⟨hf, hfinal⟩, hc⟩
    refine ⟨k, hk, hf, fun i hi => ?_⟩
    rcases lt_or_eq_of_le hi with h | rfl
    · exact hc i h
    · exact hfinal

theorem completedFail_append {α : Type*} (fl cp : List α → Prop) {x : List α}
    (h : CompletedFail fl cp x) (y : List α) : CompletedFail fl cp (x ++ y) := by
  obtain ⟨k, hk, hf, hc⟩ := h
  refine ⟨k, hk.trans (by simp), ?_, ?_⟩
  · rwa [List.take_append_of_le_length hk]
  · intro i hi
    rw [List.take_append_of_le_length (by omega)]
    exact hc i hi

/-- Extending the record, after the last child visit or by a longer horizon, preserves every failure
already witnessed in a completed window. -/
theorem completedFail_horizon_mono (M : Setup G I L Ξ) (ξ : Ξ) (inS outS : ℕ → Rows I L)
    (s₀ : St G I) {H H' : ℕ} (hH : H ≤ H') (fl cp : List (St G I) → Prop)
    (h : CompletedFail fl cp (interiorBefore M ξ inS outS s₀ H)) :
    CompletedFail fl cp (interiorBefore M ξ inS outS s₀ H') := by
  obtain ⟨y, hy⟩ := interiorBefore_prefix M ξ inS outS s₀ hH
  rw [hy]
  exact completedFail_append fl cp h y

/-! ## 2. The deterministic policy induced by the restricted walk -/

section Policy

variable (M : Setup G I L Ξ) (ξ : Ξ) (outS : ℕ → Rows I L) (s₀ : St G I) (H : ℕ)
  (fl cp : List (St G I) → Prop)

/-- The tests act on the whole recorded trace `x.2` (full states, marks included). -/
abbrev recTest (fl : List (St G I) → Prop) (x : CRec G I) : Prop := fl x.2

/-- There is a child tick before the horizon, with `j` earlier child ticks, for the interior stream `ρ`. -/
def VisitAt (ρ : ℕ → Rows I L) (j t : ℕ) : Prop :=
  t < H ∧ (drive M ξ ρ outS s₀ t).s.1 ∈ M.child ∧ visits M ξ ρ outS s₀ t = j

/-- The `(j+1)`-th interior visit exists, and the controller entry from the pending state `s` reaches it. -/
def Entered (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I) : Prop :=
  ∃ t, VisitAt M ξ outS s₀ H ρ j t ∧ center M (recTest fl) (recTest cp) s (cs M ξ ρ outS s₀ t)

/-- The entry state: the next interior visit if it is admissible, else the pending state itself
(no extension: never entering or never returning before the horizon). -/
noncomputable def entryOf (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I) : CRec G I :=
  if h : Entered M ξ outS s₀ H fl cp ρ j s then cs M ξ ρ outS s₀ (Classical.choose h) else s

theorem entryOf_enter (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I) :
    center M (recTest fl) (recTest cp) s (entryOf M ξ outS s₀ H fl cp ρ j s) := by
  unfold entryOf
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact Or.inl rfl

/-- Entry never changes the recorded trace. -/
theorem entry_snd (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I) :
    (entryOf M ξ outS s₀ H fl cp ρ j s).2 = s.2 := by
  rcases entryOf_enter M ξ outS s₀ H fl cp ρ j s with h | ⟨_, _, _, h2, _, _⟩
  · rw [h]
  · exact h2

/-- A departure is made only from a live entry state that comes from an actual visit. -/
def Live (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I) : Prop :=
  Entered M ξ outS s₀ H fl cp ρ j s ∧ ¬ recTest fl (entryOf M ξ outS s₀ H fl cp ρ j s) ∧
    ¬ recTest cp (entryOf M ξ outS s₀ H fl cp ρ j s)

/-- **The policy.**  `m` is the remaining departure budget, `j` the number of interior rows already read,
`ρ` the interior rows read so far (arbitrary beyond `j`), and `s` the pending state.  The continuation
after a departure is chosen separately for each possible row `r`, which is recorded in `ρ` at index `j`. -/
noncomputable def pol : (m j : ℕ) → (ρ : ℕ → Rows I L) → (s : CRec G I) →
    ChildPolicy (childTest M (recTest fl) (recTest cp)) m s
  | 0, j, ρ, s => ChildPolicy.finish (x := entryOf M ξ outS s₀ H fl cp ρ j s)
      (entryOf_enter M ξ outS s₀ H fl cp ρ j s)
  | m + 1, j, ρ, s =>
    if h : Live M ξ outS s₀ H fl cp ρ j s then
      ChildPolicy.depart (x := entryOf M ξ outS s₀ H fl cp ρ j s)
        (entryOf_enter M ξ outS s₀ H fl cp ρ j s) h.2
        (fun r => pol m (j + 1) (Function.update ρ j r)
          (cdepart M.T (entryOf M ξ outS s₀ H fl cp ρ j s) r))
    else ChildPolicy.finish (x := entryOf M ξ outS s₀ H fl cp ρ j s)
      (entryOf_enter M ξ outS s₀ H fl cp ρ j s)

theorem fails_pol_zero (j : ℕ) (ρ : ℕ → Rows I L) (s : CRec G I) (w : Fin 0 → Rows I L) :
    childPolicyFails (pol M ξ outS s₀ H fl cp 0 j ρ s) w ↔
      fl (entryOf M ξ outS s₀ H fl cp ρ j s).2 :=
  Iff.rfl

theorem fails_pol_succ (m j : ℕ) (ρ : ℕ → Rows I L) (s : CRec G I) (w : Fin (m + 1) → Rows I L) :
    childPolicyFails (pol M ξ outS s₀ H fl cp (m + 1) j ρ s) w ↔
      (if _h : Live M ξ outS s₀ H fl cp ρ j s then
        childPolicyFails (pol M ξ outS s₀ H fl cp m (j + 1) (Function.update ρ j (w 0))
          (cdepart M.T (entryOf M ξ outS s₀ H fl cp ρ j s) (w 0))) (Fin.tail w)
       else fl (entryOf M ξ outS s₀ H fl cp ρ j s).2) := by
  by_cases h : Live M ξ outS s₀ H fl cp ρ j s
  · rw [dif_pos h]
    have e : pol M ξ outS s₀ H fl cp (m + 1) j ρ s =
        ChildPolicy.depart (x := entryOf M ξ outS s₀ H fl cp ρ j s)
          (entryOf_enter M ξ outS s₀ H fl cp ρ j s) h.2
          (fun r => pol M ξ outS s₀ H fl cp m (j + 1) (Function.update ρ j r)
            (cdepart M.T (entryOf M ξ outS s₀ H fl cp ρ j s) r)) := by
      simp only [pol, dif_pos h]
    rw [e]
    exact Iff.rfl
  · rw [dif_neg h]
    have e : pol M ξ outS s₀ H fl cp (m + 1) j ρ s =
        ChildPolicy.finish (x := entryOf M ξ outS s₀ H fl cp ρ j s)
          (entryOf_enter M ξ outS s₀ H fl cp ρ j s) := by
      simp only [pol, dif_neg h]
    rw [e]
    exact Iff.rfl

/-- A failed entry state stops the policy. -/
theorem not_live_of_failed (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I)
    (h : fl (entryOf M ξ outS s₀ H fl cp ρ j s).2) : ¬ Live M ξ outS s₀ H fl cp ρ j s :=
  fun hl => hl.2.1 h

/-- A capped entry state stops the policy. -/
theorem not_live_of_capped (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I)
    (h : cp (entryOf M ξ outS s₀ H fl cp ρ j s).2) : ¬ Live M ξ outS s₀ H fl cp ρ j s :=
  fun hl => hl.2.2 h

/-- If no child visit with `j` earlier ones occurs before the horizon (the walk never enters, or never
returns), the policy stops at the pending state. -/
theorem not_live_of_absent (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I)
    (h : ¬ ∃ t, VisitAt M ξ outS s₀ H ρ j t) : ¬ Live M ξ outS s₀ H fl cp ρ j s :=
  fun hl => by
    obtain ⟨t, ht, _⟩ := hl.1
    exact h ⟨t, ht⟩

theorem visitAt_unique (ρ : ℕ → Rows I L) (j : ℕ) {t t' : ℕ}
    (h : VisitAt M ξ outS s₀ H ρ j t) (h' : VisitAt M ξ outS s₀ H ρ j t') : t = t' := by
  obtain ⟨_, hc, hv⟩ := h
  obtain ⟨_, hc', hv'⟩ := h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := strict_after_child M ξ ρ outS s₀ hc hlt
    omega
  · have := strict_after_child M ξ ρ outS s₀ hc' hlt
    omega

theorem visitAt_congr (ρ ρ' : ℕ → Rows I L) (j : ℕ) (hρ : ∀ k < j, ρ k = ρ' k) {t : ℕ}
    (h : VisitAt M ξ outS s₀ H ρ j t) : VisitAt M ξ outS s₀ H ρ' j t := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : visits M ξ ρ outS s₀ t ≤ j := h3.le
  refine ⟨h1, ?_, ?_⟩
  · rw [← drive_congr_le M ξ ρ outS s₀ ρ' j hρ t hv t le_rfl]
    exact h2
  · rw [← visits_congr M ξ ρ outS s₀ ρ' j hρ t hv]
    exact h3

theorem entered_congr (ρ ρ' : ℕ → Rows I L) (j : ℕ) (hρ : ∀ k < j, ρ k = ρ' k) (s : CRec G I)
    (h : Entered M ξ outS s₀ H fl cp ρ j s) : Entered M ξ outS s₀ H fl cp ρ' j s := by
  obtain ⟨t, hv, hc⟩ := h
  refine ⟨t, visitAt_congr M ξ outS s₀ H ρ ρ' j hρ hv, ?_⟩
  rw [← cs_congr M ξ ρ outS s₀ ρ' j hρ t hv.2.2.le]
  exact hc

/-- **The policy uses only previously observed interior rows**: the entry state at a node depends on `ρ`
only through the rows with index `< j`. -/
theorem entryOf_congr (ρ ρ' : ℕ → Rows I L) (j : ℕ) (hρ : ∀ k < j, ρ k = ρ' k) (s : CRec G I) :
    entryOf M ξ outS s₀ H fl cp ρ j s = entryOf M ξ outS s₀ H fl cp ρ' j s := by
  by_cases h : Entered M ξ outS s₀ H fl cp ρ j s
  · have h' := entered_congr M ξ outS s₀ H fl cp ρ ρ' j hρ s h
    unfold entryOf
    rw [dif_pos h, dif_pos h']
    have hs := Classical.choose_spec h
    have hs' := Classical.choose_spec h'
    have e : Classical.choose h = Classical.choose h' :=
      visitAt_unique M ξ outS s₀ H ρ' j (visitAt_congr M ξ outS s₀ H ρ ρ' j hρ hs.1) hs'.1
    rw [e]
    exact cs_congr M ξ ρ outS s₀ ρ' j hρ _ (by rw [← e]; exact hs.1.2.2.le)
  · have h' : ¬ Entered M ξ outS s₀ H fl cp ρ' j s := fun hh =>
      h (entered_congr M ξ outS s₀ H fl cp ρ' ρ j (fun k hk => (hρ k hk).symm) s hh)
    unfold entryOf
    rw [dif_neg h, dif_neg h']

end Policy

/-! ## 3. The policy counts every completed failure -/

section Counting

variable (M : Setup G I L Ξ) (ξ : Ξ) (outS : ℕ → Rows I L) (s₀ : St G I) (H : ℕ)
  (fl cp : List (St G I) → Prop)

/-- `s` is the pending state after `j` departures of the walk driven by the interior stream `inA`. -/
def Pending (inA : ℕ → Rows I L) (j : ℕ) (s : CRec G I) : Prop :=
  (j = 0 ∧ s = (s₀, [])) ∨
    ∃ j' t, j = j' + 1 ∧ VisitAt M ξ outS s₀ H inA j' t ∧
      s = cdepart M.T (cs M ξ inA outS s₀ t) (inA j')

theorem pending_take (inA : ℕ → Rows I L) (j : ℕ) (s : CRec G I)
    (hs : Pending M ξ outS s₀ H inA j s) :
    s.2 = (interiorBefore M ξ inA outS s₀ H).take j := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨j', t, rfl, ⟨htH, hc, hvj⟩, rfl⟩
  · simp
  · have h0 := interiorBefore_succ M ξ inA outS s₀ t
    rw [if_pos hc] at h0
    have hlen : (interiorBefore M ξ inA outS s₀ (t + 1)).length = j' + 1 := by
      rw [interiorBefore_length, visits_succ, if_pos hc, hvj]
    obtain ⟨y, hy⟩ := interiorBefore_prefix M ξ inA outS s₀ (show t + 1 ≤ H by omega)
    have h1 : (cdepart M.T (cs M ξ inA outS s₀ t) (inA j')).2 =
        interiorBefore M ξ inA outS s₀ (t + 1) := h0.symm
    rw [h1, hy, ← hlen, List.take_left]

theorem pending_next (inA : ℕ → Rows I L) (j : ℕ) {t : ℕ}
    (hv : VisitAt M ξ outS s₀ H inA j t) :
    Pending M ξ outS s₀ H inA (j + 1) (cdepart M.T (cs M ξ inA outS s₀ t) (inA j)) :=
  Or.inr ⟨j, t, rfl, hv, rfl⟩

/-- At a pending state, a later child visit gives an admissible entry, unless the pending state is already
failed or capped (in which case the policy has stopped). -/
theorem center_of_visit (inA : ℕ → Rows I L) (j : ℕ) (s : CRec G I)
    (hP : Pending M ξ outS s₀ H inA j s) {t' : ℕ} (hv : VisitAt M ξ outS s₀ H inA j t')
    (hf : ¬ fl s.2) (hc : ¬ cp s.2) :
    center M (recTest fl) (recTest cp) s (cs M ξ inA outS s₀ t') := by
  obtain ⟨ht'H, hct', hvt'⟩ := hv
  rcases hP with ⟨rfl, rfl⟩ | ⟨j', t, rfl, ⟨htH, hct, hvt⟩, rfl⟩
  · -- initial approach
    have hno : ∀ u, u < t' → (drive M ξ inA outS s₀ u).s.1 ∉ M.child := by
      intro u hu hcu
      have := strict_after_child M ξ inA outS s₀ hcu hu
      omega
    by_cases h0 : t' = 0
    · subst h0
      exact Or.inl rfl
    · refine Or.inr ⟨hf, hc, ?_, ?_, hct', ?_⟩
      · intro h
        exact hno 0 (Nat.pos_of_ne_zero h0) h
      · exact initial_record M ξ inA outS s₀ t' hno
      · exact initial_approach M ξ inA outS s₀ t' hno
  · have htt : t < t' := by
      by_contra hle
      have := visits_mono M ξ inA outS s₀ (not_lt.1 hle)
      omega
    have hmid : ∀ u, t < u → u < t' → (drive M ξ inA outS s₀ u).s.1 ∉ M.child := by
      intro u h1 h2 hcu
      have a1 := strict_after_child M ξ inA outS s₀ hcu h2
      have a2 : visits M ξ inA outS s₀ (t + 1) ≤ visits M ξ inA outS s₀ u :=
        visits_mono M ξ inA outS s₀ (by omega)
      have a3 := strict_after_child M ξ inA outS s₀ hct (Nat.lt_succ_self t)
      rw [Nat.succ_eq_add_one] at a3
      omega
    have hk : (drive M ξ inA outS s₀ t).kin = j' := by rw [kin_eq, hvt]
    have key := restricted_enter M ξ inA outS s₀ (recTest fl) (recTest cp) t t' htt hct hct' hmid
    rw [hk] at key
    rcases key with hcen | hf' | hc'
    · exact hcen
    · exact absurd hf' hf
    · exact absurd hc' hc

/-- If an entered visit exists for the padded stream `ρ`, it is the actual visit for `inA`. -/
theorem entered_actual (inA ρ : ℕ → Rows I L) (j : ℕ) (hρ : ∀ k < j, ρ k = inA k) (s : CRec G I)
    (h : Entered M ξ outS s₀ H fl cp ρ j s) :
    ∃ t, VisitAt M ξ outS s₀ H inA j t ∧
      entryOf M ξ outS s₀ H fl cp ρ j s = cs M ξ inA outS s₀ t := by
  have spec := Classical.choose_spec h
  refine ⟨Classical.choose h, visitAt_congr M ξ outS s₀ H ρ inA j hρ spec.1, ?_⟩
  unfold entryOf
  rw [dif_pos h]
  exact cs_congr M ξ ρ outS s₀ inA j hρ _ spec.1.2.2.le

/-- **Every completed failure of the restricted record is counted by the policy.** -/
theorem pol_counts_failure (inA : ℕ → Rows I L) :
    ∀ (m j : ℕ) (ρ : ℕ → Rows I L) (s : CRec G I) (w : Fin m → Rows I L),
      H ≤ j + m → (∀ k < j, ρ k = inA k) → (∀ i : Fin m, w i = inA (j + i)) →
      Pending M ξ outS s₀ H inA j s →
      (∃ k, j ≤ k ∧ k ≤ (interiorBefore M ξ inA outS s₀ H).length ∧
        fl ((interiorBefore M ξ inA outS s₀ H).take k) ∧
        ∀ i < k, ¬ cp ((interiorBefore M ξ inA outS s₀ H).take i)) →
      childPolicyFails (pol M ξ outS s₀ H fl cp m j ρ s) w := by
  intro m
  induction m with
  | zero =>
    intro j ρ s w hbud hρ hw hP hfail
    obtain ⟨k, hjk, hkl, hf, hc⟩ := hfail
    have hs2 := pending_take M ξ outS s₀ H inA j s hP
    have hx2 := entry_snd M ξ outS s₀ H fl cp ρ j s
    have hlen := interiorBefore_length_le M ξ inA outS s₀ H
    have hkj : k = j := by omega
    rw [hkj] at hf
    exact (fails_pol_zero M ξ outS s₀ H fl cp j ρ s w).2 (by rw [hx2, hs2]; exact hf)
  | succ m ih =>
    intro j ρ s w hbud hρ hw hP hfail
    obtain ⟨k, hjk, hkl, hf, hc⟩ := hfail
    have hs2 := pending_take M ξ outS s₀ H inA j s hP
    have hx2 := entry_snd M ξ outS s₀ H fl cp ρ j s
    have hleaf : fl ((interiorBefore M ξ inA outS s₀ H).take j) →
        childPolicyFails (pol M ξ outS s₀ H fl cp (m + 1) j ρ s) w := by
      intro hfj
      have hfx : fl (entryOf M ξ outS s₀ H fl cp ρ j s).2 := by rw [hx2, hs2]; exact hfj
      refine (fails_pol_succ M ξ outS s₀ H fl cp m j ρ s w).2 ?_
      rw [dif_neg (not_live_of_failed M ξ outS s₀ H fl cp ρ j s hfx)]
      exact hfx
    by_cases hlt : j < k
    · have hnc : ¬ cp ((interiorBefore M ξ inA outS s₀ H).take j) := hc j hlt
      by_cases hfj : fl ((interiorBefore M ξ inA outS s₀ H).take j)
      · exact hleaf hfj
      · have hjl : j < visits M ξ inA outS s₀ H := by
          rw [← interiorBefore_length]
          omega
        obtain ⟨t', ht'H, hct', hvt'⟩ := exists_visit M ξ inA outS s₀ j H hjl
        have hvis : VisitAt M ξ outS s₀ H inA j t' := ⟨ht'H, hct', hvt'⟩
        have hcen := center_of_visit M ξ outS s₀ H fl cp inA j s hP hvis
          (by rw [hs2]; exact hfj) (by rw [hs2]; exact hnc)
        have hent : Entered M ξ outS s₀ H fl cp ρ j s := by
          refine ⟨t', visitAt_congr M ξ outS s₀ H inA ρ j (fun k hk => (hρ k hk).symm) hvis, ?_⟩
          rw [cs_congr M ξ ρ outS s₀ inA j hρ t'
            (visitAt_congr M ξ outS s₀ H inA ρ j (fun k hk => (hρ k hk).symm) hvis).2.2.le]
          exact hcen
        have hlive : Live M ξ outS s₀ H fl cp ρ j s :=
          ⟨hent, fun h => hfj (by rw [← hs2, ← hx2]; exact h),
            fun h => hnc (by rw [← hs2, ← hx2]; exact h)⟩
        obtain ⟨t'', hvis'', hxt⟩ := entered_actual M ξ outS s₀ H fl cp inA ρ j hρ s hent
        have hw0 : w 0 = inA j := by simpa using hw 0
        refine (fails_pol_succ M ξ outS s₀ H fl cp m j ρ s w).2 ?_
        rw [dif_pos hlive]
        refine ih (j + 1) (Function.update ρ j (w 0))
          (cdepart M.T (entryOf M ξ outS s₀ H fl cp ρ j s) (w 0)) (Fin.tail w)
          (by omega) ?_ ?_ ?_ ⟨k, hlt, hkl, hf, hc⟩
        · intro k' hk'
          by_cases h : k' = j
          · rw [Function.update_apply, if_pos h, h]
            exact hw0
          · rw [Function.update_apply, if_neg h]
            exact hρ k' (by omega)
        · intro i
          show w i.succ = inA (j + 1 + ↑i)
          simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 (i : ℕ)] using hw i.succ
        · have := pending_next M ξ outS s₀ H inA j hvis''
          rw [hxt, hw0]
          exact this
    · have hkj : k = j := le_antisymm (not_lt.1 hlt) hjk
      rw [hkj] at hf
      exact hleaf hf

/-- The interior stream determined by the first `n` rows `w` and a filler `ρ₀`. -/
def inOf (n : ℕ) (w : Fin n → Rows I L) (ρ₀ : ℕ → Rows I L) : ℕ → Rows I L :=
  fun k => if h : k < n then w ⟨k, h⟩ else ρ₀ k

/-- **Comparison with the actual failure event.**  If the budget covers the horizon (`H ≤ n`), every
completed failure of the restricted record, read from the rows `w`, is a failure of the constructed
policy on the same rows. -/
theorem policy_counts_failure (ρ₀ : ℕ → Rows I L) (n : ℕ) (hn : H ≤ n) (w : Fin n → Rows I L)
    (hfail : CompletedFail fl cp (interiorBefore M ξ (inOf n w ρ₀) outS s₀ H)) :
    childPolicyFails (pol M ξ outS s₀ H fl cp n 0 ρ₀ (s₀, [])) w := by
  obtain ⟨k, hkl, hf, hc⟩ := hfail
  refine pol_counts_failure M ξ outS s₀ H fl cp (inOf n w ρ₀) n 0 ρ₀ (s₀, []) w (by omega)
    (fun k hk => absurd hk (Nat.not_lt_zero k)) ?_ (Or.inl ⟨rfl, rfl⟩)
    ⟨k, Nat.zero_le _, hkl, hf, hc⟩
  intro i
  simp [inOf]

end Counting

/-! ## 4. Measurability of the failure event -/

section Meas

variable {X : Type*} [MeasurableSpace X]

/-- `f` has measurable level sets.  For countably valued maps this is measurability for the discrete
σ-algebra on the codomain; no measurable structure on the codomain (states, records) is needed. -/
def Lvl {β : Type*} (f : X → β) : Prop := ∀ b, MeasurableSet {x | f x = b}

theorem Lvl.const {β : Type*} (c : β) : Lvl (fun _ : X => c) :=
  fun b => MeasurableSet.const (c = b)

theorem Lvl.of_measurable {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] {f : X → β}
    (hf : Measurable f) : Lvl f :=
  fun b => hf (measurableSet_singleton b)

theorem Lvl.precomp {Y β : Type*} [MeasurableSpace Y] {φ : X → Y} (hφ : Measurable φ) {f : Y → β}
    (hf : Lvl f) : Lvl (fun x => f (φ x)) :=
  fun b => hφ (hf b)

theorem Lvl.measurableSet_pred {β : Type*} [Countable β] {f : X → β} (hf : Lvl f) (P : β → Prop) :
    MeasurableSet {x | P (f x)} := by
  have e : {x | P (f x)} = ⋃ b ∈ {b | P b}, {x | f x = b} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun h => ⟨f x, h, rfl⟩, fun ⟨b, hb, hx⟩ => by rw [hx]; exact hb⟩
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => hf b

theorem Lvl.comp {β γ : Type*} [Countable β] {f : X → β} (hf : Lvl f) (g : β → γ) :
    Lvl (fun x => g (f x)) :=
  fun c => hf.measurableSet_pred (fun b => g b = c)

theorem Lvl.pair {β γ : Type*} {f : X → β} {g : X → γ} (hf : Lvl f) (hg : Lvl g) :
    Lvl (fun x => (f x, g x)) := by
  intro p
  have e : {x | (f x, g x) = p} = {x | f x = p.1} ∩ {x | g x = p.2} := by
    ext x
    simp [Prod.ext_iff]
  rw [e]
  exact (hf _).inter (hg _)

/-- A map that looks up a measurable index in a countable family. -/
theorem Lvl.dep {κ β : Type*} [Countable κ] {K : X → κ} (hK : Lvl K) {f : κ → X → β}
    (hf : ∀ k, Lvl (f k)) : Lvl (fun x => f (K x) x) := by
  intro b
  have e : {x | f (K x) x = b} = ⋃ k, ({x | K x = k} ∩ {x | f k x = b}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨K x, rfl, h⟩, fun ⟨k, hk, h⟩ => by rw [hk]; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun k => (hK k).inter (hf k b)

end Meas

instance DS.instCountable [Countable (St G I)] : Countable (DS G I) :=
  Function.Injective.countable (f := fun d : DS G I => (d.s, d.kin, d.kout, d.hist)) (by
    rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl)

/-- **Hypothesis on the primitive controller.**  `Setup` only assumes `pc_mem` and `pc_marked` (facts
about its values), nothing about its dependence on the auxiliary data `ξ`.  We need: for each fixed
history and post-exit state, the level sets of `ξ ↦ pc ξ h z` are measurable.  It is used only in
`lvl_drive`, to see that a controller call is a measurable function of the exterior data. -/
def PcLvl [MeasurableSpace Ξ] (M : Setup G I L Ξ) : Prop :=
  ∀ h z, Lvl (fun ξ : Ξ => M.pc ξ h z)

/-- `stepD` with the controller value `c` and exterior row `r` supplied from outside. -/
noncomputable def stepAt (M : Setup G I L Ξ) (inA : ℕ → Rows I L) (d : DS G I) (r : Rows I L)
    (c : St G I) : DS G I :=
  if d.s.1 ∈ M.child then
    { s := if (tick M.T (inA d.kin) d.s).1 ∈ M.parent then tick M.T (inA d.kin) d.s else c
      kin := d.kin + 1, kout := d.kout, hist := d.hist ++ [d.s] }
  else
    { s := if (tick M.T r d.s).1 ∈ M.parent then tick M.T r d.s else c
      kin := d.kin, kout := d.kout + 1, hist := d.hist ++ [d.s] }

/-- The arguments `(history, post-exit state)` at which the controller is consulted. -/
noncomputable def ctlArg (M : Setup G I L Ξ) (inA : ℕ → Rows I L) (d : DS G I) (r : Rows I L) :
    List (St G I) × St G I :=
  (d.hist ++ [d.s], if d.s.1 ∈ M.child then tick M.T (inA d.kin) d.s else tick M.T r d.s)

noncomputable def Fstep (M : Setup G I L Ξ) (inA : ℕ → Rows I L) (p : DS G I × Rows I L) (ξ : Ξ) :
    DS G I :=
  stepAt M inA p.1 p.2 (M.pc ξ (ctlArg M inA p.1 p.2).1 (ctlArg M inA p.1 p.2).2)

theorem stepD_eq (M : Setup G I L Ξ) (ξ : Ξ) (inA outS : ℕ → Rows I L) (d : DS G I) :
    stepD M ξ inA outS d = Fstep M inA (d, outS d.kout) ξ := by
  unfold stepD Fstep stepAt ctlArg
  by_cases h : d.s.1 ∈ M.child
  · simp [h]
  · simp [h]

section MeasDrive

variable [MeasurableSpace Ξ] [MeasurableSpace L] [Countable (St G I)] [Countable (Rows I L)]
  [MeasurableSingletonClass (Rows I L)]

/-- The drive at tick `t` is a countably valued measurable function of the exterior data
`(ξ, outS)`, for a fixed interior stream. -/
theorem lvl_drive (M : Setup G I L Ξ) (hpc : PcLvl M) (inA : ℕ → Rows I L) (s₀ : St G I) (t : ℕ) :
    Lvl (fun x : Ξ × (ℕ → Rows I L) => drive M x.1 inA x.2 s₀ t) := by
  induction t with
  | zero => exact Lvl.const _
  | succ t ih =>
    have hk : Lvl (fun x : Ξ × (ℕ → Rows I L) => (drive M x.1 inA x.2 s₀ t).kout) :=
      ih.comp (fun d => d.kout)
    have hr : Lvl (fun x : Ξ × (ℕ → Rows I L) => x.2 (drive M x.1 inA x.2 s₀ t).kout) :=
      hk.dep (f := fun k x => x.2 k)
        (fun k => Lvl.of_measurable ((measurable_pi_apply k).comp measurable_snd))
    have hK : Lvl (fun x : Ξ × (ℕ → Rows I L) =>
        (drive M x.1 inA x.2 s₀ t, x.2 (drive M x.1 inA x.2 s₀ t).kout)) := ih.pair hr
    have hdep : Lvl (fun x : Ξ × (ℕ → Rows I L) =>
        Fstep M inA (drive M x.1 inA x.2 s₀ t, x.2 (drive M x.1 inA x.2 s₀ t).kout) x.1) := by
      refine hK.dep (f := fun p x => Fstep M inA p x.1) ?_
      intro p
      exact (Lvl.precomp measurable_fst
        (hpc (ctlArg M inA p.1 p.2).1 (ctlArg M inA p.1 p.2).2)).comp
          (fun c => stepAt M inA p.1 p.2 c)
    have e : (fun x : Ξ × (ℕ → Rows I L) => drive M x.1 inA x.2 s₀ (t + 1)) =
        fun x => Fstep M inA (drive M x.1 inA x.2 s₀ t, x.2 (drive M x.1 inA x.2 s₀ t).kout) x.1 := by
      funext x
      exact (drive_succ M x.1 inA x.2 s₀ t).trans (stepD_eq M x.1 inA x.2 _)
    rw [e]
    exact hdep

theorem lvl_interior (M : Setup G I L Ξ) (hpc : PcLvl M) (inA : ℕ → Rows I L) (s₀ : St G I)
    (t : ℕ) :
    Lvl (fun x : Ξ × (ℕ → Rows I L) => interiorBefore M x.1 inA x.2 s₀ t) := by
  induction t with
  | zero =>
    have e : (fun x : Ξ × (ℕ → Rows I L) => interiorBefore M x.1 inA x.2 s₀ 0) =
        fun _ => ([] : List (St G I)) := by
      funext x
      simp [interiorBefore]
    rw [e]
    exact Lvl.const _
  | succ t ih =>
    have hp : Lvl (fun x : Ξ × (ℕ → Rows I L) =>
        (interiorBefore M x.1 inA x.2 s₀ t, (drive M x.1 inA x.2 s₀ t).s)) :=
      ih.pair ((lvl_drive M hpc inA s₀ t).comp (fun d => d.s))
    have hq := hp.comp (fun p : List (St G I) × St G I =>
      p.1 ++ (if p.2.1 ∈ M.child then [p.2] else []))
    have e : (fun x : Ξ × (ℕ → Rows I L) => interiorBefore M x.1 inA x.2 s₀ (t + 1)) =
        fun x => (fun p : List (St G I) × St G I =>
          p.1 ++ (if p.2.1 ∈ M.child then [p.2] else []))
          (interiorBefore M x.1 inA x.2 s₀ t, (drive M x.1 inA x.2 s₀ t).s) := by
      funext x
      exact interiorBefore_succ M x.1 inA x.2 s₀ t
    rw [e]
    exact hq

/-- The failure event, as a set of (exterior data, interior rows). -/
def failSet (M : Setup G I L Ξ) (s₀ : St G I) (H : ℕ) (fl cp : List (St G I) → Prop) (n : ℕ)
    (ρ₀ : ℕ → Rows I L) : Set ((Ξ × (ℕ → Rows I L)) × (Fin n → Rows I L)) :=
  {z | CompletedFail fl cp (interiorBefore M z.1.1 (inOf n z.2 ρ₀) z.1.2 s₀ H)}

/-- **Measurability of the failure event jointly in the exterior data and the interior rows.** -/
theorem measurableSet_fail_joint (M : Setup G I L Ξ) (hpc : PcLvl M) (s₀ : St G I) (H : ℕ)
    (fl cp : List (St G I) → Prop) (n : ℕ) (ρ₀ : ℕ → Rows I L) :
    MeasurableSet (failSet M s₀ H fl cp n ρ₀) := by
  have e : failSet M s₀ H fl cp n ρ₀ = ⋃ w : Fin n → Rows I L,
      ({x : Ξ × (ℕ → Rows I L) |
        CompletedFail fl cp (interiorBefore M x.1 (inOf n w ρ₀) x.2 s₀ H)} ×ˢ {w}) := by
    ext ⟨x, w⟩
    simp only [failSet, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨w, h, rfl⟩
    · rintro ⟨w', h, rfl⟩
      exact h
  rw [e]
  exact MeasurableSet.iUnion fun w =>
    ((lvl_interior M hpc (inOf n w ρ₀) s₀ H).measurableSet_pred (CompletedFail fl cp)).prod
      (measurableSet_singleton w)

end MeasDrive

/-! ## 5. Averaging over the exterior data -/

/-- **Fubini step.**  If on every slice the failure event is contained in the failure set `B x` of a
policy, and every `B x` has mass `≤ q`, then `(μ ⊗ ν')(F × Y ∩ E) ≤ q μ(F)`.  Every `x` is treated, null
singletons included. -/
theorem fubini_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν' : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν'] {E : Set (X × Y)}
    (hE : MeasurableSet E) {F : Set X} (hF : MeasurableSet F) (B : X → Set Y)
    (hB : ∀ x y, (x, y) ∈ E → y ∈ B x) (q : ℝ) (hq : ∀ x, ν'.real (B x) ≤ q) :
    (μ.prod ν') (Prod.fst ⁻¹' F ∩ E) ≤ ENNReal.ofReal q * μ F := by
  rw [Measure.prod_apply ((measurable_fst hF).inter hE)]
  calc ∫⁻ x, ν' (Prod.mk x ⁻¹' (Prod.fst ⁻¹' F ∩ E)) ∂μ
      ≤ ∫⁻ x, F.indicator (fun _ => ENNReal.ofReal q) x ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ F
        · rw [Set.indicator_of_mem hx]
          calc ν' (Prod.mk x ⁻¹' (Prod.fst ⁻¹' F ∩ E)) ≤ ν' (B x) :=
                measure_mono fun y hy => hB x y hy.2
            _ = ENNReal.ofReal (ν'.real (B x)) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
            _ ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal (hq x)
        · rw [Set.indicator_of_not_mem hx]
          have e : Prod.mk x ⁻¹' (Prod.fst ⁻¹' F ∩ E) = ∅ := by
            ext y
            simp [hx]
          rw [e]
          simp
    _ = ENNReal.ofReal q * μ F := lintegral_indicator_const hF _

/-! ### The law of the streams -/

section StreamsLaw

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSpace Ξ]
  (S : Streams Ω I L Ξ)

/-- The sources of the exterior data: the auxiliary data and the exterior arrays. -/
def IsExt : Src → Prop
  | .inn _ => False
  | _ => True

/-- The first `n` interior arrays. -/
def IsWin (n : ℕ) : Src → Prop
  | .inn k => k < n
  | _ => False

/-- The auxiliary data together with the exterior rows. -/
def Streams.xData : Ω → Ξ × (ℕ → Rows I L) := fun ω => (S.ext ω, fun k => S.outRow k ω)

/-- The first `n` interior rows. -/
def Streams.wData (n : ℕ) : Ω → (Fin n → Rows I L) := fun ω i => S.inRow i ω

theorem Streams.measX : Measurable S.xData :=
  S.measExt.prodMk (measurable_pi_iff.2 fun k => S.measOut k)

theorem Streams.measW (n : ℕ) : Measurable (S.wData n) :=
  measurable_pi_iff.2 fun i => S.measIn i

theorem Streams.measExt_sup (T : Set Src) (h : Src.init ∈ T) :
    @Measurable Ω Ξ (⨆ s ∈ T, S.src s) _ S.ext := by
  have h1 : @Measurable Ω Ξ (S.src Src.init) _ S.ext := comap_measurable S.ext
  exact h1.mono (le_iSup₂ (f := fun s (_ : s ∈ T) => S.src s) Src.init h) le_rfl

theorem Streams.measIn_sup (T : Set Src) (k : ℕ) (h : Src.inn k ∈ T) :
    @Measurable Ω (Rows I L) (⨆ s ∈ T, S.src s) _ (S.inRow k) := by
  have h1 : @Measurable Ω (Rows I L) (S.src (Src.inn k)) _ (S.inRow k) :=
    comap_measurable (S.inRow k)
  exact h1.mono (le_iSup₂ (f := fun s (_ : s ∈ T) => S.src s) (Src.inn k) h) le_rfl

theorem Streams.measOut_sup (T : Set Src) (k : ℕ) (h : Src.out k ∈ T) :
    @Measurable Ω (Rows I L) (⨆ s ∈ T, S.src s) _ (S.outRow k) := by
  have h1 : @Measurable Ω (Rows I L) (S.src (Src.out k)) _ (S.outRow k) :=
    comap_measurable (S.outRow k)
  exact h1.mono (le_iSup₂ (f := fun s (_ : s ∈ T) => S.src s) (Src.out k) h) le_rfl

theorem Streams.comap_xData_le (T : Set Src) (h0 : Src.init ∈ T) (h1 : ∀ k, Src.out k ∈ T) :
    MeasurableSpace.comap S.xData inferInstance ≤ ⨆ s ∈ T, S.src s := by
  have h : @Measurable Ω _ (⨆ s ∈ T, S.src s) _ S.xData :=
    (S.measExt_sup T h0).prodMk
      (@measurable_pi_lambda Ω ℕ _ (⨆ s ∈ T, S.src s) _ _ fun k => S.measOut_sup T k (h1 k))
  exact h.comap_le

theorem Streams.comap_wData_le (n : ℕ) :
    MeasurableSpace.comap (S.wData n) inferInstance ≤ ⨆ s ∈ {s : Src | IsWin n s}, S.src s := by
  have h : @Measurable Ω _ (⨆ s ∈ {s : Src | IsWin n s}, S.src s) _ (S.wData n) :=
    @measurable_pi_lambda Ω (Fin n) _ (⨆ s ∈ {s : Src | IsWin n s}, S.src s) _ _
      fun i => S.measIn_sup {s : Src | IsWin n s} i.1 (by simp [IsWin])
  exact h.comap_le

/-- The exterior data is independent of the first `n` interior rows. -/
theorem Streams.indep_xw (n : ℕ) : IndepFun S.xData (S.wData n) S.P := by
  haveI := S.prob
  rw [IndepFun_iff_Indep]
  have hdisj : Disjoint {s : Src | IsExt s} {s : Src | IsWin n s} :=
    Set.disjoint_left.2 fun s hA hB => by
      cases s <;> simp_all [IsExt, IsWin]
  have hI := indep_iSup_of_disjoint (μ := S.P) (m := S.src) S.src_le S.indep hdisj
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left hI
      (S.comap_xData_le _ (by simp [IsExt]) (fun k => by simp [IsExt])))
    (S.comap_wData_le n)

/-- The interior arrays are i.i.d., built from `Streams.fresh`. -/
theorem Streams.inbox (s : ℕ → Set (Rows I L)) (hs : ∀ k, MeasurableSet (s k)) (m : ℕ) :
    S.P {ω | ∀ i < m, S.inRow i ω ∈ s i} = ∏ i ∈ Finset.range m, S.ν (s i) := by
  haveI := S.prob
  induction m with
  | zero => simp
  | succ m ih =>
    have hE : MeasurableSet[S.past m] {ω | ∀ i < m, S.inRow i ω ∈ s i} := by
      have e : {ω | ∀ i < m, S.inRow i ω ∈ s i} = ⋂ i ∈ Finset.range m, S.inRow i ⁻¹' s i := by
        ext ω
        simp
      rw [e]
      refine Finset.measurableSet_biInter _ fun i hi => ?_
      have hi' : i < m := Finset.mem_range.1 hi
      have hle : S.src (Src.inn i) ≤ S.past m :=
        le_iSup₂ (f := fun s (_ : s ∈ {s : Src | IsPast m s}) => S.src s) (Src.inn i) hi'
      exact hle _ (show MeasurableSet[S.src (Src.inn i)] (S.inRow i ⁻¹' s i) from
        comap_measurable (S.inRow i) (hs i))
    have e : {ω | ∀ i < m + 1, S.inRow i ω ∈ s i} =
        {ω | ∀ i < m, S.inRow i ω ∈ s i} ∩ S.inRow m ⁻¹' s m := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨fun i hi => h i (by omega), h m (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        by_cases him : i < m
        · exact h1 i him
        · have him : i = m := by omega
          rw [him]
          exact h2
    rw [e, S.fresh m hE (hs m), ih, Finset.prod_range_succ]

theorem Streams.map_wData (n : ℕ) : S.P.map (S.wData n) = iid S.ν n := by
  haveI := S.prob
  haveI : IsProbabilityMeasure S.ν := by
    rw [← S.lawIn 0]
    exact isProbabilityMeasure_map (S.measIn 0).aemeasurable
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (S.measW n) (MeasurableSet.univ_pi hs)]
  let s' : ℕ → Set (Rows I L) := fun k => if h : k < n then s ⟨k, h⟩ else Set.univ
  have hs' : ∀ k, MeasurableSet (s' k) := by
    intro k
    by_cases h : k < n
    · simp only [s', dif_pos h]
      exact hs ⟨k, h⟩
    · simp only [s', dif_neg h]
      exact MeasurableSet.univ
  have e : S.wData n ⁻¹' Set.pi Set.univ s = {ω | ∀ i < n, S.inRow i ω ∈ s' i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_setOf_eq]
    constructor
    · intro h i hi
      simp only [s', dif_pos hi]
      exact h ⟨i, hi⟩
    · intro h i
      have := h i i.2
      simpa [s', i.2, Streams.wData] using this
  rw [e, S.inbox s' hs' n, ← Fin.prod_univ_eq_prod_range (fun k => S.ν (s' k)) n]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [s', i.2]

/-- **The product law**: the exterior data and the first `n` interior rows are independent, with the
latter i.i.d. `ν`. -/
theorem Streams.joint_law (n : ℕ) :
    S.P.map (fun ω => (S.xData ω, S.wData n ω)) = (S.P.map S.xData).prod (iid S.ν n) := by
  haveI := S.prob
  have h := (indepFun_iff_map_prod_eq_prod_map_map S.measX.aemeasurable
    (S.measW n).aemeasurable).1 (S.indep_xw n)
  rw [h, S.map_wData n]

end StreamsLaw

/-! ## 6. The export -/

section Export2

variable [MeasurableSpace Ξ] [MeasurableSpace L] [Countable (St G I)] [Countable (Rows I L)]
  [MeasurableSingletonClass (Rows I L)]

/-- **Conditioning on the exterior data.**  Let `n ≥ H` (the budget covers the horizon).  Suppose every
deterministic child policy for the test `(fl, cp)` from the pending state `(s₀, [])` has failure
probability at most `q` for i.i.d. interior rows.  Then for every event `F` measurable with respect to the
auxiliary data and the exterior rows,
`P(F ∩ {the restricted child record has a completed failure}) ≤ q · P(F)`.
`ρ₀` is an arbitrary filler stream used only at unobserved indices. -/
theorem restricted_child_failure_bound {Ω : Type*} [MeasurableSpace Ω]
    (S : Streams Ω I L Ξ) (M : Setup G I L Ξ) (hpc : PcLvl M) (s₀ : St G I) (H n : ℕ)
    (hn : H ≤ n) (ρ₀ : ℕ → Rows I L) (fl cp : List (St G I) → Prop) (q : ℝ)
    (hq : ∀ A : ChildPolicy (childTest M (recTest fl) (recTest cp)) n (s₀, []),
      (iid S.ν n).real {w | childPolicyFails A w} ≤ q)
    {F : Set Ω} (hF : MeasurableSet[MeasurableSpace.comap S.xData inferInstance] F) :
    S.P (F ∩ {ω | CompletedFail fl cp (interiorBefore M (S.ext ω) (fun k => S.inRow k ω)
        (fun k => S.outRow k ω) s₀ H)}) ≤ ENNReal.ofReal q * S.P F := by
  haveI := S.prob
  haveI hν : IsProbabilityMeasure S.ν := by
    rw [← S.lawIn 0]
    exact isProbabilityMeasure_map (S.measIn 0).aemeasurable
  haveI : IsProbabilityMeasure (S.P.map S.xData) := isProbabilityMeasure_map S.measX.aemeasurable
  obtain ⟨F', hF', rfl⟩ := MeasurableSpace.measurableSet_comap.1 hF
  have hE : MeasurableSet (failSet M s₀ H fl cp n ρ₀) :=
    measurableSet_fail_joint M hpc s₀ H fl cp n ρ₀
  have hpt : ∀ ω, CompletedFail fl cp (interiorBefore M (S.ext ω) (fun k => S.inRow k ω)
      (fun k => S.outRow k ω) s₀ H) ↔ (S.xData ω, S.wData n ω) ∈ failSet M s₀ H fl cp n ρ₀ := by
    intro ω
    have hin : ∀ k < n, (fun k => S.inRow k ω) k = inOf n (S.wData n ω) ρ₀ k := by
      intro k hk
      simp [inOf, hk, Streams.wData]
    have e := interiorBefore_trunc M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀
      (inOf n (S.wData n ω) ρ₀) H n hn hin
    exact Iff.of_eq (congrArg (CompletedFail fl cp) e)
  have hset : S.xData ⁻¹' F' ∩ {ω | CompletedFail fl cp (interiorBefore M (S.ext ω)
      (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H)} =
      (fun ω => (S.xData ω, S.wData n ω)) ⁻¹'
        (Prod.fst ⁻¹' F' ∩ failSet M s₀ H fl cp n ρ₀) := by
    ext ω
    exact ⟨fun h => ⟨h.1, (hpt ω).1 h.2⟩, fun h => ⟨h.1, (hpt ω).2 h.2⟩⟩
  have hmeasXW : Measurable (fun ω => (S.xData ω, S.wData n ω)) :=
    S.measX.prodMk (S.measW n)
  have hmeasSet : MeasurableSet (Prod.fst ⁻¹' F' ∩ failSet M s₀ H fl cp n ρ₀) :=
    (measurable_fst hF').inter hE
  rw [hset, ← Measure.map_apply hmeasXW hmeasSet, S.joint_law n,
    ← Measure.map_apply S.measX hF']
  exact fubini_bound (S.P.map S.xData) (iid S.ν n) hE hF'
    (fun x => {w | childPolicyFails (pol M x.1 x.2 s₀ H fl cp n 0 ρ₀ (s₀, [])) w})
    (fun x w h => policy_counts_failure M x.1 x.2 s₀ H fl cp ρ₀ n hn w h) q
    (fun x => hq (pol M x.1 x.2 s₀ H fl cp n 0 ρ₀ (s₀, [])))

/-- **The bound used by the parent induction** (`F` the whole space). -/
theorem restricted_child_failure_prob {Ω : Type*} [MeasurableSpace Ω]
    (S : Streams Ω I L Ξ) (M : Setup G I L Ξ) (hpc : PcLvl M) (s₀ : St G I) (H n : ℕ)
    (hn : H ≤ n) (ρ₀ : ℕ → Rows I L) (fl cp : List (St G I) → Prop) (q : ℝ)
    (hq : ∀ A : ChildPolicy (childTest M (recTest fl) (recTest cp)) n (s₀, []),
      (iid S.ν n).real {w | childPolicyFails A w} ≤ q) :
    S.P {ω | CompletedFail fl cp (interiorBefore M (S.ext ω) (fun k => S.inRow k ω)
        (fun k => S.outRow k ω) s₀ H)} ≤ ENNReal.ofReal q := by
  haveI := S.prob
  have h := restricted_child_failure_bound S M hpc s₀ H n hn ρ₀ fl cp q hq
    (F := Set.univ) MeasurableSet.univ
  simpa using h

/-- Averaging the deterministic strict-before-cap bound over the exterior data.
The child test counts a failing window only while its last prefix is uncapped. -/
theorem restricted_child_failure_before_cap {Ω : Type*} [MeasurableSpace Ω]
    (S : Streams Ω I L Ξ) (M : Setup G I L Ξ) (hpc : PcLvl M) (s₀ : St G I) (H n : ℕ)
    (hn : H ≤ n) (ρ₀ : ℕ → Rows I L) (fl cp : List (St G I) → Prop) (q : ℝ)
    (hq : ∀ A : ChildPolicy (childTest M (recTest (fun xs => fl xs ∧ ¬ cp xs)) (recTest cp))
        n (s₀, []), (iid S.ν n).real {w | childPolicyFails A w} ≤ q)
    {F : Set Ω} (hF : MeasurableSet[MeasurableSpace.comap S.xData inferInstance] F) :
    S.P (F ∩ {ω | BeforeCapFail fl cp (interiorBefore M (S.ext ω) (fun k => S.inRow k ω)
        (fun k => S.outRow k ω) s₀ H)}) ≤ ENNReal.ofReal q * S.P F := by
  simpa only [beforeCapFail_iff] using
    restricted_child_failure_bound S M hpc s₀ H n hn ρ₀ (fun xs => fl xs ∧ ¬ cp xs) cp q hq hF

end Export2

#print axioms policy_counts_failure
#print axioms fails_pol_succ
#print axioms entryOf_congr
#print axioms completedFail_horizon_mono
#print axioms measurableSet_fail_joint
#print axioms fubini_bound
#print axioms Streams.joint_law
#print axioms restricted_child_failure_bound
#print axioms restricted_child_failure_prob
#print axioms restricted_child_failure_before_cap

end ORRW.ChildRestriction
