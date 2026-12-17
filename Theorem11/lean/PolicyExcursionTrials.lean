/-
  Task 62.  Excursion trials of the stopped policy record and the parent-cap budget that pays for them.

  Manuscript: `ORRW.tex`, Lemma `log`, the paragraph "Start excursions upon entry to
  `B_{tR} ∖ U_L` before `T`, ending at `T` or first exit from `B_{(t+ξ/2)R}`. Restart after exit.
  Each has probability at least `p_ξ > 0` of ending at `T` or recording `R²` visits to `B_R`..."

  UNCHECKED: this file has not been compiled by its author (no built mathlib was available).

  Proved here (no unproved placeholders, no axioms):
  * `firstAfter`, `occupationStop_firstAfter`: the first tick `≥ a` of a history-determined predicate,
    after a history stopping rule, is a history stopping rule.
  * `excStart`, `excEnd`: excursion starts and ends.  `excStart j` is the first tick `≥ excEnd (j-1)`
    (`≥ 0` for `j = 0`) that is an entrance (`s < T`, `Y s ∈ B_{tR} ∖ U_L`) or `≥ T` (a padded start).
    `excEnd j` is the first tick `> excStart j` that is `≥ T` or outside `B_{(t+ξ/2)R}`.
    `excStart_stop`, `excEnd_stop`: both are `occupationStop`s.
  * `excScore`, `excVisits`: one score in `{0,1}`; it is `1` at a padded start, at a terminal excursion
    (`T ≤ excEnd`) and at an excursion with at least `R²` visits to `B_R`.
    `excScore_known`: the sum of the previous scores is determined by the observed history.
  * `tube_success`: the implication "tracked tube path ⟹ actual excursion score `1`".
  * `excursionTrials`: the `OccupationTrials` structure with its `localTest` (padded case and live case
    through `scoreProxyOfTube`).
  * `excCount` (field `N`), `excVisits` (field `visits`), `excPaid`, `excParentCap`: the two inequalities
    consumed by `lemma35`.
  * `policyHistData`, `policy_occBall_le`: the policy record has the history data, and its ticks in `B_R`
    before the horizon number at most `M + 1`, from `¬capped` at every departure.
  * `policy_excursion_inputs`: the five fields `exc`, `N`, `visits`, `paid`, `parentCap` of
    `LogOccupationInputs`, for `Y = policyPath`, `T = violationStop …`.

  NOT proved here (explicit hypotheses `TubeMass` and `HoleMass`, quoted in the README):
  * `TubeMass`: the Brownian tube probability `≥ p_ξ`, uniformly in the start, for the covariance of
    `OccupationBrownian`;
  * `HoleMass`: the walk-side mass of the event that one excursion window comes within `5r` of a centre.
-/
import PolicyLogOccupation

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

/-! ## 1. The first tick after a stopping rule -/

section FirstAfter

variable {Ω H : Type*}

/-- Histories of shorter length are read off histories of longer length. -/
def HistPrefix (hist : ℕ → Ω → H) : Prop :=
  ∀ n n' w v, n ≤ n' → hist n' w = hist n' v → hist n w = hist n v

/-- A predicate of the tick `n` that is determined by the history of length `n`. -/
def HistDet (hist : ℕ → Ω → H) (Q : Ω → ℕ → Prop) : Prop :=
  ∀ n w v, hist n w = hist n v → (Q w n ↔ Q v n)

/-- The first tick `≥ a w` satisfying `Q`. -/
noncomputable def firstAfter (a : Ω → ℕ) (Q : Ω → ℕ → Prop) (w : Ω) : ℕ :=
  sInf {s | a w ≤ s ∧ Q w s}

theorem firstAfter_spec (a : Ω → ℕ) (Q : Ω → ℕ → Prop) (ex : ∀ w, ∃ s, a w ≤ s ∧ Q w s)
    (w : Ω) : a w ≤ firstAfter a Q w ∧ Q w (firstAfter a Q w) := by
  have h := Nat.sInf_mem (s := {s | a w ≤ s ∧ Q w s}) (ex w)
  exact h

theorem firstAfter_le {a : Ω → ℕ} {Q : Ω → ℕ → Prop} {w : Ω} {s : ℕ} (hs : a w ≤ s)
    (hq : Q w s) : firstAfter a Q w ≤ s := by
  unfold firstAfter
  exact Nat.sInf_le ⟨hs, hq⟩

theorem firstAfter_not {a : Ω → ℕ} {Q : Ω → ℕ → Prop} {w : Ω} {s : ℕ}
    (hs : s < firstAfter a Q w) (ha : a w ≤ s) : ¬ Q w s :=
  fun hq => absurd (firstAfter_le ha hq) (not_le.2 hs)

/-- **The first tick after a stopping rule is a stopping rule.** -/
theorem occupationStop_firstAfter {hist : ℕ → Ω → H} (hp : HistPrefix hist) {a : Ω → ℕ}
    (ha : occupationStop hist a) {Q : Ω → ℕ → Prop} (hQ : HistDet hist Q)
    (ex : ∀ w, ∃ s, a w ≤ s ∧ Q w s) : occupationStop hist (firstAfter a Q) := by
  intro w v hwv
  obtain ⟨has, hQs⟩ := firstAfter_spec a Q ex w
  have hwv' : hist (firstAfter a Q w) w = hist (firstAfter a Q w) v := hwv
  have hav : a v = a w := ha w v (hp _ _ w v has hwv')
  have hQv : Q v (firstAfter a Q w) := (hQ _ w v hwv').1 hQs
  apply le_antisymm
  · exact firstAfter_le (by rw [hav]; exact has) hQv
  · by_contra hlt
    have hlt' : firstAfter a Q v < firstAfter a Q w := not_le.1 hlt
    obtain ⟨hav', hQv'⟩ := firstAfter_spec a Q ex v
    have hh : hist (firstAfter a Q v) w = hist (firstAfter a Q v) v :=
      hp _ _ w v hlt'.le hwv'
    have hQw : Q w (firstAfter a Q v) := (hQ _ w v hh).2 hQv'
    exact absurd (firstAfter_le (by rw [← hav]; exact hav') hQw) (not_le.2 hlt')

/-- A stopping rule plus one is a stopping rule. -/
theorem occupationStop_succ {hist : ℕ → Ω → H} (hp : HistPrefix hist) {a : Ω → ℕ}
    (ha : occupationStop hist a) : occupationStop hist (fun w => a w + 1) := by
  intro w v hwv
  have hwv' : hist (a w + 1) w = hist (a w + 1) v := hwv
  have : a v = a w := ha w v (hp _ _ w v (Nat.le_succ _) hwv')
  show a v + 1 = a w + 1
  rw [this]

end FirstAfter

/-! ## 2. Excursion starts, ends and scores -/

section Excursions

variable {d : ℕ} {Ω H : Type*}

/-- Entrance tick: an entrance in `reg` strictly before `T`, or the stopping tick (padded start). -/
def entryQ (reg : Set (EuclideanSpace ℝ (Fin d))) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (T : Ω → ℕ) (w : Ω) (s : ℕ) : Prop :=
  (s < T w ∧ Y w s ∈ reg) ∨ T w ≤ s

/-- Exit tick: the stopping tick or the first tick outside the ball of radius `ρ`. -/
def exitQ (ρ : ℝ) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (w : Ω) (s : ℕ) : Prop :=
  T w ≤ s ∨ ρ < ‖Y w s‖

theorem entryQ_ex (reg : Set (EuclideanSpace ℝ (Fin d))) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (T : Ω → ℕ) (a : Ω → ℕ) (w : Ω) : ∃ s, a w ≤ s ∧ entryQ reg Y T w s :=
  ⟨max (a w) (T w), le_max_left _ _, Or.inr (le_max_right _ _)⟩

theorem exitQ_ex (ρ : ℝ) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (a : Ω → ℕ)
    (w : Ω) : ∃ s, a w ≤ s ∧ exitQ ρ Y T w s :=
  ⟨max (a w) (T w), le_max_left _ _, Or.inl (le_max_right _ _)⟩

/-- The history data of a record `Y` and a horizon `T`: histories are prefix-closed, a history of
length `n` determines `Y` up to tick `n`, and `T ≤ n` is determined by the history of length `n`. -/
structure HistData (hist : ℕ → Ω → H) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) :
    Prop where
  pref : HistPrefix hist
  walk : ∀ n w v, hist n w = hist n v → ∀ k ≤ n, Y w k = Y v k
  stop : ∀ n w v, hist n w = hist n v → (T w ≤ n ↔ T v ≤ n)

theorem entryQ_det {hist : ℕ → Ω → H} {Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)} {T : Ω → ℕ}
    (hd : HistData hist Y T) (reg : Set (EuclideanSpace ℝ (Fin d))) :
    HistDet hist (entryQ reg Y T) := by
  intro n w v h
  have hT := hd.stop n w v h
  have hY := hd.walk n w v h n le_rfl
  have lt : n < T w ↔ n < T v := by
    rw [← not_le, ← not_le]
    exact not_congr hT
  unfold entryQ
  rw [lt, hY, hT]

theorem exitQ_det {hist : ℕ → Ω → H} {Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)} {T : Ω → ℕ}
    (hd : HistData hist Y T) (ρ : ℝ) : HistDet hist (exitQ ρ Y T) := by
  intro n w v h
  have hT := hd.stop n w v h
  have hY := hd.walk n w v h n le_rfl
  unfold exitQ
  rw [hT, hY]

variable (reg : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
  (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)

/-- The `j`-th excursion start. -/
noncomputable def excStart : ℕ → Ω → ℕ
  | 0 => firstAfter (fun _ => 0) (entryQ reg Y T)
  | j + 1 => firstAfter (firstAfter (fun w => excStart j w + 1) (exitQ ρ Y T)) (entryQ reg Y T)

/-- The end of the `j`-th excursion: the first tick after its start at `T` or outside the ball. -/
noncomputable def excEnd (j : ℕ) : Ω → ℕ :=
  firstAfter (fun w => excStart reg ρ Y T j w + 1) (exitQ ρ Y T)

theorem excStart_zero :
    excStart reg ρ Y T 0 = firstAfter (fun _ => 0) (entryQ reg Y T) := rfl

theorem excStart_succ (j : ℕ) :
    excStart reg ρ Y T (j + 1) = firstAfter (excEnd reg ρ Y T j) (entryQ reg Y T) := rfl

theorem excEnd_ge (j : ℕ) (w : Ω) : excStart reg ρ Y T j w + 1 ≤ excEnd reg ρ Y T j w :=
  (firstAfter_spec _ _ (fun w => exitQ_ex ρ Y T (fun w => excStart reg ρ Y T j w + 1) w) w).1

theorem excEnd_exit (j : ℕ) (w : Ω) : exitQ ρ Y T w (excEnd reg ρ Y T j w) :=
  (firstAfter_spec _ _ (fun w => exitQ_ex ρ Y T (fun w => excStart reg ρ Y T j w + 1) w) w).2

theorem excEnd_le_start_succ (j : ℕ) (w : Ω) :
    excEnd reg ρ Y T j w ≤ excStart reg ρ Y T (j + 1) w := by
  rw [excStart_succ]
  exact (firstAfter_spec _ _ (fun w => entryQ_ex reg Y T (excEnd reg ρ Y T j) w) w).1

theorem excStart_spec (j : ℕ) (w : Ω) : entryQ reg Y T w (excStart reg ρ Y T j w) := by
  cases j with
  | zero =>
    rw [excStart_zero]
    exact (firstAfter_spec _ _ (fun w => entryQ_ex reg Y T (fun _ => 0) w) w).2
  | succ j =>
    rw [excStart_succ]
    exact (firstAfter_spec _ _ (fun w => entryQ_ex reg Y T (excEnd reg ρ Y T j) w) w).2

theorem excStart_lt_succ (j : ℕ) (w : Ω) :
    excStart reg ρ Y T j w < excStart reg ρ Y T (j + 1) w := by
  have h1 := excEnd_ge reg ρ Y T j w
  have h2 := excEnd_le_start_succ reg ρ Y T j w
  omega

theorem excStart_mono {i j : ℕ} (h : i ≤ j) (w : Ω) :
    excStart reg ρ Y T i w ≤ excStart reg ρ Y T j w := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (excStart_lt_succ reg ρ Y T j w).le

theorem excStart_stop {hist : ℕ → Ω → H} (hd : HistData hist Y T) (j : ℕ) :
    occupationStop hist (excStart reg ρ Y T j) := by
  induction j with
  | zero =>
    rw [excStart_zero]
    exact occupationStop_firstAfter hd.pref (fun _ _ _ => rfl) (entryQ_det hd reg)
      (fun w => entryQ_ex reg Y T (fun _ => 0) w)
  | succ j ih =>
    rw [excStart_succ]
    have hE : occupationStop hist (excEnd reg ρ Y T j) :=
      occupationStop_firstAfter hd.pref (occupationStop_succ hd.pref ih) (exitQ_det hd ρ)
        (fun w => exitQ_ex ρ Y T (fun w => excStart reg ρ Y T j w + 1) w)
    exact occupationStop_firstAfter hd.pref hE (entryQ_det hd reg)
      (fun w => entryQ_ex reg Y T (excEnd reg ρ Y T j) w)

theorem excEnd_stop {hist : ℕ → Ω → H} (hd : HistData hist Y T) (j : ℕ) :
    occupationStop hist (excEnd reg ρ Y T j) :=
  occupationStop_firstAfter hd.pref (occupationStop_succ hd.pref (excStart_stop reg ρ Y T hd j))
    (exitQ_det hd ρ) (fun w => exitQ_ex ρ Y T (fun w => excStart reg ρ Y T j w + 1) w)

/-- The ticks of the `j`-th excursion in `B_R`. -/
noncomputable def excVisits (R j : ℕ) (w : Ω) : ℕ :=
  ((Finset.Ico (excStart reg ρ Y T j w) (excEnd reg ρ Y T j w)).filter
    (fun u => ‖Y w u‖ < (R : ℝ))).card

/-- **The excursion score**: `1` at a padded start, at a terminal excursion and at an excursion
with at least `R²` visits to `B_R`; otherwise `0`. -/
noncomputable def excScore (R j : ℕ) (w : Ω) : ℝ :=
  if T w ≤ excStart reg ρ Y T j w ∨ T w ≤ excEnd reg ρ Y T j w ∨
      R ^ 2 ≤ excVisits reg ρ Y T R j w then 1 else 0

theorem excScore_nonneg (R j : ℕ) (w : Ω) : 0 ≤ excScore reg ρ Y T R j w := by
  unfold excScore
  split_ifs <;> norm_num

theorem excScore_le_one (R j : ℕ) (w : Ω) : excScore reg ρ Y T R j w ≤ 1 := by
  unfold excScore
  split_ifs <;> norm_num

theorem excScore_size (R j : ℕ) (w : Ω) : |excScore reg ρ Y T R j w| ≤ 2 := by
  rw [abs_of_nonneg (excScore_nonneg reg ρ Y T R j w)]
  linarith [excScore_le_one reg ρ Y T R j w]

/-- **The previous scores are determined by the observed history at the next start.** -/
theorem excScore_known {hist : ℕ → Ω → H} (hd : HistData hist Y T) (R j : ℕ) {w v : Ω}
    (h : observedAt hist (excStart reg ρ Y T j) w = observedAt hist (excStart reg ρ Y T j) v) :
    (∑ i ∈ Finset.range j, excScore reg ρ Y T R i w) =
      ∑ i ∈ Finset.range j, excScore reg ρ Y T R i v := by
  have h1 : excStart reg ρ Y T j w = excStart reg ρ Y T j v := congrArg Prod.fst h
  have h2 : hist (excStart reg ρ Y T j w) w = hist (excStart reg ρ Y T j v) v :=
    congrArg Prod.snd h
  rw [← h1] at h2
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hij : i < j := Finset.mem_range.1 hi
  have s_le : excStart reg ρ Y T (i + 1) w ≤ excStart reg ρ Y T j w :=
    excStart_mono reg ρ Y T (Nat.succ_le_of_lt hij) w
  have e_le : excEnd reg ρ Y T i w ≤ excStart reg ρ Y T j w :=
    (excEnd_le_start_succ reg ρ Y T i w).trans s_le
  have a_le : excStart reg ρ Y T i w ≤ excStart reg ρ Y T j w := by
    have := excEnd_ge reg ρ Y T i w
    omega
  have hA : hist (excStart reg ρ Y T i w) w = hist (excStart reg ρ Y T i w) v :=
    hd.pref _ _ w v a_le h2
  have hB : hist (excEnd reg ρ Y T i w) w = hist (excEnd reg ρ Y T i w) v :=
    hd.pref _ _ w v e_le h2
  have eqS : excStart reg ρ Y T i v = excStart reg ρ Y T i w :=
    excStart_stop reg ρ Y T hd i w v hA
  have eqE : excEnd reg ρ Y T i v = excEnd reg ρ Y T i w :=
    excEnd_stop reg ρ Y T hd i w v hB
  have TS := hd.stop _ w v hA
  have TE := hd.stop _ w v hB
  have YY : ∀ u < excEnd reg ρ Y T i w, Y w u = Y v u := fun u hu =>
    hd.walk (excStart reg ρ Y T j w) w v h2 u (by omega)
  have vis : excVisits reg ρ Y T R i v = excVisits reg ρ Y T R i w := by
    unfold excVisits
    rw [eqS, eqE]
    exact congrArg Finset.card (Finset.filter_congr (fun u hu => by
      rw [← YY u (Finset.mem_Ico.1 hu).2]))
  unfold excScore
  simp only [eqS, eqE, vis, ← TS, ← TE]

/-- The number of real excursions: the first padded index. -/
noncomputable def excCount (w : Ω) : ℕ := sInf {j | T w ≤ excStart reg ρ Y T j w}

theorem lt_excCount {j : ℕ} {w : Ω} (h : j < excCount reg ρ Y T w) :
    excStart reg ρ Y T j w < T w := by
  have h' : j < sInf {j | T w ≤ excStart reg ρ Y T j w} := h
  have := Nat.not_mem_of_lt_sInf h'
  simpa only [Set.mem_setOf_eq, not_le] using this

/-- **The parent cap pays for the excursions** (field `paid`): every excursion before the `N`-th is
followed by another real start, hence ended before `T`; it scores `1` only with `R²` visits.  The
terminal allowance `2R²` is not even needed for `n < N`; it is kept to match `lemma35`. -/
theorem excPaid (R : ℕ) (n : ℕ) (w : Ω) (hn : n < excCount reg ρ Y T w) :
    (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, excScore reg ρ Y T R j w) ≤
      (∑ j ∈ Finset.range n, (excVisits reg ρ Y T R j w : ℝ)) + 2 * (R : ℝ) ^ 2 := by
  have each : ∀ j ∈ Finset.range n,
      (R : ℝ) ^ 2 * excScore reg ρ Y T R j w ≤ (excVisits reg ρ Y T R j w : ℝ) := by
    intro j hj
    have hjn : j < n := Finset.mem_range.1 hj
    have h1 : excStart reg ρ Y T (j + 1) w < T w :=
      lt_excCount reg ρ Y T (lt_of_le_of_lt (Nat.succ_le_of_lt hjn) hn)
    have h2 : excEnd reg ρ Y T j w < T w :=
      lt_of_le_of_lt (excEnd_le_start_succ reg ρ Y T j w) h1
    have h3 : excStart reg ρ Y T j w < T w := by
      have := excEnd_ge reg ρ Y T j w
      omega
    unfold excScore
    split_ifs with hok
    · rcases hok with a | b | c
      · exact absurd a (not_le.2 h3)
      · exact absurd b (not_le.2 h2)
      · have : (R : ℝ) ^ 2 ≤ (excVisits reg ρ Y T R j w : ℝ) := by exact_mod_cast c
        linarith
    · simp
  have s1 : (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, excScore reg ρ Y T R j w) =
      ∑ j ∈ Finset.range n, (R : ℝ) ^ 2 * excScore reg ρ Y T R j w := by rw [Finset.mul_sum]
  have s2 := Finset.sum_le_sum each
  have s3 : (0 : ℝ) ≤ 2 * (R : ℝ) ^ 2 := by positivity
  linarith

theorem card_filter_mono (p : ℕ → Prop) [DecidablePred p] {a b : Finset ℕ} (h : a ⊆ b) :
    (a.filter p).card ≤ (b.filter p).card :=
  Finset.card_le_card (fun _ hu =>
    Finset.mem_filter.2 ⟨h (Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hu).2⟩)

theorem card_filter_range_add_Ico (p : ℕ → Prop) [DecidablePred p] {a b : ℕ} (h : a ≤ b) :
    ((Finset.range a).filter p).card + ((Finset.Ico a b).filter p).card =
      ((Finset.range b).filter p).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_range_add_sum_Ico _ h

/-- Disjoint excursions: the visits of the first `n` excursions are visits before the `n`-th start. -/
theorem excVisits_sum_le (R : ℕ) (n : ℕ) (w : Ω) :
    ∑ j ∈ Finset.range n, excVisits reg ρ Y T R j w ≤
      ((Finset.range (excStart reg ρ Y T n w)).filter (fun u => ‖Y w u‖ < (R : ℝ))).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e1 : excStart reg ρ Y T n w ≤ excEnd reg ρ Y T n w := by
      have := excEnd_ge reg ρ Y T n w
      omega
    have e2 := card_filter_range_add_Ico (fun u => ‖Y w u‖ < (R : ℝ)) e1
    have e3 : ((Finset.range (excEnd reg ρ Y T n w)).filter (fun u => ‖Y w u‖ < (R : ℝ))).card ≤
        ((Finset.range (excStart reg ρ Y T (n + 1) w)).filter
          (fun u => ‖Y w u‖ < (R : ℝ))).card :=
      card_filter_mono _ (Finset.range_subset.2 (excEnd_le_start_succ reg ρ Y T n w))
    have e4 : excVisits reg ρ Y T R n w =
        ((Finset.Ico (excStart reg ρ Y T n w) (excEnd reg ρ Y T n w)).filter
          (fun u => ‖Y w u‖ < (R : ℝ))).card := rfl
    omega

/-- The number of ticks before `T` in `B_R`. -/
noncomputable def occBall (R : ℕ) (w : Ω) : ℕ :=
  ((Finset.range (T w)).filter (fun u => ‖Y w u‖ < (R : ℝ))).card

/-- **The parent cap** (field `parentCap`), from the cap on the visits to `B_R` before `T`. -/
theorem excParentCap (R : ℕ) (cap : ℝ) (capT : ∀ w, (occBall Y T R w : ℝ) ≤ cap)
    (n : ℕ) (w : Ω) (hn : n < excCount reg ρ Y T w) :
    (∑ j ∈ Finset.range n, (excVisits reg ρ Y T R j w : ℝ)) ≤ cap := by
  have h1 := excVisits_sum_le reg ρ Y T R n w
  have h2 : ((Finset.range (excStart reg ρ Y T n w)).filter
      (fun u => ‖Y w u‖ < (R : ℝ))).card ≤ occBall Y T R w :=
    card_filter_mono _ (Finset.range_subset.2 (lt_excCount reg ρ Y T hn).le)
  have h3 : (∑ j ∈ Finset.range n, excVisits reg ρ Y T R j w) ≤ occBall Y T R w := h1.trans h2
  have h4 : ((∑ j ∈ Finset.range n, excVisits reg ρ Y T R j w : ℕ) : ℝ) ≤
      (occBall Y T R w : ℝ) := by exact_mod_cast h3
  rw [Nat.cast_sum] at h4
  exact h4.trans (capT w)

end Excursions

/-! ## 3. The Brownian tube and the implication tracked tube path ⟹ score -/

section Tube

variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]

/-- The target line: straight from the start `x` to `0` in `R²` ticks, then rest at `0`
(relative to the start, so the walk is near `x + lineTo R x j`). -/
noncomputable def lineTo (R : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  -((min (j : ℝ) ((R : ℝ) ^ 2) / (R : ℝ) ^ 2) • x)

theorem lineTo_coeff (R : ℕ) (hR : 1 ≤ R) (j : ℕ) :
    0 ≤ min (j : ℝ) ((R : ℝ) ^ 2) / (R : ℝ) ^ 2 ∧ min (j : ℝ) ((R : ℝ) ^ 2) / (R : ℝ) ^ 2 ≤ 1 := by
  have hR' : (0 : ℝ) < (R : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    positivity
  exact ⟨div_nonneg (le_min (Nat.cast_nonneg _) hR'.le) hR'.le,
    (div_le_one hR').2 (min_le_right _ _)⟩

theorem norm_add_lineTo_le (R : ℕ) (hR : 1 ≤ R) (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    ‖x + lineTo R x j‖ ≤ ‖x‖ := by
  obtain ⟨c0, c1⟩ := lineTo_coeff R hR j
  have e : x + lineTo R x j = (1 - min (j : ℝ) ((R : ℝ) ^ 2) / (R : ℝ) ^ 2) • x := by
    simp only [lineTo, sub_smul, one_smul]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have := norm_nonneg x
  nlinarith

theorem add_lineTo_eq_zero (R : ℕ) (hR : 1 ≤ R) (x : EuclideanSpace ℝ (Fin d)) {j : ℕ}
    (hj : R ^ 2 ≤ j) : x + lineTo R x j = 0 := by
  have hR' : (0 : ℝ) < (R : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    positivity
  have hj' : (R : ℝ) ^ 2 ≤ (j : ℝ) := by exact_mod_cast hj
  have : min (j : ℝ) ((R : ℝ) ^ 2) / (R : ℝ) ^ 2 = 1 := by
    rw [min_eq_right hj', div_self hR'.ne']
  simp [lineTo, this]

/-- **The tube event** (probability `≥ p_ξ` in the manuscript): the Brownian path at the integer times
`j ≤ m` stays within `δ` of the line to zero followed by rest. -/
def excTube (B : OccupationBrownian d Ξ) (δ : ℝ) (R m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Set Ξ :=
  {b | ∀ j ≤ m, ‖B.path (j : ℝ) b - lineTo R x j‖ ≤ δ}

theorem excTube_measurable (B : OccupationBrownian d Ξ) (δ : ℝ) (R m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : MeasurableSet (excTube B δ R m x) := by
  have e : excTube B δ R m x =
      ⋂ j : ℕ, ⋂ (_ : j ≤ m), {b | ‖B.path (j : ℝ) b - lineTo R x j‖ ≤ δ} := by
    ext b
    simp [excTube]
  rw [e]
  refine MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => ?_))
  exact measurableSet_le (measurable_norm.comp ((B.measurablePath (j : ℝ)).sub measurable_const))
    measurable_const

/-- **The hole event of one window**: the walk is within `5r` of a centre before `T`. -/
def excHole (centres : Finset (EuclideanSpace ℝ (Fin d))) (r : ℕ)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (s m : ℕ) : Set Ω :=
  {v | ∃ i ≤ m, s + i < T v ∧ ∃ u ∈ centres, dist (Y v (s + i)) u ≤ 5 * (r : ℝ)}

/-- The region of the comparison. -/
def excRegion (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ : ℝ) (r R : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * (r : ℝ))

/-- The entrance region of the excursions: `B_{tR} ∖ U_L`. -/
def excEntry (centres : Finset (EuclideanSpace ℝ (Fin d))) (t L : ℝ) (r R : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 (t * R) ∩ outsideHoles centres (L * (r : ℝ))

theorem excEntry_subset (centres : Finset (EuclideanSpace ℝ (Fin d))) {t ξ L : ℝ} (r R : ℕ)
    (hξ : 0 ≤ ξ) (hL : 5 ≤ L) :
    excEntry centres t L r R ⊆ excRegion centres t ξ r R := by
  intro y hy
  refine Set.mem_inter ?_ ?_
  · refine Metric.closedBall_subset_closedBall ?_ hy.1
    rw [add_mul]
    linarith [mul_nonneg hξ (Nat.cast_nonneg (α := ℝ) R)]
  · intro u hu
    have h5 : 5 * (r : ℝ) ≤ L * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg r)
    exact lt_of_le_of_lt h5 (hy.2 u hu)

theorem excEntry_norm (centres : Finset (EuclideanSpace ℝ (Fin d))) {t L : ℝ} (r R : ℕ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ excEntry centres t L r R) : ‖y‖ ≤ t * R := by
  have := hy.1
  rwa [mem_closedBall_zero_iff] at this

theorem excRegion_of_norm (centres : Finset (EuclideanSpace ℝ (Fin d))) {t ξ : ℝ} (r R : ℕ)
    (hξ : 0 < ξ) (y : EuclideanSpace ℝ (Fin d)) (h1 : ‖y‖ ≤ t * R + ξ * R / 4)
    (h2 : ∀ u ∈ centres, 5 * (r : ℝ) < dist y u) : y ∈ excRegion centres t ξ r R := by
  refine Set.mem_inter ?_ h2
  rw [mem_closedBall_zero_iff, add_mul]
  linarith [mul_nonneg hξ.le (Nat.cast_nonneg (α := ℝ) R)]

/-- **A tracked tube path gives score `1`.**  Along the window of length `m = 2R²` from the start
`s = excStart j v`, if the walk never comes within `5r` of a centre (`v ∉ excHole`), the Brownian path
is in the tube and the walk tracks it through the stop, then the excursion either ends at `T` or stays in
`B_{(t+ξ/2)R}` for the whole window and then has `R²` visits to `B_R`. -/
theorem tube_success (B : OccupationBrownian d Ξ) (reg region : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ) (centres : Finset (EuclideanSpace ℝ (Fin d))) (r R : ℕ)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (t ξ : ℝ) (j : ℕ) (v : Ω) (b : Ξ)
    (hR : 1 ≤ R) (hξ1 : ξ ≤ 1)
    (hε : ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8)
    (hreg : ∀ y ∈ reg, ‖y‖ ≤ t * R) (hρ : t * R + ξ * R / 4 ≤ ρ)
    (hin : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ t * R + ξ * R / 4 →
      (∀ u ∈ centres, 5 * (r : ℝ) < dist y u) → y ∈ region)
    (hx : Y v (excStart reg ρ Y T j v) ∈ reg)
    (hnh : v ∉ excHole centres r Y T (excStart reg ρ Y T j v) (2 * R ^ 2))
    (htube : b ∈ excTube B (ξ * R / 8) R (2 * R ^ 2) (Y v (excStart reg ρ Y T j v)))
    (htrack : tracksUntil B Y T region (excStart reg ρ Y T j v) (2 * R ^ 2) v b) :
    excScore reg ρ Y T R j v = 1 := by
  have Rpos : (0 : ℝ) < R := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hξR : ξ * R ≤ R := by nlinarith [mul_nonneg (sub_nonneg.2 hξ1) Rpos.le]
  have hge := excEnd_ge reg ρ Y T j v
  have hexit := excEnd_exit reg ρ Y T j v
  unfold excScore excVisits
  generalize excEnd reg ρ Y T j v = e at hge hexit ⊢
  generalize excStart reg ρ Y T j v = s at hge hx hnh htube htrack ⊢
  generalize hbase : Y v s = x at hx htube
  have hxn : ‖x‖ ≤ t * R := hreg x hx
  have normOf : ∀ k, dist (Y v (s + k)) (x + lineTo R x k) ≤ ξ * R / 4 →
      ‖Y v (s + k)‖ ≤ ‖x‖ + ξ * R / 4 := by
    intro k hk
    have e2 : x + lineTo R x k + (Y v (s + k) - (x + lineTo R x k)) = Y v (s + k) := by abel
    have e1 := norm_add_le (x + lineTo R x k) (Y v (s + k) - (x + lineTo R x k))
    rw [e2] at e1
    rw [dist_eq_norm] at hk
    have e3 := norm_add_lineTo_le R hR x k
    linarith
  have claim : ∀ i, i ≤ 2 * R ^ 2 → s + i ≤ T v →
      dist (Y v (s + i)) (x + lineTo R x i) ≤ ξ * R / 4 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro him hiT
      have inreg : ∀ k < i, Y v (s + k) ∈ region := by
        intro k hk
        have hk' := ih k hk (by omega) (by omega)
        apply hin
        · have := normOf k hk'
          linarith
        · intro u hu
          by_contra hle
          exact hnh ⟨k, by omega, by omega, u, hu, not_lt.1 hle⟩
      have htr := htrack i him hiT inreg
      rw [hbase] at htr
      have hb := htube i him
      have h1 : dist (x + B.path (i : ℝ) b) (x + lineTo R x i) ≤ ξ * R / 8 := by
        rw [dist_add_left, dist_eq_norm]
        exact hb
      calc dist (Y v (s + i)) (x + lineTo R x i)
          ≤ dist (Y v (s + i)) (x + B.path (i : ℝ) b) +
            dist (x + B.path (i : ℝ) b) (x + lineTo R x i) := dist_triangle _ _ _
        _ ≤ ξ * R / 4 := by linarith
  have noexit : ∀ u, s < u → u ≤ s + 2 * R ^ 2 → u < T v → ‖Y v u‖ ≤ ρ := by
    intro u hu1 hu2 hu3
    have hc := claim (u - s) (by omega) (by omega)
    have hn := normOf (u - s) hc
    have hus : s + (u - s) = u := by omega
    rw [hus] at hn
    linarith
  have hok : T v ≤ s ∨ T v ≤ e ∨
      R ^ 2 ≤ (Finset.filter (fun u => ‖Y v u‖ < (R : ℝ)) (Finset.Ico s e)).card := by
    by_cases hT : T v ≤ e
    · exact Or.inr (Or.inl hT)
    · right
      right
      have hlt : e < T v := not_le.1 hT
      have hbig : s + 2 * R ^ 2 + 1 ≤ e := by
        apply Nat.lt_of_not_ge
        intro hle
        rcases hexit with h | h
        · exact hT h
        · exact absurd h (not_lt.2 (noexit e (by omega) hle hlt))
      have sub : Finset.Ico (s + R ^ 2) (s + R ^ 2 + R ^ 2) ⊆
          Finset.filter (fun u => ‖Y v u‖ < (R : ℝ)) (Finset.Ico s e) := by
        intro u hu
        rw [Finset.mem_Ico] at hu
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hc := claim (u - s) (by omega) (by omega)
        have hus : s + (u - s) = u := by omega
        rw [hus, add_lineTo_eq_zero R hR x (by omega : R ^ 2 ≤ u - s), dist_zero_right] at hc
        linarith
      calc R ^ 2 = (Finset.Ico (s + R ^ 2) (s + R ^ 2 + R ^ 2)).card := by simp
        _ ≤ _ := Finset.card_le_card sub
  exact if_pos hok

end Tube

/-! ## 4. The excursion trials -/

section Assembly

variable {d : ℕ} {Ω H Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- **Remaining estimate 1: the Brownian tube probability** `p_ξ` (manuscript: "Scaling, full support and
compactness of the starting and covariance parameters give a uniform positive probability"). -/
def TubeMass (B : OccupationBrownian d Ξ) (t ξ : ℝ) (R : ℕ) (p : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ t * R →
    p ≤ B.law.real (excTube B (ξ * R / 8) R (2 * R ^ 2) x)

/-- **Remaining estimate 2: the hole mass of one window** (manuscript: `C J_* (e^{-cL} + L^{-1}) + o(1)`,
from the comparisons at the dyadic lengths `m = min(2s, 4R²)` from the same start). -/
def HoleMass (μ : Measure Ω) (hist : ℕ → Ω → H) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (T : Ω → ℕ) (centres : Finset (EuclideanSpace ℝ (Fin d))) (r R : ℕ)
    (reg : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) (q : ℝ) : Prop :=
  ∀ j w, μ (observedAt hist (excStart reg ρ Y T j) ⁻¹'
      {observedAt hist (excStart reg ρ Y T j) w}) ≠ 0 →
    excStart reg ρ Y T j w < T w →
    (ProbabilityTheory.cond μ (observedAt hist (excStart reg ρ Y T j) ⁻¹'
        {observedAt hist (excStart reg ρ Y T j) w})).real
      (excHole centres r Y T (excStart reg ρ Y T j w) (2 * R ^ 2)) ≤ q

/-- **The excursion trials** (field `exc` of `LogOccupationInputs`). -/
noncomputable def excursionTrials (μ : Measure Ω) (hist : ℕ → Ω → H)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (B : OccupationBrownian d Ξ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ L κ : ℝ) (r R : ℕ)
    (hd : HistData hist Y T) (hR : 1 ≤ R) (hr : r ≤ R) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hL : 5 ≤ L) (hκ : κ ≤ 1)
    (hε : ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8) (p q : ℝ)
    (tubeMass : TubeMass B t ξ R p)
    (holeMass : HoleMass μ hist Y T centres r R (excEntry centres t L r R) ((t + ξ / 2) * R) q)
    (hp : κ + 4 * (((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) + q) ≤ p) :
    OccupationTrials μ hist Y T (excRegion centres t ξ r R) r R B κ where
  start := excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T
  stopping := excStart_stop _ _ Y T hd
  score := excScore (excEntry centres t L r R) ((t + ξ / 2) * R) Y T R
  size := fun j w => excScore_size _ _ Y T R j w
  known := fun j w v h => excScore_known _ _ Y T hd R j h
  localTest := by
    intro j w s E ν hμ
    by_cases hs : excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w < T w
    · right
      have hq := excStart_spec (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w
      have hentry : Y w (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w) ∈
          excEntry centres t L r R := by
        rcases hq with ⟨_, h⟩ | h
        · exact h
        · exact absurd h (not_le.2 hs)
      have hxn : ‖Y w s‖ ≤ t * R := excEntry_norm centres r R hentry
      refine ⟨hs, excEntry_subset centres r R hξ.le hL hentry, 2 * R ^ 2, ?_, ?_, ?_⟩
      · have := Nat.pow_le_pow_left hr 2
        omega
      · omega
      · have h1 := tubeMass (Y w s) hxn
        have h2 : ν.real (excHole centres r Y T s (2 * R ^ 2)) ≤ q := holeMass j w hμ hs
        refine scoreProxyOfTube B ν E (excHole centres r Y T s (2 * R ^ 2)) Y T
          (excRegion centres t ξ r R) s (2 * R ^ 2)
          (excScore (excEntry centres t L r R) ((t + ξ / 2) * R) Y T R j) κ
          (excTube B (ξ * R / 8) R (2 * R ^ 2) (Y w s))
          (excTube_measurable B (ξ * R / 8) R (2 * R ^ 2) (Y w s)) ?_ ?_ ?_
        · linarith
        · intro v _
          exact excScore_nonneg _ _ Y T R j v
        · intro v hv hvD b hb htrack
          have hv' : observedAt hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j) v =
              observedAt hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j) w := hv
          have hvs : excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v =
              excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w := congrArg Prod.fst hv'
          have h2' : hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v) v =
              hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w) w :=
            congrArg Prod.snd hv'
          rw [hvs] at h2'
          have hY' : Y v (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w) =
              Y w (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w) :=
            hd.walk _ v w h2' _ le_rfl
          have hx' : Y v (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v) ∈
              excEntry centres t L r R := by
            rw [hvs, hY']
            exact hentry
          have hnh' : v ∉ excHole centres r Y T
              (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v) (2 * R ^ 2) := by
            rw [hvs]
            exact hvD
          have htube' : b ∈ excTube B (ξ * R / 8) R (2 * R ^ 2)
              (Y v (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v)) := by
            rw [hvs, hY']
            exact hb
          have htrack' : tracksUntil B Y T (excRegion centres t ξ r R)
              (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v) (2 * R ^ 2) v b := by
            rw [hvs]
            exact htrack
          have key := tube_success B (excEntry centres t L r R) (excRegion centres t ξ r R)
            ((t + ξ / 2) * R) centres r R Y T t ξ j v b hR hξ1 hε
            (fun y hy => excEntry_norm centres r R hy)
            (by nlinarith [mul_pos hξ (Nat.cast_pos.2 (by omega : 0 < R) : (0 : ℝ) < R)])
            (fun y h1 h2 => excRegion_of_norm centres r R hξ y h1 h2) hx' hnh' htube' htrack'
          exact key.ge
    · left
      intro v hv
      have hv' : observedAt hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j) v =
          observedAt hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j) w := hv
      have hvs : excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v =
          excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w := congrArg Prod.fst hv'
      have h2' : hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v) v =
          hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w) w :=
        congrArg Prod.snd hv'
      rw [hvs] at h2'
      have hTv : T v ≤ excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w :=
        (hd.stop _ v w h2').2 (not_lt.1 hs)
      have one : excScore (excEntry centres t L r R) ((t + ξ / 2) * R) Y T R j v = 1 := by
        unfold excScore
        exact if_pos (Or.inl (by rw [hvs]; exact hTv))
      change κ ≤ excScore (excEntry centres t L r R) ((t + ξ / 2) * R) Y T R j v
      rw [one]
      exact hκ

end Assembly

/-! ## 5. The policy record: history data and the parent cap -/

section PolicySection

variable {d : ℕ} {I L : Type*}

theorem rows_eq_of_take_eq {A : Type*} {M : ℕ} (w v : Fin M → A) (n : ℕ)
    (h : (List.ofFn w).take n = (List.ofFn v).take n) (i : Fin M) (hi : i.val < n) : w i = v i := by
  have e : ∀ u : Fin M → A, ((List.ofFn u).take n)[i.val]? = some (u i) := by
    intro u
    rw [List.getElem?_take_of_lt hi]
    simp
  have h1 := e w
  rw [h, e v] at h1
  exact (Option.some.inj h1).symm

/-- The policy depth is a stopping time. -/
theorem policyDepth_congr {W S : Type*} {C : ChildTest W S} :
    ∀ {n : ℕ} {s : S} (A : ChildPolicy C n s) (w v : Fin n → W) (k : ℕ),
      policyDepth A w < k → (∀ i : Fin n, i.val < k → w i = v i) →
        policyDepth A v = policyDepth A w := by
  intro n s A
  induction A with
  | finish _ =>
    intro w v k _ _
    simp [policyDepth]
  | @depart n s x entry live next ih =>
    intro w v k hk h
    have hk1 : policyDepth (next (w 0)) (Fin.tail w) + 1 < k := by
      simpa [policyDepth] using hk
    have h0 : w 0 = v 0 := h 0 (by simp; omega)
    have htail : ∀ i : Fin n, i.val < k - 1 → Fin.tail w i = Fin.tail v i := by
      intro i hi
      exact h i.succ (by simp; omega)
    have key := ih (w 0) (Fin.tail w) (Fin.tail v) (k - 1) (by omega) htail
    have e : policyDepth (ChildPolicy.depart entry live next) v =
        policyDepth (next (v 0)) (Fin.tail v) + 1 := rfl
    have e' : policyDepth (ChildPolicy.depart entry live next) w =
        policyDepth (next (w 0)) (Fin.tail w) + 1 := rfl
    rw [e, e', ← h0, key]

/-- **No departure of a policy happens at a capped state.** -/
theorem policy_not_capped {W S : Type*} {C : ChildTest W S} :
    ∀ {n : ℕ} {s : S} (A : ChildPolicy C n s) (w : Fin n → W) (k : ℕ),
      k < policyDepth A w → ¬ C.capped (policyAt A ((List.ofFn w).take k)) := by
  intro n s A
  induction A with
  | finish _ =>
    intro w k hk
    simp [policyDepth] at hk
  | @depart n s x entry live next ih =>
    intro w k hk
    cases k with
    | zero => simpa [policyAt] using live.2
    | succ k =>
      have hk' : k < policyDepth (next (w 0)) (Fin.tail w) := by
        simpa [policyDepth] using hk
      have e : (List.ofFn w).take (k + 1) = w 0 :: (List.ofFn (Fin.tail w)).take k := by
        simpa only [List.ofFn_succ, List.take_succ_cons] using
          congrArg (fun p : Fin n → W => w 0 :: (List.ofFn p).take k)
            (show (fun i => w i.succ) = Fin.tail w by rfl)
      rw [e]
      simpa [policyAt] using ih (w 0) (Fin.tail w) k hk'

theorem padRestrict_eq_of_take_eq {A : Type*} {n m : ℕ} (w v : Fin (n + m) → A) (k : ℕ)
    (h : (List.ofFn w).take k = (List.ofFn v).take k) (i : Fin n) (hi : i.val < k) :
    padRestrict n m w i = padRestrict n m v i :=
  rows_eq_of_take_eq w v k h (Fin.castLE (Nat.le_add_right n m) i) (by simpa using hi)

theorem firstStop_le_iff (viol : ℕ → Prop) (T₀ n : ℕ) :
    firstStop viol T₀ ≤ n ↔ (∃ k ≤ n, viol k) ∨ T₀ ≤ n := by
  constructor
  · intro h
    rcases firstStop_mem viol T₀ with hv | hT
    · exact Or.inl ⟨_, h, hv⟩
    · have hT' : firstStop viol T₀ = T₀ := hT
      exact Or.inr (by omega)
  · rintro (⟨k, hk, hv⟩ | h)
    · exact (Nat.sInf_le (Set.mem_union_left _ hv)).trans hk
    · exact (firstStop_le viol T₀).trans h

theorem occViolated_congr (s : OccScale) (centres : Finset (EuclideanSpace ℝ (Fin d)))
    {Y Y' : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} (h : ∀ k ≤ n, Y k = Y' k) :
    occViolated s centres Y n ↔ occViolated s centres Y' n := by
  have hk : ∀ j ∈ Finset.range (n + 1), Y j = Y' j := fun j hj =>
    h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have rt : ∀ reg : Set (EuclideanSpace ℝ (Fin d)),
      retainedTicks Y n reg = retainedTicks Y' n reg := by
    intro reg
    unfold retainedTicks
    exact Finset.filter_congr (fun j hj => by rw [hk j hj])
  have wo : ∀ (reg : Set (EuclideanSpace ℝ (Fin d))) (b : ℝ) (z : EuclideanSpace ℝ (Fin d)),
      weightedOccupation Y (retainedTicks Y' n reg) b z =
        weightedOccupation Y' (retainedTicks Y' n reg) b z := by
    intro reg b z
    rw [← rt reg]
    unfold weightedOccupation
    exact Finset.sum_congr rfl (fun j hj => by rw [hk j (Finset.mem_filter.1 hj).1])
  unfold occViolated
  simp only [rt, wo]

/-- **History data of the policy record**: the record `policyPath` and the horizon
`violationStop … (policyHorizon …) centres`. -/
theorem policyHistData (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (policy : CoverPolicy T i R N c C) (sc : OccScale)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) :
    HistData (fun s w => policyHist R w s) (policyPath T i R N c C policy)
      (violationStop sc (policyPath T i R N c C policy) (policyHorizon T i R N c C policy)
        centres) where
  pref := by
    intro n n' w v hnn h
    have h' : (List.ofFn w).take n' = (List.ofFn v).take n' := h
    have e : ∀ u : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L,
        (List.ofFn u).take n = ((List.ofFn u).take n').take n := by
      intro u
      rw [List.take_take, min_eq_left hnn]
    show (List.ofFn w).take n = (List.ofFn v).take n
    rw [e w, e v, h']
  walk := fun n w v h k hk => policyPath_hist T i R N c C policy n w v h k hk
  stop := by
    intro n w v h
    have h' : (List.ofFn w).take n = (List.ofFn v).take n := h
    have viol : ∀ k ≤ n, (occViolated sc centres (policyPath T i R N c C policy w) k ↔
        occViolated sc centres (policyPath T i R N c C policy v) k) := fun k hk =>
      occViolated_congr sc centres (fun j hj =>
        policyPath_hist T i R N c C policy n w v h j (hj.trans hk))
    have hor : policyHorizon T i R N c C policy w ≤ n ↔ policyHorizon T i R N c C policy v ≤ n := by
      unfold policyHorizon
      constructor
      · intro h1
        have hlt : policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w) < n := by omega
        have := policyDepth_congr policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)
          (padRestrict (N + 1) (hScale (R : ℝ) + 1) v) n hlt
          (fun i hi => padRestrict_eq_of_take_eq w v n h' i hi)
        omega
      · intro h1
        have hlt : policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) v) < n := by omega
        have := policyDepth_congr policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) v)
          (padRestrict (N + 1) (hScale (R : ℝ) + 1) w) n hlt
          (fun i hi => (padRestrict_eq_of_take_eq w v n h' i hi).symm)
        omega
    unfold violationStop
    rw [firstStop_le_iff, firstStop_le_iff]
    constructor
    · rintro (⟨k, hk, hv⟩ | h1)
      · exact Or.inl ⟨k, hk, (viol k hk).1 hv⟩
      · exact Or.inr (hor.1 h1)
    · rintro (⟨k, hk, hv⟩ | h1)
      · exact Or.inl ⟨k, hk, (viol k hk).2 hv⟩
      · exact Or.inr (hor.2 h1)

/-- **The parent cap on the policy record**: the ticks `u ≤ depth` with `Y u ∈ B_R` number at most
`M + 1`, where `M` is the cap of the controller: a departure is never made at a capped state. -/
theorem policy_occBall_le (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C) (hu : C.S.u = c)
    (hRC : C.S.R = (R : ℝ)) (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) :
    ((Finset.range (policyHorizon T i R N c C policy w)).filter
      (fun u => ‖policyPath T i R N c C policy w u‖ < (R : ℝ))).card ≤ C.M + 1 := by
  set w' := padRestrict (N + 1) (hScale (R : ℝ) + 1) w with hw'
  have hDle : policyDepth policy w' ≤ N + 1 := policyDepth_le policy w'
  have hH : policyHorizon T i R N c C policy w = policyDepth policy w' + 1 := rfl
  rw [hH]
  have htake : ∀ u ≤ N + 1, (List.ofFn w').take u = (List.ofFn w).take u := by
    intro u hu'
    rw [hw', ofFn_padRestrict, List.take_take, min_eq_left hu']
  have hPball : ∀ u ≤ N + 1, (‖policyPath T i R N c C policy w u‖ < (R : ℝ) ↔
      (policyAt policy ((List.ofFn w').take u)).1.1 ∈ Metric.ball C.S.u C.S.R) := by
    intro u hu'
    rw [htake u hu', hu, hRC, Metric.mem_ball, dist_eq_norm]
    rfl
  have total : ((Finset.range (policyDepth policy w' + 1)).filter
      (fun u => ‖policyPath T i R N c C policy w u‖ < (R : ℝ))).card ≤
        policyDepth policy w' + 1 := (Finset.card_filter_le _ _).trans (by simp)
  by_cases hD : policyDepth policy w' = 0
  · rw [hD] at total ⊢
    omega
  · obtain ⟨k, hk⟩ : ∃ k, policyDepth policy w' = k + 1 := ⟨policyDepth policy w' - 1, by omega⟩
    have hkN : k ≤ N + 1 := by omega
    have hnc := policy_not_capped policy w' k (by omega)
    change ¬ cpConc C (policyAt policy ((List.ofFn w').take k)).2 at hnc
    have hlen : ((List.ofFn w').take k).length = k := by
      rw [List.length_take, List.length_ofFn]
      exact min_eq_left hkN
    have e1 : (List.range k).map (fun j => (policyAt policy (((List.ofFn w').take k).take j)).1) =
        (List.range k).map (fun j => (policyAt policy ((List.ofFn w').take j)).1) := by
      apply List.map_congr_left
      intro j hj
      have : j ≤ k := (List.mem_range.1 hj).le
      simp only [List.take_take, min_eq_left this]
    have htrace : (policyAt policy ((List.ofFn w').take k)).2 =
        (List.range k).map (fun j => (policyAt policy ((List.ofFn w').take j)).1) := by
      have h0 := policyAt_snd_eq _ _ _ policy ((List.ofFn w').take k)
      rw [hlen, e1] at h0
      simpa using h0
    have hcount : ((Finset.range k).filter (fun u =>
        (policyAt policy ((List.ofFn w').take u)).1.1 ∈ Metric.ball C.S.u C.S.R)).card < C.M := by
      rw [← length_filter_map_range (fun j => (policyAt policy ((List.ofFn w').take j)).1)
        (fun z => z.1 ∈ Metric.ball C.S.u C.S.R) k]
      rw [htrace] at hnc
      unfold cpConc at hnc
      exact not_le.1 hnc
    have hcount' : ((Finset.range k).filter
        (fun u => ‖policyPath T i R N c C policy w u‖ < (R : ℝ))).card < C.M := by
      have e : (Finset.range k).filter (fun u => ‖policyPath T i R N c C policy w u‖ < (R : ℝ)) =
          (Finset.range k).filter (fun u =>
            (policyAt policy ((List.ofFn w').take u)).1.1 ∈ Metric.ball C.S.u C.S.R) :=
        Finset.filter_congr (fun u hu' => hPball u (by
          have := Finset.mem_range.1 hu'
          omega))
      rw [e]
      exact hcount
    have split := card_filter_range_add_Ico
      (fun u => ‖policyPath T i R N c C policy w u‖ < (R : ℝ)) (a := k) (b := policyDepth policy w' + 1)
      (by omega)
    have hIco : ((Finset.Ico k (policyDepth policy w' + 1)).filter
        (fun u => ‖policyPath T i R N c C policy w u‖ < (R : ℝ))).card ≤ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Nat.card_Ico]
      omega
    omega

end PolicySection

/-! ## 6. The five fields of `LogOccupationInputs` -/

section Final

variable {d : ℕ} {I L : Type*} [MeasurableSpace L]

/-- **Fields `exc`, `N`, `visits`, `paid`, `parentCap` of `LogOccupationInputs`** for the stopped policy
record, the fixed list `centres` of holes and the Brownian law `B`.  The two remaining analytic estimates
are the hypotheses `tubeMass` (Brownian) and `holeMass` (walk side); the cap on the controller visits is
`hM`. -/
theorem policy_excursion_inputs {Ξ : Type*} [MeasurableSpace Ξ]
    (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (policy : CoverPolicy T i R N c C) (hu : C.S.u = c) (hRC : C.S.R = (R : ℝ))
    (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) (B : OccupationBrownian d Ξ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh D Clog κ p q C₀ : ℝ) (r : ℕ)
    (hR : 1 ≤ R) (hr : r ≤ R) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hL : 5 ≤ Lh) (hκ : κ ≤ 1)
    (hε : ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8)
    (tubeMass : TubeMass B t ξ R p)
    (holeMass : HoleMass μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
      (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
        (policyHorizon T i R N c C policy) centres)
      centres r R (excEntry centres t Lh r R) ((t + ξ / 2) * R) q)
    (hp : κ + 4 * (((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) + q) ≤ p)
    (hM : (C.M : ℝ) + 1 ≤ (R : ℝ) ^ 2 * (C₀ * Real.log R)) :
    ∃ (exc : OccupationTrials μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
        (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
          (policyHorizon T i R N c C policy) centres)
        (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B κ)
      (Nn : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
      (visits : ℕ → (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℝ),
      (∀ n w, n < Nn w →
        (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
          (∑ j ∈ Finset.range n, visits j w) + 2 * (R : ℝ) ^ 2) ∧
      (∀ n w, n < Nn w →
        (∑ j ∈ Finset.range n, visits j w) ≤ (R : ℝ) ^ 2 * (C₀ * Real.log R)) := by
  set sc : OccScale := ⟨t, ξ, Lh, D, Clog, r, R⟩
  set Y := policyPath T i R N c C policy
  set T₀ := policyHorizon T i R N c C policy
  have hd := policyHistData T i R N c C policy sc centres
  let exc := excursionTrials μ (fun s w => policyHist R w s) Y
    (violationStop sc Y T₀ centres) B centres t ξ Lh κ r R hd hR hr hξ hξ1 hL hκ hε p q
    tubeMass holeMass hp
  have capT : ∀ w, (occBall Y (violationStop sc Y T₀ centres) R w : ℝ) ≤
      (R : ℝ) ^ 2 * (C₀ * Real.log R) := by
    intro w
    have h1 : occBall Y (violationStop sc Y T₀ centres) R w ≤ C.M + 1 :=
      (card_filter_mono _ (Finset.range_subset.2 (violationStop_le sc Y T₀ centres w))).trans
        (policy_occBall_le T i R N c C policy hu hRC w)
    have h2 : (occBall Y (violationStop sc Y T₀ centres) R w : ℝ) ≤ (C.M : ℝ) + 1 := by
      exact_mod_cast h1
    exact h2.trans hM
  refine ⟨exc, excCount (excEntry centres t Lh r R) ((t + ξ / 2) * R) Y
      (violationStop sc Y T₀ centres),
    fun j w => (excVisits (excEntry centres t Lh r R) ((t + ξ / 2) * R) Y
      (violationStop sc Y T₀ centres) R j w : ℝ), ?_, ?_⟩
  · intro n w hn
    exact excPaid (excEntry centres t Lh r R) ((t + ξ / 2) * R) Y (violationStop sc Y T₀ centres)
      R n w hn
  · intro n w hn
    exact excParentCap (excEntry centres t Lh r R) ((t + ξ / 2) * R) Y
      (violationStop sc Y T₀ centres) R _ capT n w hn

end Final

#print axioms occupationStop_firstAfter
#print axioms excStart_stop
#print axioms excEnd_stop
#print axioms excScore_known
#print axioms tube_success
#print axioms excursionTrials
#print axioms excPaid
#print axioms excParentCap
#print axioms policyHistData
#print axioms policy_occBall_le
#print axioms policy_excursion_inputs

end ORRW.Theorem11.Coupling
