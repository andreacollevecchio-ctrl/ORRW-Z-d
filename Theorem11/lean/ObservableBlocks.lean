/-
  Task 71, part 1.  The canonical observable block process of Lemma `log`.

  UNCHECKED: this file has not been compiled by its author (no built mathlib was available).

  Manuscript: `ORRW.tex`, proof of Lemma `log`, "Start a block at the excursion start `x`, take
  `m = ⌊a₀ρ_x²⌋` ... run for `m` ticks or until displacement `ρ_x/4` is reached, `U_5` is hit or the
  excursion ends.  If the endpoint is in `U_L`, skip until outside it or until the excursion ends ...
  If the excursion continues let `x'` be the next start and set `Z = f(x') - f(x)`, otherwise set `Z = 2`."

  The existing `piecesOfPath` is `Classical.choice` of `exists_pieces_of_path`.  The chosen
  `RunningPieces` is only known to exist; nothing relates its `centre j` to an observed tick, so no
  stopping-time statement about it can be proved, and its underlying record is one single excursion
  `[0, T]` (blocks keep running outside the comparison ball).  This file replaces it by an explicit
  chronological construction:

  * `blkStart j w`: the `j`-th block start.  `blkStart 0` is the first entrance tick
    (`entryQ`, the same predicate as `excStart`), and `blkStart (j+1) = blkNext (blkStart j)` while
    `blkStart j < T`; afterwards it stays at `T` (padding).
  * `blkCfg w t`: the one-block record `OccupationBlockRecord.Cfg` started at `t`: the path frozen before
    `t`, the holes `U_5 ⊆ U_L`, the pole, `b = D r`, `a`, and the excursion end
    `exitAfter w t` = first tick after `t` that is `≥ T` or outside `B_{(t+ξ/2)R}`.
  * `blkNext w t`: the resumption tick of the block if the excursion continues, and otherwise the next
    entrance tick after the excursion end (`blkResetAt`).
  * `blkScore j w`: `blockScore` of the block (`f(x') - f(x)` or `2`), and `2` at padded indices.
  * `blkPieces`: the `RunningPieces` of `lemma35` built from these blocks (cover, duration, displacement).
  * `blkStart_stop`, `blkScore_known`: the starts are `occupationStop`s of any history with `HistData`,
    and the sum of the previous scores is read off the observed history at the next start.  The proofs
    use only agreement of the path and of the events `{T ≤ k}` through the start (`AgreeTo`).
  * `blkScore_size`: `|score| ≤ 2`.

  Ties.  A tick that is both an exit tick and in a hole ends the excursion (the test `nextT < e` fails).
  The tick `T` itself is never a block start; it is the single `last` tick of `blkPieces`.
-/
import PolicyExcursionTrials
import LogRadiusBlockDrift

open Set
open scoped Classical

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation

/-! ## 0. The first tick from `a` with a property -/

section First

/-- The first tick `≥ a` with property `Q`. -/
noncomputable def firstFrom (a : ℕ) (Q : ℕ → Prop) : ℕ := sInf {s | a ≤ s ∧ Q s}

theorem firstFrom_spec {a : ℕ} {Q : ℕ → Prop} (ex : ∃ s, a ≤ s ∧ Q s) :
    a ≤ firstFrom a Q ∧ Q (firstFrom a Q) := by
  have h := Nat.sInf_mem (s := {s | a ≤ s ∧ Q s}) ex
  exact h

theorem firstFrom_le {a s : ℕ} {Q : ℕ → Prop} (hs : a ≤ s) (hq : Q s) : firstFrom a Q ≤ s := by
  unfold firstFrom
  exact Nat.sInf_le ⟨hs, hq⟩

theorem firstFrom_not {a s : ℕ} {Q : ℕ → Prop} (hs : s < firstFrom a Q) (ha : a ≤ s) : ¬ Q s :=
  fun hq => absurd (firstFrom_le ha hq) (not_le.2 hs)

/-- The first tick is determined by the property through that tick. -/
theorem firstFrom_congr {a n : ℕ} {Q Q' : ℕ → Prop} (hQ : ∀ k ≤ n, (Q k ↔ Q' k))
    (hle : firstFrom a Q ≤ n) (ex : ∃ s, a ≤ s ∧ Q s) : firstFrom a Q' = firstFrom a Q := by
  obtain ⟨h1, h2⟩ := firstFrom_spec ex
  have h3 : Q' (firstFrom a Q) := (hQ _ hle).1 h2
  have ex' : ∃ s, a ≤ s ∧ Q' s := ⟨_, h1, h3⟩
  obtain ⟨h4, h5⟩ := firstFrom_spec ex'
  have h6 : firstFrom a Q' ≤ firstFrom a Q := firstFrom_le h1 h3
  have h7 : Q (firstFrom a Q') := (hQ _ (h6.trans hle)).2 h5
  exact le_antisymm h6 (firstFrom_le h4 h7)

theorem firstFrom_eq_iff {a n j : ℕ} {Q Q' : ℕ → Prop} (hQ : ∀ k ≤ n, (Q k ↔ Q' k)) (hj : j ≤ n)
    (ex : ∃ s, a ≤ s ∧ Q s) (ex' : ∃ s, a ≤ s ∧ Q' s) :
    j = firstFrom a Q ↔ j = firstFrom a Q' := by
  constructor
  · intro h
    have hle : firstFrom a Q ≤ n := le_of_eq_of_le h.symm hj
    exact h.trans (firstFrom_congr hQ hle ex).symm
  · intro h
    have hle : firstFrom a Q' ≤ n := le_of_eq_of_le h.symm hj
    exact h.trans (firstFrom_congr (fun k hk => (hQ k hk).symm) hle ex').symm

/-- A path frozen before the tick `t`. -/
def freeze {α : Type*} (y : ℕ → α) (t : ℕ) : ℕ → α := fun j => y (max j t)

theorem freeze_of_le {α : Type*} (y : ℕ → α) {t j : ℕ} (h : t ≤ j) : freeze y t j = y j := by
  show y (max j t) = y j
  rw [max_eq_left h]

theorem freeze_of_ge {α : Type*} (y : ℕ → α) {t j : ℕ} (h : j ≤ t) : freeze y t j = y t := by
  show y (max j t) = y t
  rw [max_eq_right h]

/-- The block score depends only on the next start, the termination test and two positions. -/
theorem blockScore_congr {F : Type*} [NormedAddCommGroup F] (c c' : Cfg F) (s : ℕ)
    (hb : c'.b = c.b) (hz : c'.z = c.z) (hn : c'.nextT s = c.nextT s)
    (he : c'.nextT s < c'.e ↔ c.nextT s < c.e)
    (hy1 : c'.Y (c.nextT s) = c.Y (c.nextT s)) (hy2 : c'.Y s = c.Y s) :
    blockScore c' s = blockScore c s := by
  unfold blockScore
  by_cases h : c.nextT s < c.e
  · rw [if_pos h, if_pos (he.2 h), hn, hb, hz, hy1, hy2]
  · rw [if_neg h, if_neg (fun h' => h (he.1 h'))]

end First

/-! ## 1. The fixed data -/

/-- The data of Lemma `log` fixed before the walk: the hole centres, the annulus `t`, the margin `ξ`,
the hole factor `L`, the smoothing factor `D`, the block length parameter `a = a₀`, and the scales. -/
structure BlockSetup (d : ℕ) where
  centres : Finset (EuclideanSpace ℝ (Fin d))
  t : ℝ
  ξ : ℝ
  L : ℝ
  D : ℝ
  a : ℝ
  r : ℕ
  R : ℕ

namespace BlockSetup

variable {d : ℕ} (S : BlockSetup d)

/-- The entrance region `B_{tR} ∖ U_L` of the excursions; it is also the region of the retained ticks. -/
def entry : Set (EuclideanSpace ℝ (Fin d)) := excEntry S.centres S.t S.L S.r S.R

/-- The excursion radius `(t + ξ/2) R`. -/
noncomputable def rho : ℝ := (S.t + S.ξ / 2) * S.R

/-- The closed `5r` holes. -/
def U5 : Set (EuclideanSpace ℝ (Fin d)) := {x | ∃ u ∈ S.centres, dist x u ≤ 5 * (S.r : ℝ)}

/-- The closed `Lr` holes. -/
def UL : Set (EuclideanSpace ℝ (Fin d)) := {x | ∃ u ∈ S.centres, dist x u ≤ S.L * (S.r : ℝ)}

/-- The comparison region `B_{(t+ξ)R} ∖ U_5` of `lemma35`. -/
def region : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 ((S.t + S.ξ) * S.R) ∩ outsideHoles S.centres (5 * (S.r : ℝ))

theorem tR_le_rho (hξ : 0 ≤ S.ξ) : S.t * S.R ≤ S.rho := by
  have h1 : S.rho = (S.t + S.ξ / 2) * S.R := rfl
  have h2 := mul_nonneg hξ (Nat.cast_nonneg (α := ℝ) S.R)
  have h3 : (S.t + S.ξ / 2) * (S.R : ℝ) = S.t * S.R + S.ξ * S.R / 2 := by ring
  linarith [h1, h2, h3]

end BlockSetup

/-! ## 2. Blocks -/

section Blocks

variable {d : ℕ} {Ω : Type*} (S : BlockSetup d) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
  (p : EuclideanSpace ℝ (Fin d))

theorem exit_ex (w : Ω) (a : ℕ) : ∃ s, a ≤ s ∧ exitQ S.rho Y T w s :=
  ⟨max a (T w), le_max_left _ _, Or.inl (le_max_right _ _)⟩

theorem entry_ex (w : Ω) (a : ℕ) : ∃ s, a ≤ s ∧ entryQ S.entry Y T w s :=
  ⟨max a (T w), le_max_left _ _, Or.inr (le_max_right _ _)⟩

/-- The end of the excursion containing a block started at `t`: the first tick after `t` that is `≥ T`
or outside `B_{(t+ξ/2)R}`. -/
noncomputable def exitAfter (w : Ω) (t : ℕ) : ℕ := firstFrom (t + 1) (exitQ S.rho Y T w)

theorem exitAfter_gt (w : Ω) (t : ℕ) : t < exitAfter S Y T w t :=
  Nat.lt_of_succ_le (firstFrom_spec (exit_ex S Y T w (t + 1))).1

theorem exitAfter_exit (w : Ω) (t : ℕ) : exitQ S.rho Y T w (exitAfter S Y T w t) :=
  (firstFrom_spec (exit_ex S Y T w (t + 1))).2

theorem exitAfter_le {w : Ω} {t : ℕ} (ht : t < T w) : exitAfter S Y T w t ≤ T w :=
  firstFrom_le (Nat.succ_le_of_lt ht) (Or.inl le_rfl)

theorem not_exit_before {w : Ω} {t k : ℕ} (h1 : t < k) (h2 : k < exitAfter S Y T w t) :
    ¬ exitQ S.rho Y T w k :=
  firstFrom_not h2 (Nat.succ_le_of_lt h1)

theorem norm_le_before {w : Ω} {t k : ℕ} (h1 : t < k) (h2 : k < exitAfter S Y T w t) :
    ‖Y w k‖ ≤ S.rho := by
  by_contra h
  exact not_exit_before S Y T h1 h2 (Or.inr (not_le.1 h))

/-- The one-block record started at `t`. -/
noncomputable def blkCfg (w : Ω) (t : ℕ) : Cfg (EuclideanSpace ℝ (Fin d)) :=
  ⟨freeze (Y w) t, S.U5, S.UL, p, S.D * S.r, S.a, exitAfter S Y T w t⟩

theorem blkCfg_lt_e (w : Ω) (t : ℕ) : t < (blkCfg S Y T p w t).e := exitAfter_gt S Y T w t

theorem blkCfg_Y_of_le (w : Ω) {t j : ℕ} (h : t ≤ j) : (blkCfg S Y T p w t).Y j = Y w j :=
  freeze_of_le (Y w) h

theorem blkCfg_Y_of_ge (w : Ω) {t j : ℕ} (h : j ≤ t) : (blkCfg S Y T p w t).Y j = Y w t :=
  freeze_of_ge (Y w) h

theorem blkCfg_nextT (w : Ω) (t : ℕ) :
    (blkCfg S Y T p w t).nextT t =
      (blkCfg S Y T p w t).resumeTime ((blkCfg S Y T p w t).stopTime t) := by
  unfold Cfg.nextT
  rw [if_pos (blkCfg_lt_e S Y T p w t)]

theorem blkCfg_stop_le (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) (t : ℕ) :
    (blkCfg S Y T p w t).stopTime t ≤ (blkCfg S Y T p w t).e :=
  (stopTime_le (blkCfg S Y T p w t) ha hab (blkCfg_lt_e S Y T p w t)).2

theorem blkCfg_lt_stop (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) (t : ℕ) :
    t < (blkCfg S Y T p w t).stopTime t :=
  lt_stopTime (blkCfg S Y T p w t) ha hab (blkCfg_lt_e S Y T p w t)

theorem blkCfg_stop_le_next (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) (t : ℕ) :
    (blkCfg S Y T p w t).stopTime t ≤ (blkCfg S Y T p w t).nextT t := by
  rw [blkCfg_nextT]
  exact ge_resumeTime (blkCfg S Y T p w t) (blkCfg_stop_le S Y T p ha hab w t)

theorem blkCfg_next_le (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) (t : ℕ) :
    (blkCfg S Y T p w t).nextT t ≤ (blkCfg S Y T p w t).e := by
  rw [blkCfg_nextT]
  exact resumeTime_le (blkCfg S Y T p w t) (blkCfg_stop_le S Y T p ha hab w t)

theorem blkCfg_lt_next (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) (t : ℕ) :
    t < (blkCfg S Y T p w t).nextT t :=
  lt_of_lt_of_le (blkCfg_lt_stop S Y T p ha hab w t) (blkCfg_stop_le_next S Y T p ha hab w t)

/-- The block started at `t` is the last block of its excursion. -/
def blkResetAt (w : Ω) (t : ℕ) : Prop :=
  ¬ ((blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e)

/-- The next block start: the resumption tick while the excursion continues, otherwise the next
entrance tick (or `T`) after the excursion end. -/
noncomputable def blkNext (w : Ω) (t : ℕ) : ℕ :=
  if (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e then (blkCfg S Y T p w t).nextT t
  else firstFrom (exitAfter S Y T w t) (entryQ S.entry Y T w)

theorem blkNext_of_lt {w : Ω} {t : ℕ}
    (h : (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e) :
    blkNext S Y T p w t = (blkCfg S Y T p w t).nextT t := by
  unfold blkNext
  rw [if_pos h]

theorem blkNext_of_not {w : Ω} {t : ℕ}
    (h : ¬ (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e) :
    blkNext S Y T p w t = firstFrom (exitAfter S Y T w t) (entryQ S.entry Y T w) := by
  unfold blkNext
  rw [if_neg h]

theorem lt_blkNext (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) (t : ℕ) :
    t < blkNext S Y T p w t := by
  by_cases h : (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e
  · rw [blkNext_of_lt S Y T p h]
    exact blkCfg_lt_next S Y T p ha hab w t
  · rw [blkNext_of_not S Y T p h]
    exact lt_of_lt_of_le (exitAfter_gt S Y T w t) (firstFrom_spec (entry_ex S Y T w _)).1

theorem nextT_le_blkNext (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) (t : ℕ) :
    (blkCfg S Y T p w t).nextT t ≤ blkNext S Y T p w t := by
  by_cases h : (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e
  · exact (blkNext_of_lt S Y T p h).ge
  · rw [blkNext_of_not S Y T p h]
    exact (blkCfg_next_le S Y T p ha hab w t).trans (firstFrom_spec (entry_ex S Y T w _)).1

theorem blkNext_le_T (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) {w : Ω} {t : ℕ}
    (ht : t < T w) : blkNext S Y T p w t ≤ T w := by
  by_cases h : (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e
  · rw [blkNext_of_lt S Y T p h]
    exact ((blkCfg_next_le S Y T p ha hab w t).trans (exitAfter_le S Y T ht))
  · rw [blkNext_of_not S Y T p h]
    exact firstFrom_le (exitAfter_le S Y T ht) (Or.inr le_rfl)

/-- **The block starts.** -/
noncomputable def blkStart : ℕ → Ω → ℕ
  | 0 => fun w => firstFrom 0 (entryQ S.entry Y T w)
  | j + 1 => fun w =>
      if blkStart j w < T w then blkNext S Y T p w (blkStart j w) else blkStart j w

theorem blkStart_zero (w : Ω) :
    blkStart S Y T p 0 w = firstFrom 0 (entryQ S.entry Y T w) := rfl

theorem blkStart_succ (j : ℕ) (w : Ω) :
    blkStart S Y T p (j + 1) w =
      if blkStart S Y T p j w < T w then blkNext S Y T p w (blkStart S Y T p j w)
      else blkStart S Y T p j w := rfl

theorem blkStart_succ_of_lt {j : ℕ} {w : Ω} (h : blkStart S Y T p j w < T w) :
    blkStart S Y T p (j + 1) w = blkNext S Y T p w (blkStart S Y T p j w) := by
  rw [blkStart_succ, if_pos h]

theorem blkStart_succ_of_not {j : ℕ} {w : Ω} (h : ¬ blkStart S Y T p j w < T w) :
    blkStart S Y T p (j + 1) w = blkStart S Y T p j w := by
  rw [blkStart_succ, if_neg h]

theorem blkStart_le_T (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (j : ℕ) (w : Ω) :
    blkStart S Y T p j w ≤ T w := by
  induction j with
  | zero =>
    rw [blkStart_zero]
    exact firstFrom_le (Nat.zero_le _) (Or.inr le_rfl)
  | succ j ih =>
    by_cases h : blkStart S Y T p j w < T w
    · rw [blkStart_succ_of_lt S Y T p h]
      exact blkNext_le_T S Y T p ha hab h
    · rw [blkStart_succ_of_not S Y T p h]
      exact ih

theorem blkStart_le_succ (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (j : ℕ) (w : Ω) :
    blkStart S Y T p j w ≤ blkStart S Y T p (j + 1) w := by
  by_cases h : blkStart S Y T p j w < T w
  · rw [blkStart_succ_of_lt S Y T p h]
    exact (lt_blkNext S Y T p ha hab w _).le
  · exact (blkStart_succ_of_not S Y T p h).ge

theorem blkStart_lt_succ (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) {j : ℕ} {w : Ω}
    (h : blkStart S Y T p j w < T w) :
    blkStart S Y T p j w < blkStart S Y T p (j + 1) w := by
  rw [blkStart_succ_of_lt S Y T p h]
  exact lt_blkNext S Y T p ha hab w _

theorem blkStart_mono (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) {i j : ℕ}
    (h : i ≤ j) : blkStart S Y T p i w ≤ blkStart S Y T p j w := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (blkStart_le_succ S Y T p ha hab j w)

theorem blkStart_growth (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) (j : ℕ) :
    T w ≤ blkStart S Y T p j w ∨ j ≤ blkStart S Y T p j w := by
  induction j with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ j ih =>
    by_cases h : blkStart S Y T p j w < T w
    · right
      have h1 := blkStart_lt_succ S Y T p ha hab h
      rcases ih with h2 | h2
      · omega
      · omega
    · left
      rw [blkStart_succ_of_not S Y T p h]
      exact not_lt.1 h

/-- The number of actual blocks: the first padded index. -/
noncomputable def blkCount (w : Ω) : ℕ := sInf {j | T w ≤ blkStart S Y T p j w}

theorem blkCount_spec (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) :
    T w ≤ blkStart S Y T p (blkCount S Y T p w) w := by
  have ex : ∃ j, T w ≤ blkStart S Y T p j w := by
    rcases blkStart_growth S Y T p ha hab w (T w) with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have h := Nat.sInf_mem (s := {j | T w ≤ blkStart S Y T p j w}) ex
  exact h

theorem lt_blkCount {j : ℕ} {w : Ω} (h : j < blkCount S Y T p w) :
    blkStart S Y T p j w < T w := by
  have h' : j < sInf {j | T w ≤ blkStart S Y T p j w} := h
  have := Nat.not_mem_of_lt_sInf h'
  simpa only [Set.mem_setOf_eq, not_le] using this

theorem lt_blkCount_of_lt (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) {j : ℕ} {w : Ω}
    (h : blkStart S Y T p j w < T w) : j < blkCount S Y T p w := by
  by_contra hn
  have h1 := blkStart_mono S Y T p ha hab w (not_lt.1 hn)
  have h2 := blkCount_spec S Y T p ha hab w
  omega

/-- **Where an actual block starts**: outside the `Lr` holes and inside `B_{(t+ξ/2)R}`. -/
theorem blkStart_loc (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (hξ : 0 ≤ S.ξ) {j : ℕ}
    {w : Ω} (h : blkStart S Y T p j w < T w) :
    Y w (blkStart S Y T p j w) ∈ outsideHoles S.centres (S.L * (S.r : ℝ)) ∧
      ‖Y w (blkStart S Y T p j w)‖ ≤ S.rho := by
  cases j with
  | zero =>
    have hq := (firstFrom_spec (entry_ex S Y T w 0)).2
    rw [blkStart_zero] at h ⊢
    rcases hq with ⟨_, hin⟩ | hT
    · exact ⟨hin.2, (excEntry_norm S.centres S.r S.R hin).trans (S.tR_le_rho hξ)⟩
    · exact absurd hT (not_le.2 h)
  | succ j =>
    have hj : blkStart S Y T p j w < T w := by
      by_contra hn
      rw [blkStart_succ_of_not S Y T p hn] at h
      exact hn h
    rw [blkStart_succ_of_lt S Y T p hj] at h ⊢
    obtain ⟨t, ht⟩ : ∃ t, t = blkStart S Y T p j w := ⟨_, rfl⟩
    rw [← ht] at h ⊢
    by_cases hb : (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e
    · rw [blkNext_of_lt S Y T p hb]
      have hmem := resumeTime_mem (blkCfg S Y T p w t) (blkCfg_stop_le S Y T p ha hab w t)
      rw [← blkCfg_nextT S Y T p w t] at hmem
      obtain ⟨_, hor⟩ := hmem
      have hY : (blkCfg S Y T p w t).Y ((blkCfg S Y T p w t).nextT t) ∉ (blkCfg S Y T p w t).UL := by
        rcases hor with h1 | h1
        · exact absurd h1 (ne_of_lt hb)
        · exact h1
      rw [blkCfg_Y_of_le S Y T p w (blkCfg_lt_next S Y T p ha hab w t).le] at hY
      refine ⟨fun u hu => ?_, norm_le_before S Y T (blkCfg_lt_next S Y T p ha hab w t) hb⟩
      by_contra hle
      exact hY ⟨u, hu, not_lt.1 hle⟩
    · rw [blkNext_of_not S Y T p hb] at h ⊢
      have hq := (firstFrom_spec (entry_ex S Y T w (exitAfter S Y T w t))).2
      rcases hq with ⟨_, hin⟩ | hT
      · exact ⟨hin.2, (excEntry_norm S.centres S.r S.R hin).trans (S.tR_le_rho hξ)⟩
      · exact absurd hT (not_le.2 h)

/-! ## 3. The running pieces -/

/-- A retained tick before `T` lies in a block interval `[blkStart i, blkStart (i+1))` of an actual
block. -/
theorem exists_blk (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) {w : Ω} {j0 : ℕ}
    (hT : j0 < T w) (hin : Y w j0 ∈ S.entry) :
    ∃ i, i < blkCount S Y T p w ∧ blkStart S Y T p i w ≤ j0 ∧
      j0 < blkStart S Y T p (i + 1) w := by
  have hex : ∃ k, j0 < blkStart S Y T p k w :=
    ⟨blkCount S Y T p w, lt_of_lt_of_le hT (blkCount_spec S Y T p ha hab w)⟩
  have h0 : blkStart S Y T p 0 w ≤ j0 := by
    rw [blkStart_zero]
    exact firstFrom_le (Nat.zero_le _) (Or.inl ⟨hT, hin⟩)
  have hsp := Nat.find_spec hex
  have hk0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hsp
    omega
  have hmin : ¬ j0 < blkStart S Y T p (Nat.find hex - 1) w := Nat.find_min hex (by omega)
  have e1 : Nat.find hex - 1 + 1 = Nat.find hex := by omega
  refine ⟨Nat.find hex - 1, ?_, not_lt.1 hmin, ?_⟩
  · exact lt_blkCount_of_lt S Y T p ha hab (lt_of_le_of_lt (not_lt.1 hmin) hT)
  · rw [e1]
    exact hsp

theorem blk_cover (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) :
    retainedTicks (Y w) (T w)
        (Metric.closedBall 0 (S.t * S.R) ∩ outsideHoles S.centres (S.L * (S.r : ℝ))) ⊆
      ({T w} : Finset ℕ) ∪ (Finset.range (blkCount S Y T p w)).biUnion
        (fun i => Finset.Ico (blkStart S Y T p i w)
          ((blkCfg S Y T p w (blkStart S Y T p i w)).stopTime (blkStart S Y T p i w))) := by
  intro j hj
  have hj' := hj
  simp only [retainedTicks, Finset.mem_filter, Finset.mem_range] at hj'
  obtain ⟨hjT, hreg⟩ := hj'
  have hle : j ≤ T w := by omega
  rcases hle.eq_or_lt with h | h
  · exact Finset.mem_union_left _ (by rw [h]; exact Finset.mem_singleton_self _)
  · have hin : Y w j ∈ S.entry := hreg
    obtain ⟨i, hi, hi1, hi2⟩ := exists_blk S Y T p ha hab h hin
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, ?_⟩)
    rw [Finset.mem_Ico]
    refine ⟨hi1, ?_⟩
    have hlive := lt_blkCount S Y T p hi
    rw [blkStart_succ_of_lt S Y T p hlive] at hi2
    obtain ⟨t, ht⟩ : ∃ t, t = blkStart S Y T p i w := ⟨_, rfl⟩
    rw [← ht] at hi1 hi2 ⊢
    by_contra hnot
    have hstop : (blkCfg S Y T p w t).stopTime t ≤ j := not_lt.1 hnot
    have hYj : (blkCfg S Y T p w t).Y j = Y w j := blkCfg_Y_of_le S Y T p w hi1
    have skip : j < (blkCfg S Y T p w t).resumeTime ((blkCfg S Y T p w t).stopTime t) → False := by
      intro hlt
      have hUL := (skip_mem_UL (blkCfg S Y T p w t) hstop hlt).1
      rw [hYj] at hUL
      obtain ⟨u, hu, hdu⟩ := hUL
      exact absurd (hin.2 u hu) (not_lt.2 hdu)
    by_cases hb : (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e
    · rw [blkNext_of_lt S Y T p hb, blkCfg_nextT] at hi2
      exact skip hi2
    · rw [blkNext_of_not S Y T p hb] at hi2
      have hne : (blkCfg S Y T p w t).nextT t = (blkCfg S Y T p w t).e :=
        le_antisymm (blkCfg_next_le S Y T p ha hab w t) (not_lt.1 hb)
      by_cases hje : j < (blkCfg S Y T p w t).e
      · rw [← hne, blkCfg_nextT] at hje
        exact skip hje
      · exact firstFrom_not hi2 (not_lt.1 hje) (Or.inl ⟨h, hin⟩)

theorem blk_duration (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) :
    ∀ i, i < blkCount S Y T p w →
      (((Finset.Ico (blkStart S Y T p i w)
        ((blkCfg S Y T p w (blkStart S Y T p i w)).stopTime (blkStart S Y T p i w))).card : ℕ) : ℝ) ≤
        S.a * ((S.D * S.r) ^ 2 + dist (Y w (blkStart S Y T p i w)) p ^ 2) := by
  intro i _
  obtain ⟨t, ht⟩ : ∃ t, t = blkStart S Y T p i w := ⟨_, rfl⟩
  rw [← ht]
  have hb := (stopTime_le (blkCfg S Y T p w t) ha hab (blkCfg_lt_e S Y T p w t)).1
  have hcard : (Finset.Ico t ((blkCfg S Y T p w t).stopTime t)).card ≤
      (blkCfg S Y T p w t).runLen ((blkCfg S Y T p w t).Y t) := by
    rw [Nat.card_Ico]
    omega
  have hY : (blkCfg S Y T p w t).Y t = Y w t := blkCfg_Y_of_le S Y T p w le_rfl
  calc (((Finset.Ico t ((blkCfg S Y T p w t).stopTime t)).card : ℕ) : ℝ)
      ≤ ((blkCfg S Y T p w t).runLen ((blkCfg S Y T p w t).Y t) : ℝ) := Nat.cast_le.2 hcard
    _ ≤ (blkCfg S Y T p w t).a * (blkCfg S Y T p w t).rho2 ((blkCfg S Y T p w t).Y t) :=
        runLen_le (blkCfg S Y T p w t) ha _
    _ = (blkCfg S Y T p w t).a * (blkCfg S Y T p w t).rho2 (Y w t) := by rw [hY]
    _ = S.a * ((S.D * S.r) ^ 2 + dist (Y w t) p ^ 2) := rfl

theorem blk_displacement (w : Ω) :
    ∀ i, i < blkCount S Y T p w →
      ∀ j ∈ Finset.Ico (blkStart S Y T p i w)
        ((blkCfg S Y T p w (blkStart S Y T p i w)).stopTime (blkStart S Y T p i w)),
      dist (Y w (blkStart S Y T p i w)) (Y w j) ≤
        Real.sqrt ((S.D * S.r) ^ 2 + dist (Y w (blkStart S Y T p i w)) p ^ 2) / 4 := by
  intro i _ j hj
  obtain ⟨t, ht⟩ : ∃ t, t = blkStart S Y T p i w := ⟨_, rfl⟩
  rw [← ht] at hj ⊢
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
  have h := displacement_before_stop (blkCfg S Y T p w t) h1 h2
  have hYt : (blkCfg S Y T p w t).Y t = Y w t := blkCfg_Y_of_le S Y T p w le_rfl
  have hYj : (blkCfg S Y T p w t).Y j = Y w j := blkCfg_Y_of_le S Y T p w h1
  rw [hYt, hYj] at h
  exact h

/-- **The canonical running pieces** (the `pieces` input of `lemma35`).  Parts are the running
intervals `[blkStart i, stop)`, centres are the positions at the block starts, and the single extra
tick is `T`. -/
noncomputable def blkPieces (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) :
    RunningPieces (Y w)
      (retainedTicks (Y w) (T w)
        (Metric.closedBall 0 (S.t * S.R) ∩ outsideHoles S.centres (S.L * (S.r : ℝ))))
      p (S.D * S.r) S.a where
  count := blkCount S Y T p w
  part := fun i => Finset.Ico (blkStart S Y T p i w)
    ((blkCfg S Y T p w (blkStart S Y T p i w)).stopTime (blkStart S Y T p i w))
  centre := fun i => Y w (blkStart S Y T p i w)
  last := {T w}
  lastSize := by simp
  cover := blk_cover S Y T p ha hab w
  duration := blk_duration S Y T p ha hab w
  displacement := blk_displacement S Y T p w

theorem blkPieces_count (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) :
    (blkPieces S Y T p ha hab w).count = blkCount S Y T p w := rfl

theorem blkPieces_centre (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (w : Ω) (j : ℕ) :
    (blkPieces S Y T p ha hab w).centre j = Y w (blkStart S Y T p j w) := rfl

end Blocks

/-! ## 4. Observability -/

section Agreement

variable {d : ℕ} {Ω : Type*} {Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)} {T : Ω → ℕ}

/-- Two outcomes have the same path and the same events `{T ≤ k}` through the tick `n`. -/
def AgreeTo (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (w v : Ω) (n : ℕ) : Prop :=
  (∀ k ≤ n, Y w k = Y v k) ∧ (∀ k ≤ n, (T w ≤ k ↔ T v ≤ k))

theorem agreeTo_symm {w v : Ω} {n : ℕ} (h : AgreeTo Y T w v n) : AgreeTo Y T v w n :=
  ⟨fun k hk => (h.1 k hk).symm, fun k hk => (h.2 k hk).symm⟩

theorem agreeTo_of_hist {H : Type*} {hist : ℕ → Ω → H} (hd : HistData hist Y T) {n : ℕ} {w v : Ω}
    (h : hist n w = hist n v) : AgreeTo Y T w v n :=
  ⟨fun k hk => hd.walk n w v h k hk, fun k hk => hd.stop k w v (hd.pref k n w v hk h)⟩

theorem agreeTo_live {w v : Ω} {n k : ℕ} (h : AgreeTo Y T w v n) (hk : k ≤ n) (hl : k < T w) :
    k < T v := by
  by_contra hn
  exact absurd ((h.2 k hk).2 (not_lt.1 hn)) (not_le.2 hl)

theorem agreeTo_exit {ρ : ℝ} {w v : Ω} {n : ℕ} (h : AgreeTo Y T w v n) :
    ∀ k ≤ n, (exitQ ρ Y T w k ↔ exitQ ρ Y T v k) := by
  intro k hk
  unfold exitQ
  rw [h.1 k hk, h.2 k hk]

theorem agreeTo_entry {reg : Set (EuclideanSpace ℝ (Fin d))} {w v : Ω} {n : ℕ}
    (h : AgreeTo Y T w v n) : ∀ k ≤ n, (entryQ reg Y T w k ↔ entryQ reg Y T v k) := by
  intro k hk
  have hT := h.2 k hk
  have lt : k < T w ↔ k < T v := by
    rw [← not_le, ← not_le]
    exact not_congr hT
  unfold entryQ
  rw [lt, h.1 k hk, hT]

end Agreement

section Observable

variable {d : ℕ} {Ω : Type*} (S : BlockSetup d) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
  (p : EuclideanSpace ℝ (Fin d))

/-- **One block is determined by the prefix through its next start.**  If `w` and `v` agree through
a tick `n` at or after the resumption tick of the block of `w` started at `t`, the block of `v` started
at `t` has the same resumption tick, the same termination test, the same excursion end when the block
is terminal, and the same score. -/
theorem blkCfg_congr (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) {w v : Ω} {t n : ℕ}
    (hN : (blkCfg S Y T p w t).nextT t ≤ n) (ag : AgreeTo Y T w v n) :
    (blkCfg S Y T p v t).nextT t = (blkCfg S Y T p w t).nextT t ∧
    ((blkCfg S Y T p v t).nextT t < (blkCfg S Y T p v t).e ↔
      (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e) ∧
    (¬ (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e →
      exitAfter S Y T v t = exitAfter S Y T w t) ∧
    blockScore (blkCfg S Y T p v t) t = blockScore (blkCfg S Y T p w t) t := by
  have htN : t ≤ (blkCfg S Y T p w t).nextT t := (blkCfg_lt_next S Y T p ha hab w t).le
  have hY : ∀ j, j ≤ (blkCfg S Y T p w t).nextT t →
      (blkCfg S Y T p w t).Y j = freeze (Y v) t j := by
    intro j hj
    show Y w (max j t) = Y v (max j t)
    exact ag.1 _ (max_le (hj.trans hN) (htN.trans hN))
  have hEnd : ∀ j, j ≤ (blkCfg S Y T p w t).nextT t →
      (j = (blkCfg S Y T p w t).e ↔ j = exitAfter S Y T v t) := by
    intro j hj
    exact firstFrom_eq_iff (a := t + 1) (Q := exitQ S.rho Y T w) (Q' := exitQ S.rho Y T v)
      (agreeTo_exit ag) (hj.trans hN) (exit_ex S Y T w (t + 1)) (exit_ex S Y T v (t + 1))
  have kN : (blkCfg S Y T p v t).nextT t = (blkCfg S Y T p w t).nextT t :=
    nextT_congr (blkCfg S Y T p w t) ha hab (blkCfg_lt_e S Y T p w t).le (freeze (Y v) t)
      (exitAfter S Y T v t) hY hEnd
  have hNw : (blkCfg S Y T p w t).nextT t ≤ (blkCfg S Y T p w t).e :=
    blkCfg_next_le S Y T p ha hab w t
  have hNv : (blkCfg S Y T p w t).nextT t ≤ (blkCfg S Y T p v t).e := by
    have h := blkCfg_next_le S Y T p ha hab v t
    rw [kN] at h
    exact h
  have hE := hEnd _ le_rfl
  have iffLt : (blkCfg S Y T p v t).nextT t < (blkCfg S Y T p v t).e ↔
      (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e := by
    rw [kN]
    constructor
    · intro h1
      exact lt_of_le_of_ne hNw (fun eq => (ne_of_lt h1) (hE.1 eq))
    · intro h1
      exact lt_of_le_of_ne hNv (fun eq => (ne_of_lt h1) (hE.2 eq))
  refine ⟨kN, iffLt, ?_, ?_⟩
  · intro hb
    have h0 : (blkCfg S Y T p w t).nextT t = (blkCfg S Y T p w t).e :=
      le_antisymm hNw (not_lt.1 hb)
    exact (hE.1 h0).symm.trans h0
  · exact blockScore_congr (blkCfg S Y T p w t) (blkCfg S Y T p v t) t rfl rfl kN iffLt
      (hY _ le_rfl).symm (hY t htN).symm

theorem blkNext_congr (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) {w v : Ω} {t n : ℕ}
    (hn : blkNext S Y T p w t ≤ n) (ag : AgreeTo Y T w v n) :
    blkNext S Y T p v t = blkNext S Y T p w t := by
  have hN : (blkCfg S Y T p w t).nextT t ≤ n := (nextT_le_blkNext S Y T p ha hab w t).trans hn
  obtain ⟨kN, iffLt, hex, _⟩ := blkCfg_congr S Y T p ha hab hN ag
  by_cases hb : (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e
  · rw [blkNext_of_lt S Y T p hb, blkNext_of_lt S Y T p (iffLt.2 hb)]
    exact kN
  · rw [blkNext_of_not S Y T p hb] at hn ⊢
    rw [blkNext_of_not S Y T p (w := v) (t := t) (fun h => hb (iffLt.1 h)), hex hb]
    exact firstFrom_congr (agreeTo_entry ag) hn (entry_ex S Y T w _)

/-- **Prefix agreement of the starts.**  If `w` and `v` agree through a tick at or after the `j`-th
start of `w`, the `j`-th starts coincide. -/
theorem blkStart_agree (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) {w v : Ω} {n : ℕ}
    (ag : AgreeTo Y T w v n) (j : ℕ) (hn : blkStart S Y T p j w ≤ n) :
    blkStart S Y T p j v = blkStart S Y T p j w := by
  induction j with
  | zero =>
    rw [blkStart_zero] at hn
    rw [blkStart_zero, blkStart_zero]
    exact firstFrom_congr (agreeTo_entry ag) hn (entry_ex S Y T w 0)
  | succ j ih =>
    have hmono := blkStart_le_succ S Y T p ha hab j w
    have hj : blkStart S Y T p j v = blkStart S Y T p j w := ih (hmono.trans hn)
    by_cases live : blkStart S Y T p j w < T w
    · have livev : blkStart S Y T p j v < T v := by
        rw [hj]
        exact agreeTo_live ag (hmono.trans hn) live
      rw [blkStart_succ_of_lt S Y T p live] at hn ⊢
      rw [blkStart_succ_of_lt S Y T p livev, hj]
      exact blkNext_congr S Y T p ha hab hn ag
    · have deadv : ¬ blkStart S Y T p j v < T v := by
        rw [hj]
        intro h
        exact live (agreeTo_live (agreeTo_symm ag) (hmono.trans hn) h)
      rw [blkStart_succ_of_not S Y T p live, blkStart_succ_of_not S Y T p deadv]
      exact hj

/-- **The block starts are stopping times of the observed history.** -/
theorem blkStart_stop {H : Type*} {hist : ℕ → Ω → H} (hd : HistData hist Y T) (ha : 0 ≤ S.a)
    (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (j : ℕ) : occupationStop hist (blkStart S Y T p j) := by
  intro w v h
  exact blkStart_agree S Y T p ha hab (agreeTo_of_hist hd h) j le_rfl

/-- The reset predicate of the telescoping budget: the `j`-th block is the last block of its
excursion (or a padded index). -/
def blkReset (w : Ω) (j : ℕ) : Prop := blkResetAt S Y T p w (blkStart S Y T p j w)

/-- **The block score**: `f(x') - f(x)` at the next start of the same excursion, `2` for the last
block of an excursion, and `2` at padded indices. -/
noncomputable def blkScore (j : ℕ) (w : Ω) : ℝ :=
  if blkStart S Y T p j w < T w then
    blockScore (blkCfg S Y T p w (blkStart S Y T p j w)) (blkStart S Y T p j w)
  else 2

theorem blkScore_agree (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) {w v : Ω} {i n : ℕ}
    (hn : blkStart S Y T p (i + 1) w ≤ n) (ag : AgreeTo Y T w v n) :
    blkScore S Y T p i v = blkScore S Y T p i w := by
  have hle := (blkStart_le_succ S Y T p ha hab i w).trans hn
  have hi := blkStart_agree S Y T p ha hab ag i hle
  unfold blkScore
  by_cases live : blkStart S Y T p i w < T w
  · have livev : blkStart S Y T p i v < T v := by
      rw [hi]
      exact agreeTo_live ag hle live
    rw [blkStart_succ_of_lt S Y T p live] at hn
    rw [if_pos live, if_pos livev, hi]
    exact (blkCfg_congr S Y T p ha hab ((nextT_le_blkNext S Y T p ha hab w _).trans hn) ag).2.2.2
  · have deadv : ¬ blkStart S Y T p i v < T v := by
      rw [hi]
      intro h
      exact live (agreeTo_live (agreeTo_symm ag) hle h)
    rw [if_neg live, if_neg deadv]

/-- **The previous scores are known at the next observed start.** -/
theorem blkScore_known {H : Type*} {hist : ℕ → Ω → H} (hd : HistData hist Y T) (ha : 0 ≤ S.a)
    (hab : 1 ≤ S.a * (S.D * S.r) ^ 2) (j : ℕ) {w v : Ω}
    (h : observedAt hist (blkStart S Y T p j) w = observedAt hist (blkStart S Y T p j) v) :
    (∑ i ∈ Finset.range j, blkScore S Y T p i w) =
      ∑ i ∈ Finset.range j, blkScore S Y T p i v := by
  have h1 : blkStart S Y T p j w = blkStart S Y T p j v := congrArg Prod.fst h
  have h2 : hist (blkStart S Y T p j w) w = hist (blkStart S Y T p j v) v := congrArg Prod.snd h
  rw [← h1] at h2
  have ag := agreeTo_of_hist hd h2
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hij : i < j := Finset.mem_range.1 hi
  exact (blkScore_agree S Y T p ha hab
    (blkStart_mono S Y T p ha hab w (Nat.succ_le_of_lt hij)) ag).symm

/-- One tick of the frozen block record moves by at most `J`, when ordinary ticks inside `B_{ρ_J}`
do and the excursion ball lies in `B_{ρ_J}`. -/
theorem blkCfg_jump {J ρJ : ℝ} (hJ : 0 ≤ J) (hρ : S.rho ≤ ρJ)
    (stepIn : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j + 1)) ≤ J)
    {w : Ω} {t : ℕ} (ht : t < T w) (hloc : ‖Y w t‖ ≤ S.rho) :
    ∀ j, j < (blkCfg S Y T p w t).e →
      dist ((blkCfg S Y T p w t).Y j) ((blkCfg S Y T p w t).Y (j + 1)) ≤ J := by
  intro j hj
  rcases Nat.lt_or_ge j t with h | h
  · have h1 : j + 1 ≤ t := h
    rw [blkCfg_Y_of_ge S Y T p w h.le, blkCfg_Y_of_ge S Y T p w h1, dist_self]
    exact hJ
  · have h1 : t ≤ j + 1 := by omega
    rw [blkCfg_Y_of_le S Y T p w h, blkCfg_Y_of_le S Y T p w h1]
    have hje : j < exitAfter S Y T w t := hj
    have hjT : j < T w := lt_of_lt_of_le hje (exitAfter_le S Y T ht)
    have hn : ‖Y w j‖ ≤ S.rho := by
      rcases h.eq_or_lt with e | e
      · rw [← e]
        exact hloc
      · exact norm_le_before S Y T e hje
    exact stepIn w j hjT (hn.trans hρ)

/-- **`|score| ≤ 2`.** -/
theorem blkScore_size (hb : 0 < S.D * S.r) (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2)
    (hξ : 0 ≤ S.ξ) {J ρJ : ℝ} (hJ : 0 ≤ J) (hLr : 0 ≤ S.L * (S.r : ℝ)) (hρ : S.rho ≤ ρJ)
    (stepIn : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j + 1)) ≤ J)
    (hD : 4 * (J + skipB (S.L * (S.r : ℝ)) J S.centres.card) ≤ S.D * S.r) (j : ℕ) (w : Ω) :
    |blkScore S Y T p j w| ≤ 2 := by
  unfold blkScore
  by_cases live : blkStart S Y T p j w < T w
  · rw [if_pos live]
    exact blockScore_abs_le (blkCfg S Y T p w (blkStart S Y T p j w)) hb ha hab S.centres
      (S.L * (S.r : ℝ)) J hLr hJ (fun _ hx => hx)
      (blkCfg_jump S Y T p hJ hρ stepIn live (blkStart_loc S Y T p ha hab hξ live).2) hD _
  · rw [if_neg live]
    simp

end Observable

end ORRW.Theorem11.Coupling
