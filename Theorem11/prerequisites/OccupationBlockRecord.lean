import OccupationEstimates
import Mathlib.Data.Nat.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# the excursion and running-block record of Lemma "log"

Manuscript: `ORRW.tex`, proof of Lemma "log" (blocks).  "Start a block at the excursion start `x`,
take `m = ⌊a₀ρ_x²⌋` ... and run for `m` ticks or until displacement `ρ_x/4` is reached, `U_5` is
hit or the excursion ends.  If the endpoint is in `U_L`, skip until outside it or until the
excursion ends.  The displacement during the skip is at most `C(J_*+1)(Lr+J)` by following the
component of overlapping or step-adjacent balls.  The skip adds no counted mass."

## Construction
`Cfg` bundles the trace `Y`, the sets `U5 ⊆ UL`, the pole `z`, the parameters `b = Dr`, `a = a₀`, and
the excursion end `e`.  For a block start `t < e`:
* `stopTime t` is the least `j > t` with `j = t + m(Y t)`, or `j = e`, or `Y j ∈ U5`, or
  `dist (Y t) (Y j) ≥ ρ_{Y t}/4` (here `m x = ⌊a(b² + |x - z|²)⌋`, `ρ_x² = b² + |x-z|²`);
* `resumeTime t` is the least `j ≥ stopTime t` with `j = e` or `Y j ∉ UL` (the skip);
* `startT (k+1) = nextT (startT k)`, `startT 0 = s`, and `cnt` is the first `k` with `startT k = e`.

The stop, the resumption and the successive starts are determined by the path positions and
terminal signals observed through their respective ticks (`stopTime_congr`, `resumeTime_congr`,
and `startT_congr`).

## Exported theorems
* `exists_runningPieces`: for retained ticks `ticks ⊆ {j ∈ [s,e] : Y j ∉ UL}` there is a
  `RunningPieces Y ticks z b a` (the input structure of `OccupationEstimates.lemma35`) whose parts are
  the running intervals `[startT i, stopTime (startT i))`, whose centres are the block starts, and
  whose `last` is `{e}`; the final tick `e` lies in no running part.
* `skip_not_retained`: the skipped ticks `[stopTime (startT i), startT (i+1))` lie in `UL` and so carry no
  retained tick (zero weighted occupation).
* `running_skip_account`: the running and skipped intervals tile `[s, e)`.
* `skip_diam`: if the skipped ticks lie in a union of `|H|` balls of radius `Lr` and consecutive
  positions are within `J`, any two skipped positions are within `2Lr + (|H|-1)(2Lr+J)`, by the
  walk-diameter lemma `walk_diam`. The resumption tick itself costs at most one additional
  jump of size `J` (`record_skip_endpoint`).

## Hypotheses (not proved here)
`1 ≤ a b²` (so each block advances), `0 ≤ a`, `0 < b`, the jump bound `J`, and `U5 ⊆ UL`.  The
conditional drift of `log ρ` at block starts and the Brownian comparison are separate inputs of the
consumers (`trialSumTail`, `lemma35`).
-/

open Finset
open scoped Classical

namespace ORRW.Theorem11.Occupation

section Record

variable {E : Type*} [PseudoMetricSpace E]

/-- Data of one excursion record. -/
structure Cfg (E : Type*) [PseudoMetricSpace E] where
  Y : ℕ → E
  U5 : Set E
  UL : Set E
  z : E
  b : ℝ
  a : ℝ
  e : ℕ

variable (c : Cfg E)

/-- `ρ_x² = b² + |x-z|²`. -/
noncomputable def Cfg.rho2 (x : E) : ℝ := c.b ^ 2 + dist x c.z ^ 2

/-- The running length `m(x) = ⌊a ρ_x²⌋`. -/
noncomputable def Cfg.runLen (x : E) : ℕ := ⌊c.a * c.rho2 x⌋₊

/-- Stopping candidates for a block started at `t`. -/
def Cfg.stopSet (t : ℕ) : Set ℕ :=
  {j | t < j ∧ (j = t + c.runLen (c.Y t) ∨ j = c.e ∨ c.Y j ∈ c.U5 ∨
    Real.sqrt (c.rho2 (c.Y t)) / 4 ≤ dist (c.Y t) (c.Y j))}

/-- The end of the running part of the block started at `t`. -/
noncomputable def Cfg.stopTime (t : ℕ) : ℕ := sInf (c.stopSet t)

/-- Candidates for the end of the skip after a running part ended at `u`. -/
def Cfg.resumeSet (u : ℕ) : Set ℕ := {j | u ≤ j ∧ (j = c.e ∨ c.Y j ∉ c.UL)}

/-- The tick at which the next block starts. -/
noncomputable def Cfg.resumeTime (u : ℕ) : ℕ := sInf (c.resumeSet u)

/-- Next block start. -/
noncomputable def Cfg.nextT (t : ℕ) : ℕ := if t < c.e then c.resumeTime (c.stopTime t) else c.e

/-- The `k`-th block start. -/
noncomputable def Cfg.startT (s : ℕ) (k : ℕ) : ℕ := c.nextT^[k] s

theorem runLen_pos (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) (x : E) : 1 ≤ c.runLen x := by
  unfold Cfg.runLen
  rw [Nat.one_le_floor_iff]
  unfold Cfg.rho2
  nlinarith [sq_nonneg (dist x c.z), mul_nonneg ha (sq_nonneg (dist x c.z))]

theorem runLen_le (ha : 0 ≤ c.a) (x : E) : (c.runLen x : ℝ) ≤ c.a * c.rho2 x := by
  unfold Cfg.runLen
  exact Nat.floor_le (mul_nonneg ha (by unfold Cfg.rho2; positivity))

/-! ### Stopping and resuming -/

theorem stopSet_nonempty (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {t : ℕ} (ht : t < c.e) :
    (c.stopSet t).Nonempty := by
  have hm := runLen_pos c ha hab (c.Y t)
  refine ⟨min (t + c.runLen (c.Y t)) c.e, ?_, ?_⟩
  · have : t < t + c.runLen (c.Y t) := by omega
    exact lt_min this ht
  · rcases min_choice (t + c.runLen (c.Y t)) c.e with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem stopTime_mem (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {t : ℕ} (ht : t < c.e) :
    c.stopTime t ∈ c.stopSet t := Nat.sInf_mem (stopSet_nonempty c ha hab ht)

theorem lt_stopTime (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {t : ℕ} (ht : t < c.e) :
    t < c.stopTime t := (stopTime_mem c ha hab ht).1

theorem stopTime_le (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {t : ℕ} (ht : t < c.e) :
    c.stopTime t ≤ t + c.runLen (c.Y t) ∧ c.stopTime t ≤ c.e := by
  have hm := runLen_pos c ha hab (c.Y t)
  have hmem : min (t + c.runLen (c.Y t)) c.e ∈ c.stopSet t := by
    refine ⟨lt_min (by omega) ht, ?_⟩
    rcases min_choice (t + c.runLen (c.Y t)) c.e with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have h := Nat.sInf_le hmem
  exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩

/-- Before the stop, the position stays within `ρ_x/4` of the block start. -/
theorem displacement_before_stop {t j : ℕ} (hj1 : t ≤ j) (hj2 : j < c.stopTime t) :
    dist (c.Y t) (c.Y j) ≤ Real.sqrt (c.rho2 (c.Y t)) / 4 := by
  rcases hj1.eq_or_lt with h | h
  · rw [← h, dist_self]
    positivity
  · have hnot := Nat.not_mem_of_lt_sInf hj2
    unfold Cfg.stopSet at hnot
    by_contra hcon
    push_neg at hcon
    exact hnot ⟨h, Or.inr (Or.inr (Or.inr hcon.le))⟩

/-- **Adaptedness.**  The end of the running part is determined by the observed prefix: if `Y'`
agrees with `Y` up to and including `stopTime t`, the stopping time is the same. The excursion end is given by an observed terminal signal. -/
theorem stopTime_congr {t : ℕ} (hne : (c.stopSet t).Nonempty) (Y' : ℕ → E) (e' : ℕ)
    (hY : ∀ j, j ≤ c.stopTime t → c.Y j = Y' j)
    (hEnd : ∀ j, j ≤ c.stopTime t → (j = c.e ↔ j = e')) :
    ({ c with Y := Y', e := e' } : Cfg E).stopTime t = c.stopTime t := by
  have hu : c.stopTime t ∈ c.stopSet t := Nat.sInf_mem hne
  have htu : t < c.stopTime t := hu.1
  have key : ∀ j, t < j → j ≤ c.stopTime t →
      (j ∈ c.stopSet t ↔ j ∈ ({ c with Y := Y', e := e' } : Cfg E).stopSet t) := by
    intro j htj hju
    have h1 : c.Y t = Y' t := hY t (by omega)
    have h2 : c.Y j = Y' j := hY j hju
    simp only [Cfg.stopSet, Set.mem_setOf_eq, Cfg.runLen, Cfg.rho2, h1, h2, hEnd j hju]
  have hu' : c.stopTime t ∈ ({ c with Y := Y', e := e' } : Cfg E).stopSet t :=
    (key _ htu le_rfl).1 hu
  have hne' : (({ c with Y := Y', e := e' } : Cfg E).stopSet t).Nonempty := ⟨_, hu'⟩
  apply le_antisymm (Nat.sInf_le hu')
  by_contra hlt
  push_neg at hlt
  have hv : ({ c with Y := Y', e := e' } : Cfg E).stopTime t ∈ ({ c with Y := Y', e := e' } : Cfg E).stopSet t :=
    Nat.sInf_mem hne'
  have hvt : t < ({ c with Y := Y', e := e' } : Cfg E).stopTime t := hv.1
  have hvS : ({ c with Y := Y', e := e' } : Cfg E).stopTime t ∈ c.stopSet t :=
    (key _ hvt hlt.le).2 hv
  exact absurd (Nat.sInf_le hvS) (not_le.2 hlt)

/-! ### Resuming after a skip -/

theorem resumeTime_mem {u : ℕ} (hu : u ≤ c.e) : c.resumeTime u ∈ c.resumeSet u :=
  Nat.sInf_mem ⟨c.e, hu, Or.inl rfl⟩

theorem resumeTime_le {u : ℕ} (hu : u ≤ c.e) : c.resumeTime u ≤ c.e :=
  Nat.sInf_le ⟨hu, Or.inl rfl⟩

theorem ge_resumeTime {u : ℕ} (hu : u ≤ c.e) : u ≤ c.resumeTime u := (resumeTime_mem c hu).1

/-- Skipped ticks lie in `UL` (and are not the final tick). -/
theorem skip_mem_UL {u j : ℕ} (huj : u ≤ j) (hj : j < c.resumeTime u) :
    c.Y j ∈ c.UL ∧ j ≠ c.e := by
  have hnot := Nat.not_mem_of_lt_sInf hj
  unfold Cfg.resumeSet at hnot
  by_contra hcon
  apply hnot
  refine ⟨huj, ?_⟩
  by_cases hje : j = c.e
  · exact Or.inl hje
  · right
    intro hin
    exact hcon ⟨hin, hje⟩

/-- The end of a skip is determined by the positions and terminal signals observed through it. -/
theorem resumeTime_congr {u : ℕ} (hu : u ≤ c.e) (Y' : ℕ → E) (e' : ℕ)
    (hY : ∀ j, j ≤ c.resumeTime u → c.Y j = Y' j)
    (hEnd : ∀ j, j ≤ c.resumeTime u → (j = c.e ↔ j = e')) :
    ({ c with Y := Y', e := e' } : Cfg E).resumeTime u = c.resumeTime u := by
  let c' : Cfg E := { c with Y := Y', e := e' }
  change c'.resumeTime u = c.resumeTime u
  have key : ∀ j ≤ c.resumeTime u, j ∈ c.resumeSet u ↔ j ∈ c'.resumeSet u := by
    intro j hj
    simp only [Cfg.resumeSet, Set.mem_setOf_eq, c', hY j hj, hEnd j hj]
  have hm : c.resumeTime u ∈ c'.resumeSet u :=
    (key _ le_rfl).mp (resumeTime_mem c hu)
  have hle : c'.resumeTime u ≤ c.resumeTime u := Nat.sInf_le hm
  have hm' : c'.resumeTime u ∈ c'.resumeSet u := Nat.sInf_mem ⟨_, hm⟩
  exact le_antisymm hle (Nat.sInf_le ((key _ hle).mpr hm'))

/-! ### The sequence of block starts -/

theorem nextT_gt (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {t : ℕ} (ht : t < c.e) :
    t < c.nextT t := by
  unfold Cfg.nextT
  rw [if_pos ht]
  exact (lt_stopTime c ha hab ht).trans_le (ge_resumeTime c (stopTime_le c ha hab ht).2)

theorem nextT_le (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {t : ℕ} :
    c.nextT t ≤ c.e ∨ c.e < t := by
  by_cases h : t < c.e
  · left
    unfold Cfg.nextT
    rw [if_pos h]
    exact resumeTime_le c (stopTime_le c ha hab h).2
  · by_cases h' : t = c.e
    · left
      subst h'
      unfold Cfg.nextT
      simp
    · right
      omega

theorem startT_succ (s k : ℕ) : c.startT s (k + 1) = c.nextT (c.startT s k) := by
  unfold Cfg.startT
  exact Function.iterate_succ_apply' _ _ _

/-- Given the current start, the next start is determined by the prefix through that tick. -/
theorem nextT_congr (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {t : ℕ}
    (ht : t ≤ c.e) (Y' : ℕ → E) (e' : ℕ)
    (hY : ∀ j, j ≤ c.nextT t → c.Y j = Y' j)
    (hEnd : ∀ j, j ≤ c.nextT t → (j = c.e ↔ j = e')) :
    ({ c with Y := Y', e := e' } : Cfg E).nextT t = c.nextT t := by
  let c' : Cfg E := { c with Y := Y', e := e' }
  change c'.nextT t = c.nextT t
  rcases ht.eq_or_lt with heq | ht
  · have hn : c.nextT t = t := by simp [Cfg.nextT, heq]
    have h' : t = e' := (hEnd t hn.ge).mp heq
    rw [hn]
    simp [Cfg.nextT, c', h']
  · have hn : c.nextT t = c.resumeTime (c.stopTime t) := if_pos ht
    have hstop := stopTime_le c ha hab ht
    have hle : c.stopTime t ≤ c.nextT t := hn ▸ ge_resumeTime c hstop.2
    have he : t < e' := by
      by_contra hnlt
      have hh : e' ≤ t := le_of_not_gt hnlt
      have heq := (hEnd e' (hh.trans (nextT_gt c ha hab ht).le)).mpr rfl
      omega
    have hstop' : c'.stopTime t = c.stopTime t :=
      stopTime_congr c (stopSet_nonempty c ha hab ht) Y' e'
        (fun j hj => hY j (hj.trans hle)) (fun j hj => hEnd j (hj.trans hle))
    have hresume' : c'.resumeTime (c.stopTime t) = c.resumeTime (c.stopTime t) :=
      resumeTime_congr c hstop.2 Y' e' (fun j hj => hY j (hn ▸ hj))
        (fun j hj => hEnd j (hn ▸ hj))
    have hn' : c'.nextT t = c'.resumeTime (c'.stopTime t) := if_pos he
    rw [hn', hstop', hresume', hn]

theorem startT_zero (s : ℕ) : c.startT s 0 = s := rfl

theorem startT_le (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {s : ℕ} (hs : s ≤ c.e) :
    ∀ k, c.startT s k ≤ c.e := by
  intro k
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [startT_succ]
    rcases nextT_le c ha hab (t := c.startT s k) with h | h
    · exact h
    · omega

theorem startT_mono (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {s : ℕ} (hs : s ≤ c.e) (k : ℕ) :
    c.startT s k ≤ c.startT s (k + 1) := by
  rw [startT_succ]
  have hk := startT_le c ha hab hs k
  rcases hk.eq_or_lt with h | h
  · rw [h]
    unfold Cfg.nextT
    simp
  · exact (nextT_gt c ha hab h).le

/-- All starts in the excursion are observable, including when two excursions end at
different ticks. Agreement through the next start includes the terminal signals read so far. -/
theorem startT_congr (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {s : ℕ}
    (hs : s ≤ c.e) (Y' : ℕ → E) (e' : ℕ) (k : ℕ)
    (hY : ∀ j, j ≤ c.startT s k → c.Y j = Y' j)
    (hEnd : ∀ j, j ≤ c.startT s k → (j = c.e ↔ j = e')) :
    ({ c with Y := Y', e := e' } : Cfg E).startT s k = c.startT s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hle := startT_mono c ha hab hs k
    have hh := ih (fun j hj => hY j (hj.trans hle)) (fun j hj => hEnd j (hj.trans hle))
    rw [startT_succ, hh, startT_succ]
    rw [startT_succ] at hY hEnd
    exact nextT_congr c ha hab (startT_le c ha hab hs k) Y' e' hY hEnd

theorem exists_first_count (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {s : ℕ} (hs : s ≤ c.e) :
    ∃ N, c.startT s N = c.e ∧ ∀ k < N, c.startT s k ≠ c.e := by
  have hex : ∃ N, c.startT s N = c.e := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∀ k, c.startT s k < c.e := fun k =>
      lt_of_le_of_ne (startT_le c ha hab hs k) (hcon k)
    have hgrow : ∀ k, s + k ≤ c.startT s k := by
      intro k
      induction k with
      | zero => simp [startT_zero]
      | succ k ih =>
        rw [startT_succ]
        have := nextT_gt c ha hab (hlt k)
        omega
    have h1 := hgrow (c.e + 1)
    have h2 := hlt (c.e + 1)
    omega
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩

/-- Every tick `s ≤ j < e` lies in a block `[startT i, startT (i+1))`. -/
theorem exists_block {s N : ℕ} (hN : c.startT s N = c.e)
    {j : ℕ} (hsj : s ≤ j) (hje : j < c.e) :
    ∃ i < N, c.startT s i ≤ j ∧ j < c.startT s (i + 1) := by
  have hex : ∃ k, j < c.startT s k := ⟨N, by rw [hN]; exact hje⟩
  obtain ⟨k, hk, hkmin, hkN⟩ : ∃ k, j < c.startT s k ∧ (∀ k' < k, ¬ j < c.startT s k') ∧ k ≤ N :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k' hk' => Nat.find_min hex hk',
      Nat.find_min' hex (by rw [hN]; exact hje)⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [startT_zero] at hk
    omega
  refine ⟨k - 1, by omega, not_lt.1 (hkmin (k - 1) (by omega)), ?_⟩
  have e1 : k - 1 + 1 = k := by omega
  rw [e1]
  exact hk

/-! ### The record -/

theorem startT_succ_of_lt {s i : ℕ} (hi : c.startT s i < c.e) :
    c.startT s (i + 1) = c.resumeTime (c.stopTime (c.startT s i)) := by
  rw [startT_succ]
  unfold Cfg.nextT
  rw [if_pos hi]

/-- **The running and skipped intervals account for the record.**  The block `i` splits as
`[startT i, startT (i+1)) = [startT i, stop) ∪ [stop, startT (i+1))` with `stop = stopTime (startT i)`. -/
theorem running_skip_account (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {s i : ℕ}
    (hi : c.startT s i < c.e) :
    Finset.Ico (c.startT s i) (c.startT s (i + 1)) =
      Finset.Ico (c.startT s i) (c.stopTime (c.startT s i)) ∪
        Finset.Ico (c.stopTime (c.startT s i)) (c.startT s (i + 1)) := by
  have h1 := (lt_stopTime c ha hab hi).le
  have h2 : c.stopTime (c.startT s i) ≤ c.startT s (i + 1) := by
    rw [startT_succ_of_lt c hi]
    exact ge_resumeTime c (stopTime_le c ha hab hi).2
  exact (Finset.Ico_union_Ico_eq_Ico h1 h2).symm

/-- **Skipped ticks add zero.**  No retained tick (one with `Y j ∉ UL`) lies in a skip interval. -/
theorem skip_not_retained {s i : ℕ} (hi : c.startT s i < c.e) {j : ℕ}
    (hj1 : c.stopTime (c.startT s i) ≤ j) (hj2 : j < c.startT s (i + 1)) :
    c.Y j ∈ c.UL ∧ j ≠ c.e := by
  rw [startT_succ_of_lt c hi] at hj2
  exact skip_mem_UL c hj1 hj2

/-- **The record as `RunningPieces`.**  For retained ticks `ticks ⊆ {j ∈ [s,e] : Y j ∉ UL}` the
running intervals of the blocks, with centres at the block starts and `last = {e}`, form a
`RunningPieces` (the input of `lemma35`).  The final tick `e` lies in no running part, so it is
counted at most once, through `last`. -/
theorem exists_runningPieces (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2) {s : ℕ} (hs : s ≤ c.e)
    (ticks : Finset ℕ) (hticks : ∀ j ∈ ticks, s ≤ j ∧ j ≤ c.e ∧ c.Y j ∉ c.UL) :
    ∃ N, c.startT s N = c.e ∧ ∃ rp : RunningPieces c.Y ticks c.z c.b c.a,
      rp.count = N ∧ rp.last = {c.e} ∧
      (∀ i < N, rp.part i = Finset.Ico (c.startT s i) (c.stopTime (c.startT s i))) ∧
      (∀ i < N, rp.centre i = c.Y (c.startT s i)) ∧
      (∀ i < N, c.e ∉ rp.part i) := by
  obtain ⟨N, hN, hmin⟩ := exists_first_count c ha hab hs
  have hlt : ∀ i < N, c.startT s i < c.e := fun i hi =>
    lt_of_le_of_ne (startT_le c ha hab hs i) (hmin i hi)
  have hdur : ∀ i < N, (((Finset.Ico (c.startT s i) (c.stopTime (c.startT s i))).card : ℕ) : ℝ) ≤
      c.a * (c.b ^ 2 + dist (c.Y (c.startT s i)) c.z ^ 2) := by
    intro i hi
    have hb := (stopTime_le c ha hab (hlt i hi)).1
    have hcard : (Finset.Ico (c.startT s i) (c.stopTime (c.startT s i))).card ≤
        c.runLen (c.Y (c.startT s i)) := by
      rw [Nat.card_Ico]
      omega
    calc (((Finset.Ico (c.startT s i) (c.stopTime (c.startT s i))).card : ℕ) : ℝ)
        ≤ (c.runLen (c.Y (c.startT s i)) : ℝ) := Nat.cast_le.2 hcard
      _ ≤ c.a * c.rho2 (c.Y (c.startT s i)) := runLen_le c ha _
      _ = c.a * (c.b ^ 2 + dist (c.Y (c.startT s i)) c.z ^ 2) := rfl
  have hdisp : ∀ i < N, ∀ j ∈ Finset.Ico (c.startT s i) (c.stopTime (c.startT s i)),
      dist (c.Y (c.startT s i)) (c.Y j) ≤
        Real.sqrt (c.b ^ 2 + dist (c.Y (c.startT s i)) c.z ^ 2) / 4 := by
    intro i _ j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    exact displacement_before_stop c hj1 hj2
  have hcover : ticks ⊆ ({c.e} : Finset ℕ) ∪ (Finset.range N).biUnion
      (fun i => Finset.Ico (c.startT s i) (c.stopTime (c.startT s i))) := by
    intro j hj
    obtain ⟨hsj, hje, hjUL⟩ := hticks j hj
    rcases hje.eq_or_lt with h | h
    · exact Finset.mem_union_left _ (by rw [h]; exact Finset.mem_singleton_self _)
    · obtain ⟨i, hi, hi1, hi2⟩ := exists_block c hN hsj h
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, ?_⟩)
      rw [Finset.mem_Ico]
      refine ⟨hi1, ?_⟩
      by_contra hnot
      push_neg at hnot
      exact hjUL (skip_not_retained c (hlt i hi) hnot hi2).1
  refine ⟨N, hN, ⟨N, fun i => Finset.Ico (c.startT s i) (c.stopTime (c.startT s i)),
    fun i => c.Y (c.startT s i), {c.e}, by simp, hcover, hdur, hdisp⟩, rfl, rfl,
    fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro i hi hmem
  have h1 := Finset.mem_Ico.1 hmem
  have h2 := (stopTime_le c ha hab (hlt i hi)).2
  omega

/-! ### Displacement during a skip: the component of enlarged balls -/

/-- **Walk diameter.**  A sequence `c` whose consecutive terms are within `r0` visits a set of
`n` distinct points of diameter at most `(n-1) r0`. -/
theorem walk_diam (cen : ℕ → E) {r0 : ℝ} (hr0 : 0 ≤ r0) (p q : ℕ)
    (hstep : ∀ j, p ≤ j → j + 1 < q → dist (cen j) (cen (j + 1)) ≤ r0) :
    ∀ k, p ≤ k → k < q → ∀ x ∈ (Finset.Icc p k).image cen, ∀ y ∈ (Finset.Icc p k).image cen,
      dist x y ≤ ((((Finset.Icc p k).image cen).card : ℝ) - 1) * r0 := by
  intro k hpk
  induction k, hpk using Nat.le_induction with
  | base =>
    intro _ x hx y hy
    rw [Finset.Icc_self, Finset.image_singleton, Finset.mem_singleton] at hx hy
    subst hx
    subst hy
    simp
  | succ k hk ih =>
    intro hkq x hx y hy
    have ih' := ih (by omega)
    have hV : (Finset.Icc p (k + 1)).image cen =
        insert (cen (k + 1)) ((Finset.Icc p k).image cen) := by
      rw [← Nat.Icc_insert_succ_right (show p ≤ k + 1 by omega), Finset.image_insert]
    have hckmem : cen k ∈ (Finset.Icc p k).image cen :=
      Finset.mem_image_of_mem cen (Finset.mem_Icc.2 ⟨hk, le_rfl⟩)
    have hcardpos : (1 : ℝ) ≤ (((Finset.Icc p k).image cen).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨_, hckmem⟩
    have hnew : ∀ v ∈ (Finset.Icc p k).image cen,
        dist (cen (k + 1)) v ≤ (((Finset.Icc p k).image cen).card : ℝ) * r0 := by
      intro v hv
      have h1 : dist (cen (k + 1)) (cen k) ≤ r0 := by
        rw [dist_comm]
        exact hstep k hk hkq
      have h2 := ih' (cen k) hckmem v hv
      calc dist (cen (k + 1)) v ≤ dist (cen (k + 1)) (cen k) + dist (cen k) v :=
            dist_triangle _ _ _
        _ ≤ r0 + ((((Finset.Icc p k).image cen).card : ℝ) - 1) * r0 := add_le_add h1 h2
        _ = (((Finset.Icc p k).image cen).card : ℝ) * r0 := by ring
    by_cases hmem : cen (k + 1) ∈ (Finset.Icc p k).image cen
    · rw [hV, Finset.insert_eq_of_mem hmem] at hx hy ⊢
      exact ih' x hx y hy
    · rw [hV] at hx hy ⊢
      rw [Finset.card_insert_of_not_mem hmem]
      push_cast
      have hmono : (((Finset.Icc p k).image cen).card : ℝ) * r0 =
          ((((Finset.Icc p k).image cen).card : ℝ) + 1 - 1) * r0 := by ring
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · rcases Finset.mem_insert.1 hy with rfl | hy'
        · rw [dist_self]
          have := mul_nonneg (by linarith : (0 : ℝ) ≤ (((Finset.Icc p k).image cen).card : ℝ)) hr0
          linarith
        · exact (hnew y hy').trans hmono.le
      · rcases Finset.mem_insert.1 hy with rfl | hy'
        · rw [dist_comm]
          exact (hnew x hx').trans hmono.le
        · have h := ih' x hx' y hy'
          have : ((((Finset.Icc p k).image cen).card : ℝ) - 1) * r0 ≤
              ((((Finset.Icc p k).image cen).card : ℝ) + 1 - 1) * r0 :=
            mul_le_mul_of_nonneg_right (by linarith) hr0
          linarith

/-- **Skip displacement.**  If the positions `Y j`, `p ≤ j < q`, lie in balls of radius `Lr` around
points of `H` and consecutive positions are within `J`, any two of them are within
`2 Lr + (|H| - 1)(2 Lr + J)`. -/
theorem skip_diam [Nonempty E] (Y : ℕ → E) (H : Finset E) (Lr J : ℝ) (hLr : 0 ≤ Lr)
    (hJ : 0 ≤ J) (p q : ℕ)
    (hin : ∀ j, p ≤ j → j < q → ∃ h ∈ H, dist (Y j) h ≤ Lr)
    (hjump : ∀ j, p ≤ j → j + 1 < q → dist (Y j) (Y (j + 1)) ≤ J) :
    ∀ j j', p ≤ j → j < q → p ≤ j' → j' < q →
      dist (Y j) (Y j') ≤ 2 * Lr + ((H.card : ℝ) - 1) * (2 * Lr + J) := by
  choose! cen hcenH hcend using hin
  have hr0 : 0 ≤ 2 * Lr + J := by linarith
  have hstep : ∀ j, p ≤ j → j + 1 < q → dist (cen j) (cen (j + 1)) ≤ 2 * Lr + J := by
    intro j hj hj1
    have h1 := hcend j hj (by omega)
    have h2 := hcend (j + 1) (by omega) hj1
    have h3 := hjump j hj hj1
    calc dist (cen j) (cen (j + 1))
        ≤ dist (cen j) (Y j) + dist (Y j) (Y (j + 1)) + dist (Y (j + 1)) (cen (j + 1)) :=
          dist_triangle4 _ _ _ _
      _ ≤ 2 * Lr + J := by rw [dist_comm (cen j) (Y j)]; linarith
  intro j j' hj hjq hj' hj'q
  have hmax : max j j' < q := max_lt hjq hj'q
  have hW := walk_diam cen hr0 p q hstep (max j j') (le_max_of_le_left hj) hmax
  have hjmem : cen j ∈ (Finset.Icc p (max j j')).image cen :=
    Finset.mem_image_of_mem cen (Finset.mem_Icc.2 ⟨hj, le_max_left _ _⟩)
  have hj'mem : cen j' ∈ (Finset.Icc p (max j j')).image cen :=
    Finset.mem_image_of_mem cen (Finset.mem_Icc.2 ⟨hj', le_max_right _ _⟩)
  have hd := hW (cen j) hjmem (cen j') hj'mem
  have hsubH : (Finset.Icc p (max j j')).image cen ⊆ H := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    exact hcenH i hi1 (lt_of_le_of_lt hi2 hmax)
  have hcard : (((Finset.Icc p (max j j')).image cen).card : ℝ) ≤ (H.card : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card hsubH)
  have hd2 : ((((Finset.Icc p (max j j')).image cen).card : ℝ) - 1) * (2 * Lr + J) ≤
      ((H.card : ℝ) - 1) * (2 * Lr + J) :=
    mul_le_mul_of_nonneg_right (by linarith) hr0
  have h1 := hcend j hj hjq
  have h2 := hcend j' hj' hj'q
  calc dist (Y j) (Y j') ≤ dist (Y j) (cen j) + dist (cen j) (cen j') + dist (cen j') (Y j') :=
        dist_triangle4 _ _ _ _
    _ ≤ 2 * Lr + ((H.card : ℝ) - 1) * (2 * Lr + J) := by
        rw [dist_comm (cen j') (Y j')]
        linarith

/-- **Skip displacement for the record.**  The skipped positions of block `i` all lie in `UL`; if
`UL` is covered by `|H|` balls of radius `Lr` and the trace has jumps at most `J` before `e`, any two
skipped positions are within `2 Lr + (|H|-1)(2 Lr + J)`. -/
theorem record_skip_diam [Nonempty E] (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2)
    (H : Finset E) (Lr J : ℝ) (hLr : 0 ≤ Lr) (hJ : 0 ≤ J)
    (hUL : ∀ x ∈ c.UL, ∃ h ∈ H, dist x h ≤ Lr)
    (hjump : ∀ j, j < c.e → dist (c.Y j) (c.Y (j + 1)) ≤ J) {s i : ℕ}
    (hi : c.startT s i < c.e) :
    ∀ j j', c.stopTime (c.startT s i) ≤ j → j < c.startT s (i + 1) →
      c.stopTime (c.startT s i) ≤ j' → j' < c.startT s (i + 1) →
      dist (c.Y j) (c.Y j') ≤ 2 * Lr + ((H.card : ℝ) - 1) * (2 * Lr + J) := by
  intro j j' hj hjq hj' hj'q
  have hresume : c.startT s (i + 1) ≤ c.e := by
    rw [startT_succ_of_lt c hi]
    exact resumeTime_le c (stopTime_le c ha hab hi).2
  exact skip_diam c.Y H Lr J hLr hJ (c.stopTime (c.startT s i)) (c.startT s (i + 1))
    (fun k hk1 hk2 => hUL _ (skip_not_retained c hi hk1 hk2).1)
    (fun k _ hk2 => hjump k (by omega)) j j' hj hjq hj' hj'q

/-- Displacement through the resumption tick, including the final step out of the holes. -/
theorem record_skip_endpoint [Nonempty E] (ha : 0 ≤ c.a) (hab : 1 ≤ c.a * c.b ^ 2)
    (H : Finset E) (Lr J : ℝ) (hLr : 0 ≤ Lr) (hJ : 0 ≤ J)
    (hUL : ∀ x ∈ c.UL, ∃ h ∈ H, dist x h ≤ Lr)
    (hjump : ∀ j, j < c.e → dist (c.Y j) (c.Y (j + 1)) ≤ J) {s i : ℕ}
    (hi : c.startT s i < c.e)
    (hskip : c.stopTime (c.startT s i) < c.startT s (i + 1)) :
    dist (c.Y (c.stopTime (c.startT s i))) (c.Y (c.startT s (i + 1))) ≤
      2 * Lr + ((H.card : ℝ) - 1) * (2 * Lr + J) + J := by
  let u := c.stopTime (c.startT s i)
  let v := c.startT s (i + 1)
  have hv : v ≤ c.e := by
    rw [show v = c.startT s (i + 1) from rfl, startT_succ_of_lt c hi]
    exact resumeTime_le c (stopTime_le c ha hab hi).2
  have huv : u < v := hskip
  have hlast := record_skip_diam c ha hab H Lr J hLr hJ hUL hjump hi
    u (v - 1) le_rfl hskip (show u ≤ v - 1 by omega) (show v - 1 < v by omega)
  have hstep := hjump (v - 1) (by omega)
  rw [show v - 1 + 1 = v by omega] at hstep
  exact (dist_triangle (c.Y u) (c.Y (v - 1)) (c.Y v)).trans (add_le_add hlast hstep)

end Record

end ORRW.Theorem11.Occupation

#print axioms ORRW.Theorem11.Occupation.exists_runningPieces
#print axioms ORRW.Theorem11.Occupation.running_skip_account
#print axioms ORRW.Theorem11.Occupation.skip_not_retained
#print axioms ORRW.Theorem11.Occupation.stopTime_congr
#print axioms ORRW.Theorem11.Occupation.walk_diam
#print axioms ORRW.Theorem11.Occupation.skip_diam
#print axioms ORRW.Theorem11.Occupation.record_skip_diam
#print axioms ORRW.Theorem11.Occupation.resumeTime_congr
#print axioms ORRW.Theorem11.Occupation.startT_congr
#print axioms ORRW.Theorem11.Occupation.record_skip_endpoint
