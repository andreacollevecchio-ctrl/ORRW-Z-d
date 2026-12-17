import ChildControllerConditioning
import InfiniteControllerWindows

/-!
# The concrete `D(b)` failure event on a finite record (Task 60)

Manuscript: `ORRW.tex`, "Control of the trace at re-entry".

## Conventions
A *record* is the list `rec : List (St G I)` of the states of ticks `0, …, L-1`, one entry per tick (holds
included, so a hold is a visit).  The prefix `rec.take k` is the record of the first `k` ticks.

* `pot A x = ∑_{y ∈ A} (1 + |y-x|)^{-2}` over a finite set `A` of distinct cell coordinates.
* `cellsThrough rec j`: the *set* of cell coordinates recorded through tick `j`, so a repeated cell is counted
  once in the potential, whereas the cap `cpConc` counts entries of `rec`, so a hold counts as a visit.
* `Relaxed C rec j`: `V(A_j ∩ B(Y_j, ρ b), Y_j) ≤ K log b`, with `b = C.S.R`.  It reads `rec.take (j+1)` only
  (`relaxed_take`).
* A window `[s, s+h)` is *completed* in `rec` when `s + h ≤ rec.length`; its final tested tick is `s+h-1` and
  it lies in the prefix of length `s + h`.
* `cpConc C xs`: the cap `M_b` has been reached on a tick of `xs` (`M ≤` number of entries in `B(u,b)`).
  The cap *tick* is the first `t` with `cpConc (take (t+1))`; the manuscript's window "ends strictly before
  the cap" iff `s+h-1 < t` iff `s + h ≤ t` iff **`¬ cpConc (rec.take (s+h))`** (`le_capTick_iff`,
  `window_end_lt_cap_iff`).  This is exactly why `BeforeCapFail` asks `∀ i ≤ k, ¬ cp (take i)` with the
  endpoint `i = k` included.
* `ordFail`: some completed window starting in `B(u,b)` has relaxed fraction `< p`.
  `fastFail`: **there is no single list** of at most `k₁` lattice centres whose balls of radius
  `C.S.ρ` (= `r_b^d`) cover the starts of *all* completed failing fast windows (`fastFail_iff`: for every
  list some failing window starts outside it).  This quantifier order is the manuscript's.
* `flConc = ordFail ∨ fastFail`, `cpConc` as above.

## Results
* `relaxed_take`, `failsAt_take`, `startIn_take`: prefix consistency.
* `le_capTick_iff`: `n ≤ capTick ↔ ¬ cpConc (take n)` for `n ≤ L` (needs `1 ≤ M`).
* `beforeCapFail_iff_horizonFail` (**the identification**): for `1 ≤ C.M`,
  `BeforeCapFail (flConc C) (cpConc C) rec ↔ horizonFail C.S (recW C rec) rec.length ()`, the finite-horizon
  event of `InfiniteControllerWindows` (`failBy` at `min cap L`).
* Edge cases: `flConc_nil`, `beforeCapFail_nil` (empty record), `not_ordFail_of_short` and `unfinished_window`
  (an unfinished last window is not counted), `cap_on_final_tick` (a window whose final tick is the cap tick is
  not before the cap, while one ending the tick before is).
* `restricted_child_failure_concrete` (**export**): the bound of `restricted_child_failure_before_cap` for the
  concrete tests, stated for the event `horizonFail` on the restricted record.

## Remaining hypotheses
`1 ≤ C.M`; all the hypotheses of `restricted_child_failure_before_cap` (the deterministic bound `hq` for the
policies of the test `(flConc ∧ ¬ cpConc, cpConc)`, `PcLvl`, countability of `St G I` and `Rows I L`, `H ≤ n`,
`Streams` fields).  No new probability estimate; `flConc`, `cpConc` are predicates on a countable list space,
so no measurability beyond those of Task 41 is needed.  The ball `B(x,r)` is the open ball
(as in `InfiniteControllerWindows`).
-/

open Metric Set Finset
open scoped Classical ENNReal BigOperators

namespace ORRW.ControllerWindowPredicates

open ORRW.ChildRestriction ORRW.InfiniteControllerWindows ORRW.Theorem11.ProposalArrays

/-- Parameters of the concrete tests: the data `S` of `D(b)` (centre `u`, `R = b`, exceptional radius,
`k₁`, `p`, `h`, `h'`, lattice), the relaxation radius factor `rho` (`ρ`), the constant `K`, and the cap `M`. -/
structure Conc (G : Type*) [NormedAddCommGroup G] where
  S : Tests G
  rho : ℝ
  K : ℝ
  M : ℕ

variable {G I : Type*} [NormedAddCommGroup G]

/-! ## 1. The potential and relaxed ticks -/

/-- `V(A, x) = ∑_{y ∈ A} (1 + |y - x|)^{-2}`. -/
noncomputable def pot (A : Finset G) (x : G) : ℝ := ∑ y ∈ A, ((1 + dist y x) ^ 2)⁻¹

/-- The set of distinct cell coordinates recorded through tick `j`. -/
noncomputable def cellsThrough (rec : List (St G I)) (j : ℕ) : Finset G :=
  ((rec.take (j + 1)).map Prod.fst).toFinset

/-- Tick `j` is relaxed at scale `b = C.S.R`: `V(A_j ∩ B(Y_j, ρ b), Y_j) ≤ K log b`. -/
def Relaxed (C : Conc G) (rec : List (St G I)) (j : ℕ) : Prop :=
  ∃ z, rec[j]? = some z ∧
    pot ((cellsThrough rec j).filter (fun y => y ∈ ball z.1 (C.rho * C.S.R))) z.1 ≤
      C.K * Real.log C.S.R

/-- The window `[s, s+h)` has relaxed fraction below `p` (same expression as `WRec.Fails`). -/
def FailsAt (C : Conc G) (rec : List (St G I)) (p : ℝ) (s h : ℕ) : Prop :=
  ∑ i ∈ Finset.Ico s (s + h), (if Relaxed C rec i then (1 : ℝ) else 0) < p * h

/-- The window starts in `B(u, b)`. -/
def StartIn (C : Conc G) (rec : List (St G I)) (s : ℕ) : Prop :=
  ∃ z, rec[s]? = some z ∧ z.1 ∈ ball C.S.u C.S.R

/-- The start of the window lies in a ball of radius `C.S.ρ` about a centre of `L`. -/
def Covered (C : Conc G) (rec : List (St G I)) (L : Finset G) (s : ℕ) : Prop :=
  ∃ z, rec[s]? = some z ∧ ∃ x ∈ L, z.1 ∈ ball x C.S.ρ

/-- Ordinary test failure: a completed window of length `h` starting in `B(u,b)` fails. -/
def ordFail (C : Conc G) (rec : List (St G I)) : Prop :=
  ∃ s, s + C.S.h ≤ rec.length ∧ StartIn C rec s ∧ FailsAt C rec C.S.p s C.S.h

/-- A completed failing fast window. -/
def FailStart (C : Conc G) (rec : List (St G I)) (s : ℕ) : Prop :=
  s + C.S.h' ≤ rec.length ∧ StartIn C rec s ∧ FailsAt C rec C.S.p s C.S.h'

/-- Fast test failure: **one** admissible list of at most `k₁` lattice centres cannot cover the starts of all
completed failing fast windows. -/
def fastFail (C : Conc G) (rec : List (St G I)) : Prop :=
  ¬ ∃ L : Finset G, (↑L : Set G) ⊆ C.S.lat ∧ L.card ≤ C.S.k₁ ∧
    ∀ s, FailStart C rec s → Covered C rec L s

/-- The failure predicate `fl`. -/
def flConc (C : Conc G) (rec : List (St G I)) : Prop := ordFail C rec ∨ fastFail C rec

/-- The cap predicate `cp`: `M_b` visits to `B(u,b)` (every tick counts, holds included). -/
def cpConc (C : Conc G) (rec : List (St G I)) : Prop :=
  C.M ≤ (rec.filter (fun z => z.1 ∈ ball C.S.u C.S.R)).length

theorem fastFail_iff (C : Conc G) (rec : List (St G I)) :
    fastFail C rec ↔ ∀ L : Finset G, (↑L : Set G) ⊆ C.S.lat → L.card ≤ C.S.k₁ →
      ∃ s, FailStart C rec s ∧ ¬ Covered C rec L s := by
  unfold fastFail
  constructor
  · intro h L hL hk
    by_contra hno
    apply h
    refine ⟨L, hL, hk, fun s hs => ?_⟩
    by_contra hc
    exact hno ⟨s, hs, hc⟩
  · rintro h ⟨L, hL, hk, hcov⟩
    obtain ⟨s, hs, hnc⟩ := h L hL hk
    exact hnc (hcov s hs)

/-! ## 2. Prefix consistency -/

section Prefix

variable (C : Conc G) (rec : List (St G I))

omit [NormedAddCommGroup G] in
theorem cellsThrough_take {k j : ℕ} (hj : j < k) :
    cellsThrough (rec.take k) j = cellsThrough rec j := by
  unfold cellsThrough
  have hm : min (j + 1) k = j + 1 := by omega
  rw [List.take_take, hm]

theorem relaxed_take {k i : ℕ} (hi : i < k) : Relaxed C (rec.take k) i ↔ Relaxed C rec i := by
  unfold Relaxed
  rw [List.getElem?_take_of_lt hi, cellsThrough_take rec hi]

theorem startIn_take {k s : ℕ} (hs : s < k) : StartIn C (rec.take k) s ↔ StartIn C rec s := by
  unfold StartIn
  rw [List.getElem?_take_of_lt hs]

theorem covered_take {k s : ℕ} (L : Finset G) (hs : s < k) :
    Covered C (rec.take k) L s ↔ Covered C rec L s := by
  unfold Covered
  rw [List.getElem?_take_of_lt hs]

theorem failsAt_pos {p : ℝ} {s h : ℕ} (hf : FailsAt C rec p s h) : 0 < h := by
  by_contra h0
  have : h = 0 := Nat.eq_zero_of_not_pos h0
  subst this
  simp [FailsAt] at hf

theorem failsAt_take {k s h : ℕ} (p : ℝ) (hk : s + h ≤ k) :
    FailsAt C (rec.take k) p s h ↔ FailsAt C rec p s h := by
  unfold FailsAt
  have e : ∑ i ∈ Finset.Ico s (s + h), (if Relaxed C (rec.take k) i then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.Ico s (s + h), (if Relaxed C rec i then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hik : i < k := lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 hk
    have := relaxed_take C rec hik
    by_cases hr : Relaxed C rec i
    · rw [if_pos hr, if_pos (this.2 hr)]
    · rw [if_neg hr, if_neg (fun h' => hr (this.1 h'))]
  rw [e]

end Prefix

/-! ## 3. The cap tick and the end of windows -/

section Cap

variable (C : Conc G) (rec : List (St G I))

/-- The cap is monotone along prefixes. -/
theorem cpConc_mono {m n : ℕ} (hmn : m ≤ n) (h : cpConc C (rec.take m)) : cpConc C (rec.take n) := by
  unfold cpConc at *
  have e : rec.take m = (rec.take n).take m := by
    rw [List.take_take]
    congr 1
    omega
  have h2 : rec.take n = (rec.take n).take m ++ (rec.take n).drop m := (List.take_append_drop m _).symm
  have h3 := congrArg (fun l => (l.filter (fun z : St G I => z.1 ∈ ball C.S.u C.S.R)).length) h2
  simp only [List.filter_append, List.length_append] at h3
  rw [e] at h
  omega

/-- The first tick `t < length` at which the cap has been reached on the prefix `take (t+1)`; `⊤` if none. -/
noncomputable def capTick : ℕ∞ :=
  if h : ∃ t, t < rec.length ∧ cpConc C (rec.take (t + 1)) then ((Nat.find h : ℕ) : ℕ∞) else ⊤

theorem cp_zero_false (hM : 1 ≤ C.M) : ¬ cpConc C (rec.take 0) := by
  simp [cpConc]
  omega

/-- **Window ends versus the cap tick.**  For `n ≤ L`: `n ≤ capTick ↔ ¬ cpConc (take n)`.  A window
`[s, s+h)` with final tested tick `s+h-1` satisfies `s + h ≤ capTick` iff the prefix of length `s+h` has not
reached the cap. -/
theorem le_capTick_iff (hM : 1 ≤ C.M) {n : ℕ} (hn : n ≤ rec.length) :
    (n : ℕ∞) ≤ capTick C rec ↔ ¬ cpConc C (rec.take n) := by
  unfold capTick
  by_cases h : ∃ t, t < rec.length ∧ cpConc C (rec.take (t + 1))
  · rw [dif_pos h]
    obtain ⟨hlt, hcp⟩ := Nat.find_spec h
    constructor
    · intro hle hc
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact cp_zero_false C rec hM hc
      have hmin : Nat.find h ≤ n - 1 := Nat.find_min' h ⟨by omega, by
        have : n - 1 + 1 = n := by omega
        rw [this]
        exact hc⟩
      have : n ≤ Nat.find h := by exact_mod_cast hle
      omega
    · intro hnc
      by_contra hlt'
      have hlt'' : Nat.find h < n := by
        have : ¬ n ≤ Nat.find h := fun hh => hlt' (by exact_mod_cast hh)
        omega
      exact hnc (cpConc_mono C rec (by omega) hcp)
  · rw [dif_neg h]
    constructor
    · intro _ hc
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact cp_zero_false C rec hM hc
      exact h ⟨n - 1, by omega, by
        have : n - 1 + 1 = n := by omega
        rw [this]
        exact hc⟩
    · intro _
      exact le_top

theorem enat_lt_iff_succ_le (m : ℕ) (c : ℕ∞) : ((m : ℕ∞) < c) ↔ (((m + 1 : ℕ)) : ℕ∞) ≤ c := by
  induction c using ENat.recTopCoe with
  | top => simp
  | coe n => exact_mod_cast Nat.lt_iff_add_one_le

/-- A window whose final tested tick `s+h-1` is strictly before the cap tick: the prefix of length `s+h`
has not reached the cap. -/
theorem window_end_lt_cap_iff (hM : 1 ≤ C.M) {s h : ℕ} (hh : 0 < h) (hle : s + h ≤ rec.length) :
    (((s + h - 1 : ℕ)) : ℕ∞) < capTick C rec ↔ ¬ cpConc C (rec.take (s + h)) := by
  rw [enat_lt_iff_succ_le]
  have : s + h - 1 + 1 = s + h := by omega
  rw [this]
  exact le_capTick_iff C rec hM hle

/-- Cap reached on the final tested tick: if `take k` reaches the cap while `take (k-1)` does not, the window
ending at tick `k-1` is not before the cap, and the window ending at tick `k-2` is. -/
theorem cap_on_final_tick (hM : 1 ≤ C.M) {k : ℕ} (hk : k ≤ rec.length)
    (hc : cpConc C (rec.take k)) (hnc : ¬ cpConc C (rec.take (k - 1))) :
    ¬ ((k : ℕ) : ℕ∞) ≤ capTick C rec ∧ (((k - 1 : ℕ)) : ℕ∞) ≤ capTick C rec := by
  refine ⟨fun h => ((le_capTick_iff C rec hM hk).1 h) hc, ?_⟩
  exact (le_capTick_iff C rec hM (by omega)).2 hnc

end Cap

/-! ## 4. The record as a `WRec` -/

/-- The concrete record as an `InfiniteControllerWindows.WRec` on a one-point space. -/
noncomputable def recW (C : Conc G) (rec : List (St G I)) : WRec Unit G where
  Y := fun _ j => ((rec[j]?).map Prod.fst).getD 0
  relaxed := fun _ j => Relaxed C rec j
  cap := fun _ => capTick C rec

/-! ## 5. The identification -/

section Identify

variable (C : Conc G) (rec : List (St G I))

/-- The end condition of a window against `min cap L`. -/
theorem end_iff (hM : 1 ≤ C.M) (n : ℕ) :
    ((n : ℕ) : ℕ∞) ≤ min (capTick C rec) (rec.length : ℕ∞) ↔ n ≤ rec.length ∧ ¬ cpConc C (rec.take n) := by
  rw [le_min_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hn : n ≤ rec.length := by exact_mod_cast h2
    exact ⟨hn, (le_capTick_iff C rec hM hn).1 h1⟩
  · rintro ⟨hn, hnc⟩
    exact ⟨(le_capTick_iff C rec hM hn).2 hnc, by exact_mod_cast hn⟩

theorem Y_eq {z : St G I} {s : ℕ} (hz : rec[s]? = some z) : (recW C rec).Y () s = z.1 := by
  simp [recW, hz]

/-- **The concrete failure event equals the finite-horizon failure of `InfiniteControllerWindows`.** -/
theorem beforeCapFail_iff_horizonFail (hM : 1 ≤ C.M) :
    BeforeCapFail (flConc C) (cpConc C) rec ↔ horizonFail C.S (recW C rec) rec.length () := by
  set c : ℕ∞ := min (capTick C rec) (rec.length : ℕ∞) with hc
  have hcL : c ≤ (rec.length : ℕ∞) := min_le_right _ _
  have hctop : c ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) hcL
  have hW : (recW C rec).cap () = capTick C rec := rfl
  unfold BeforeCapFail horizonFail
  rw [hW, ← hc]
  unfold failBy
  constructor
  · -- from a failing prefix to the horizon failure
    rintro ⟨k, hk, hfl, hnc⟩
    have hnk : ¬ cpConc C (rec.take k) := hnc k le_rfl
    have hlen : (rec.take k).length = k := List.length_take_of_le hk
    have hend : ∀ n, n ≤ k → (n : ℕ∞) ≤ c := fun n hn =>
      (end_iff C rec hM n).2 ⟨hn.trans hk, fun hcp => hnc n hn hcp⟩
    rcases hfl with ho | hf
    · left
      unfold ordFailBy
      obtain ⟨s, hs, hst, hf⟩ := ho
      rw [hlen] at hs
      have hpos := failsAt_pos C _ hf
      have hsk : s < k := by omega
      obtain ⟨z, hz, hzb⟩ := (startIn_take C rec hsk).1 hst
      exact ⟨s, hend _ hs, by rw [Y_eq C rec hz]; exact hzb,
        (failsAt_take C rec _ hs).1 hf⟩
    · right
      unfold fastFailBy
      intro L hLlat hLk
      unfold Witness
      rw [fastFail_iff] at hf
      obtain ⟨s, ⟨hs, hst, hfa⟩, hnov⟩ := hf L hLlat hLk
      rw [hlen] at hs
      have hpos := failsAt_pos C _ hfa
      have hsk : s < k := by omega
      obtain ⟨z, hz, hzb⟩ := (startIn_take C rec hsk).1 hst
      refine ⟨s, hend _ hs, by rw [Y_eq C rec hz]; exact hzb, ?_,
        (failsAt_take C rec _ hs).1 hfa⟩
      intro x hx hxb
      rw [Y_eq C rec hz] at hxb
      exact hnov ⟨z, by rw [List.getElem?_take_of_lt hsk]; exact hz, x, hx, hxb⟩
  · -- from the horizon failure to a failing prefix, taking `k = c`
    intro hfail
    obtain ⟨k, hkc⟩ : ∃ k : ℕ, (k : ℕ∞) = c := ⟨_, ENat.coe_toNat hctop⟩
    have hkL : k ≤ rec.length := by
      have : (k : ℕ∞) ≤ (rec.length : ℕ∞) := by rw [hkc]; exact hcL
      exact_mod_cast this
    have hend : ∀ n : ℕ, (n : ℕ∞) ≤ c → n ≤ k := fun n hn => by
      rw [← hkc] at hn
      exact_mod_cast hn
    have hnck : ¬ cpConc C (rec.take k) := ((end_iff C rec hM k).1 hkc.le).2
    have hlen : (rec.take k).length = k := List.length_take_of_le hkL
    refine ⟨k, hkL, ?_, fun i hi hcp => hnck (cpConc_mono C rec hi hcp)⟩
    unfold flConc
    rcases hfail with ho | hf
    · left
      unfold ordFail
      obtain ⟨j, hj, hy, hfa⟩ := ho
      have hjk := hend _ hj
      have hpos := failsAt_pos C rec hfa
      have hjlt : j < k := by omega
      have hjL : j < rec.length := by omega
      obtain ⟨z, hz⟩ : ∃ z, rec[j]? = some z := ⟨rec[j], List.getElem?_eq_getElem hjL⟩
      rw [Y_eq C rec hz] at hy
      refine ⟨j, by rw [hlen]; exact hjk, ?_, ?_⟩
      · exact (startIn_take C rec hjlt).2 ⟨z, hz, hy⟩
      · exact (failsAt_take C rec _ hjk).2 hfa
    · right
      unfold fastFail
      rintro ⟨L, hLlat, hLk, hcov⟩
      obtain ⟨j, hj, hy, hno, hfa⟩ := hf L hLlat hLk
      have hjk := hend _ hj
      have hpos := failsAt_pos C rec hfa
      have hjlt : j < k := by omega
      have hjL : j < rec.length := by omega
      obtain ⟨z, hz⟩ : ∃ z, rec[j]? = some z := ⟨rec[j], List.getElem?_eq_getElem hjL⟩
      rw [Y_eq C rec hz] at hy hno
      have hst : FailStart C (rec.take k) j := by
        unfold FailStart
        exact ⟨by rw [hlen]; exact hjk, (startIn_take C rec hjlt).2 ⟨z, hz, hy⟩,
          (failsAt_take C rec _ hjk).2 hfa⟩
      obtain ⟨z', hz', x, hx, hxb⟩ := hcov j hst
      rw [List.getElem?_take_of_lt hjlt, hz] at hz'
      have : z' = z := (Option.some.inj hz').symm
      subst this
      exact hno x hx hxb

end Identify

/-! ## 6. Edge cases: empty record, unfinished window -/

section Edge

variable (C : Conc G)

theorem flConc_nil : ¬ flConc C ([] : List (St G I)) := by
  rintro (⟨s, hs, _, hf⟩ | hf)
  · have hpos := failsAt_pos C [] hf
    simp at hs
    omega
  · unfold fastFail at hf
    apply hf
    refine ⟨∅, by simp, by simp, fun s hs => ?_⟩
    obtain ⟨h1, _, h3⟩ := hs
    have hpos := failsAt_pos C [] h3
    simp at h1
    omega

theorem beforeCapFail_nil : ¬ BeforeCapFail (flConc C) (cpConc C) ([] : List (St G I)) := by
  rintro ⟨k, hk, hfl, _⟩
  simp at hk
  subst hk
  exact flConc_nil C hfl

/-- A record shorter than the ordinary window length has no completed ordinary window. -/
theorem not_ordFail_of_short (rec : List (St G I)) (hlen : rec.length < C.S.h) : ¬ ordFail C rec := by
  rintro ⟨s, hs, _⟩
  omega

/-- **An unfinished last window is not counted.**  `ordFail` only sees windows `[s, s+h)` with
`s + h ≤ length`; the window that would need one more tick is not completed. -/
theorem unfinished_window (rec : List (St G I)) (s : ℕ) (hs : rec.length < s + C.S.h) :
    ¬ (s + C.S.h ≤ rec.length) := by
  omega

end Edge

/-! ## 7. Export -/

section Export

open MeasureTheory ORRW.Theorem11.Occupation ORRW.Theorem11.Coupling

variable {L Ξ : Type*} [MeasurableSpace Ξ] [MeasurableSpace L] [Countable (St G I)]
  [Countable (Rows I L)] [MeasurableSingletonClass (Rows I L)]

/-- **The strict-before-cap bound for the concrete `D(b)` tests.**  Averaging the deterministic bound `hq`
(for the policies of the test `(flConc ∧ ¬ cpConc, cpConc)`) over the exterior data bounds the probability
that the restricted child record has a finite-horizon failure of `InfiniteControllerWindows`, ordinary or
fast, with all failing windows completed strictly before the cap. -/
theorem restricted_child_failure_concrete {Ω : Type*} [MeasurableSpace Ω]
    (S : Streams Ω I L Ξ) (M : Setup G I L Ξ) (hpc : PcLvl M) (s₀ : St G I) (H n : ℕ)
    (hn : H ≤ n) (ρ₀ : ℕ → Rows I L) (C : Conc G) (hM : 1 ≤ C.M) (q : ℝ)
    (hq : ∀ A : ChildPolicy (childTest M (recTest (fun xs => flConc C xs ∧ ¬ cpConc C xs))
        (recTest (cpConc C))) n (s₀, []),
      (iid S.ν n).real {w | childPolicyFails A w} ≤ q)
    {F : Set Ω} (hF : MeasurableSet[MeasurableSpace.comap S.xData inferInstance] F) :
    S.P (F ∩ {ω | horizonFail C.S
        (recW C (interiorBefore M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H))
        (interiorBefore M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H).length ()})
      ≤ ENNReal.ofReal q * S.P F := by
  have h := restricted_child_failure_before_cap S M hpc s₀ H n hn ρ₀ (flConc C) (cpConc C) q hq hF
  have e : {ω | BeforeCapFail (flConc C) (cpConc C)
        (interiorBefore M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H)} =
      {ω | horizonFail C.S
        (recW C (interiorBefore M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H))
        (interiorBefore M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H).length ()} := by
    ext ω
    exact beforeCapFail_iff_horizonFail C _ hM
  rw [e] at h
  exact h

end Export

#print axioms ORRW.ControllerWindowPredicates.le_capTick_iff
#print axioms ORRW.ControllerWindowPredicates.beforeCapFail_iff_horizonFail
#print axioms ORRW.ControllerWindowPredicates.beforeCapFail_nil
#print axioms ORRW.ControllerWindowPredicates.cap_on_final_tick
#print axioms ORRW.ControllerWindowPredicates.restricted_child_failure_concrete

end ORRW.ControllerWindowPredicates
