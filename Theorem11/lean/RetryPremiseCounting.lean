/-
  Task 69.  UNCHECKED: not compiled with Lean 4.19.0 (no built mathlib in this workspace).

  Deterministic counting behind the window premise of Lemma `retry` (every window of `H = ⌈m^.035⌉`
  ticks strictly before the stop has at least `.65 H` certified ticks).  No probability.

  * `rc_tiled_ge`            : a window is cut successively into tiles chosen by their starting tick
                               (length `len s ≤ hmax`, depending on the start, so the test type may change
                               from tile to tile); a tile contained in the window has at least a fraction
                               `p` of ready ticks.  The window then has at least `p (H - hmax)` ready ticks:
                               the last, incomplete tile is discarded.
  * `marked_count_of_tiles`  : with `3/4 ≤ p` and `hmax ≤ (2/15) H` this is `13/20 H`.
  * `good_count_of_relaxed_tiles` : the same for a predicate implied by the relaxed ticks.
  * `tile_budget`            : eventually in `m`, `C m^κ ≤ (2/15) ⌈m^.035⌉` for every `κ < .035`;
                               `hScale_le_of_sq_le` (narrow: `r² ≤ m` gives `h_r ≤ 2 m^.02`) and
                               `hScale_le_wide` (wide: `R^1.5 ≤ m`, `s ≤ R` gives `h_s ≤ 2 m^(2/75)`).
  * `tile_of_not_ordFail`, `tile_of_not_fastFail` (and `_take` forms on the prefix record): the tile
                               certificate from the controller tests; the fast test requires the start to
                               be outside the cover list `L`.
  * `not_violated_of_lt_firstStop`: every tick strictly before `ν ∧ T₀` is live.
-/
import ControllerRecordDensity
import FreshRetryWindows
import ParentWindowTiling
import PolicyLogOccupation

open Filter
open scoped Classical

namespace ORRW.Theorem11.Coupling

open ORRW.ChildRestriction ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling

/-! ## 1. Tiling with start-dependent tile lengths -/

theorem rc_tiled_ge (ready : ℕ → Prop) (len : ℕ → ℕ) (p hmax : ℝ) (hp : 0 ≤ p) (hh : 0 ≤ hmax) :
    ∀ (H a : ℕ),
      (∀ s, a ≤ s → s < a + H → 0 < len s ∧ (len s : ℝ) ≤ hmax) →
      (∀ s, a ≤ s → s + len s ≤ a + H → p * (len s : ℝ) ≤ (rc ready s (len s) : ℝ)) →
      p * ((H : ℝ) - hmax) ≤ (rc ready a H : ℝ) := by
  intro H
  induction H using Nat.strong_induction_on with
  | _ H ih =>
    intro a hlen htile
    by_cases hH : H = 0
    · subst hH
      have h0 : rc ready a 0 = 0 := by simp [rc]
      rw [h0]
      push_cast
      nlinarith [mul_nonneg hp hh]
    · obtain ⟨hpos, hle⟩ := hlen a le_rfl (by omega)
      by_cases fit : len a ≤ H
      · have t1 := htile a le_rfl (by omega)
        have e : rc ready a H = rc ready a (len a) + rc ready (a + len a) (H - len a) := by
          rw [← rc_add]
          congr 1
          omega
        have ih' := ih (H - len a) (by omega) (a + len a)
          (fun s hs1 hs2 => hlen s (by omega) (by omega))
          (fun s hs1 hs2 => htile s (by omega) (by omega))
        have c : (((H - len a : ℕ)) : ℝ) = (H : ℝ) - (len a : ℝ) := Nat.cast_sub fit
        rw [c] at ih'
        rw [e]
        push_cast
        linarith [t1, ih']
      · have hlt : (H : ℝ) < len a := by exact_mod_cast (not_le.mp fit)
        have hr : (0 : ℝ) ≤ (rc ready a H : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_nonneg hp (show 0 ≤ hmax - (H : ℝ) by linarith)]

/-- `3/4 ≤ p` and a longest tile of at most `2H/15` leave `13/20 H` ready ticks. -/
theorem marked_count_of_tiles (ready : ℕ → Prop) (len : ℕ → ℕ) (p hmax : ℝ) (hp : 3 / 4 ≤ p)
    (hh : 0 ≤ hmax) (a H : ℕ) (hHh : hmax ≤ 2 / 15 * (H : ℝ))
    (hlen : ∀ s, a ≤ s → s < a + H → 0 < len s ∧ (len s : ℝ) ≤ hmax)
    (htile : ∀ s, a ≤ s → s + len s ≤ a + H → p * (len s : ℝ) ≤ (rc ready s (len s) : ℝ)) :
    13 / 20 * (H : ℝ) ≤ (rc ready a H : ℝ) := by
  have h1 := rc_tiled_ge ready len p hmax (by linarith) hh H a hlen htile
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
  have hd : 0 ≤ (H : ℝ) - hmax := by linarith
  have h2 := mul_le_mul_of_nonneg_right hp hd
  linarith [h1, h2, hHh]

/-- The ticks that are good because they are relaxed: the count of a predicate implied by `rel`. -/
theorem good_count_of_relaxed_tiles (rel good : ℕ → Prop) (len : ℕ → ℕ) (p hmax : ℝ)
    (hp : 3 / 4 ≤ p) (hh : 0 ≤ hmax) (a H : ℕ) (hHh : hmax ≤ 2 / 15 * (H : ℝ))
    (hlen : ∀ s, a ≤ s → s < a + H → 0 < len s ∧ (len s : ℝ) ≤ hmax)
    (htile : ∀ s, a ≤ s → s + len s ≤ a + H → p * (len s : ℝ) ≤ (rc rel s (len s) : ℝ))
    (hgood : ∀ t, a ≤ t → t < a + H → rel t → good t) :
    13 / 20 * (H : ℝ) ≤ (rc good a H : ℝ) := by
  have h1 := marked_count_of_tiles rel len p hmax hp hh a H hHh hlen htile
  have h2 : rc rel a H ≤ rc good a H := rc_mono_pred rel good a H hgood
  have h3 : (rc rel a H : ℝ) ≤ (rc good a H : ℝ) := by exact_mod_cast h2
  linarith

/-! ## 2. The numerical thresholds with the actual rounding -/

/-- `C m^κ ≤ (2/15) ⌈m^.035⌉` eventually, for `κ < .035`. -/
theorem tile_budget (C κ : ℝ) (hκ : κ < 0.035) :
    ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ κ ≤ 2 / 15 * (freshH m : ℝ) := by
  have growth := (tendsto_rpow_atTop (show (0 : ℝ) < 0.035 - κ by linarith)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [growth.eventually_ge_atTop (15 * C / 2 + 1), Filter.eventually_ge_atTop 1]
    with m grow m1
  change 15 * C / 2 + 1 ≤ (m : ℝ) ^ (0.035 - κ) at grow
  have mp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have split : (m : ℝ) ^ (0.035 : ℝ) = (m : ℝ) ^ κ * (m : ℝ) ^ (0.035 - κ) := by
    rw [← Real.rpow_add mp]
    congr 1
    ring
  have ceil : (m : ℝ) ^ (0.035 : ℝ) ≤ (freshH m : ℝ) := Nat.le_ceil _
  have pk : 0 ≤ (m : ℝ) ^ κ := Real.rpow_nonneg mp.le _
  have prod := mul_le_mul_of_nonneg_left grow pk
  rw [split] at ceil
  nlinarith [prod, ceil, pk]

theorem hScale_le_two_mul_rpow {x : ℝ} (hx : 1 ≤ x) : (hScale x : ℝ) ≤ 2 * x ^ (0.04 : ℝ) := by
  unfold hScale
  exact ceil_le_two (Real.one_le_rpow hx (by norm_num))

/-- Narrow comparison: `r² ≤ m` gives `h_r ≤ 2 m^.02`. -/
theorem hScale_le_of_sq_le {r m : ℕ} (hr : 1 ≤ r) (h : r ^ 2 ≤ m) :
    (hScale (r : ℝ) : ℝ) ≤ 2 * (m : ℝ) ^ (0.02 : ℝ) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have e : (r : ℝ) ^ (0.04 : ℝ) = ((r : ℝ) ^ 2) ^ (0.02 : ℝ) := by
    rw [← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_mul (show (0 : ℝ) ≤ (r : ℝ) by linarith)]
    norm_num
  have le : ((r : ℝ) ^ 2) ≤ (m : ℝ) := by exact_mod_cast h
  have key : (r : ℝ) ^ (0.04 : ℝ) ≤ (m : ℝ) ^ (0.02 : ℝ) := by
    rw [e]
    exact Real.rpow_le_rpow (by positivity) le (by norm_num)
  linarith [hScale_le_two_mul_rpow r1]

/-- Wide comparison: `s ≤ R` and `R^1.5 ≤ m` give `h_s ≤ 2 m^(2/75)`, and `2/75 < .035`. -/
theorem hScale_le_wide {s R : ℝ} {m : ℕ} (hs : 1 ≤ s) (hsR : s ≤ R) (h : R ^ (1.5 : ℝ) ≤ m) :
    (hScale s : ℝ) ≤ 2 * (m : ℝ) ^ (2 / 75 : ℝ) := by
  have R1 : (1 : ℝ) ≤ R := hs.trans hsR
  have e : R ^ (0.04 : ℝ) = (R ^ (1.5 : ℝ)) ^ (2 / 75 : ℝ) := by
    rw [← Real.rpow_mul (show (0 : ℝ) ≤ R by linarith)]
    norm_num
  have a1 : s ^ (0.04 : ℝ) ≤ R ^ (0.04 : ℝ) := Real.rpow_le_rpow (by linarith) hsR (by norm_num)
  have a2 : (R ^ (1.5 : ℝ)) ^ (2 / 75 : ℝ) ≤ (m : ℝ) ^ (2 / 75 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h (by norm_num)
  linarith [hScale_le_two_mul_rpow hs, a1, a2, e]

theorem rScale_mono (d : ℕ) {s R : ℝ} (hs : 0 ≤ s) (h : s ≤ R) : rScale d s ≤ rScale d R := by
  unfold rScale
  exact Nat.ceil_mono (Real.rpow_le_rpow hs h (by unfold eta; positivity))

theorem hScale_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : hScale x ≤ hScale y := by
  unfold hScale
  exact Nat.ceil_mono (Real.rpow_le_rpow hx h (by norm_num))

/-! ## 3. Tile certificates from the controller tests -/

section Tests

variable {G I : Type*} [NormedAddCommGroup G]

/-- **Ordinary test.**  If no completed window of the record fails, every completed window starting in
the tested ball has at least a fraction `p` of relaxed ticks. -/
theorem tile_of_not_ordFail (C : Conc G) (rec : List (St G I)) (hno : ¬ ordFail C rec) {s : ℕ}
    (hfit : s + C.S.h ≤ rec.length) (hstart : StartIn C rec s) :
    C.S.p * (C.S.h : ℝ) ≤ (rc (fun t => Relaxed C rec t) s C.S.h : ℝ) := by
  by_contra hlt
  apply hno
  refine ⟨s, hfit, hstart, ?_⟩
  unfold FailsAt
  rw [relaxed_sum_eq_rc]
  exact not_le.mp hlt

/-- **Fast test.**  If a list `L` of at most `k₁` centres covers all failing fast windows, every completed
fast window whose start is in the tested ball and outside the cover has at least a fraction `p` of
relaxed ticks. -/
theorem tile_of_not_fastFail (C : Conc G) (rec : List (St G I)) (hno : ¬ fastFail C rec) :
    ∃ L : Finset G, L.card ≤ C.S.k₁ ∧ ∀ s, s + C.S.h' ≤ rec.length → StartIn C rec s →
      ¬ Covered C rec L s →
      C.S.p * (C.S.h' : ℝ) ≤ (rc (fun t => Relaxed C rec t) s C.S.h' : ℝ) := by
  obtain ⟨L, _, hk, hcov⟩ := exists_cover_of_not_fastFail C rec hno
  refine ⟨L, hk, fun s hfit hstart hnc => ?_⟩
  by_contra hlt
  refine hnc (hcov s ⟨hfit, hstart, ?_⟩)
  unfold FailsAt
  rw [relaxed_sum_eq_rc]
  exact not_le.mp hlt

/-- The relaxed count of a completed window only reads the prefix through its last tick. -/
theorem rc_relaxed_take (C : Conc G) (rec : List (St G I)) {n s h : ℕ} (hfit : s + h ≤ n) :
    rc (fun t => Relaxed C (rec.take n) t) s h = rc (fun t => Relaxed C rec t) s h := by
  unfold rc
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hlt : s + i < n := by omega
  simp only [relaxed_take C rec hlt]

/-- Ordinary tile on the live prefix `rec.take n`, transferred to the full record: the test is applied
to the record through the completed window only. -/
theorem tile_of_not_ordFail_take (C : Conc G) (rec : List (St G I)) {n : ℕ} (hn : n ≤ rec.length)
    (hno : ¬ ordFail C (rec.take n)) (hh : 0 < C.S.h) {s : ℕ} (hfit : s + C.S.h ≤ n)
    (hstart : StartIn C rec s) :
    C.S.p * (C.S.h : ℝ) ≤ (rc (fun t => Relaxed C rec t) s C.S.h : ℝ) := by
  have hlen : (rec.take n).length = n := by
    rw [List.length_take]
    exact min_eq_left hn
  have hsn : s < n := by omega
  have key := tile_of_not_ordFail C (rec.take n) hno (by omega) ((startIn_take C rec hsn).mpr hstart)
  rwa [rc_relaxed_take C rec hfit] at key

end Tests

/-! ## 4. Ticks strictly before `ν ∧ T₀` are live -/

theorem not_violated_of_lt_firstStop {viol : ℕ → Prop} {T₀ n : ℕ} (h : n < firstStop viol T₀) :
    ¬ viol n := by
  intro hv
  have hle : firstStop viol T₀ ≤ n := Nat.sInf_le (Set.mem_union_left _ hv)
  omega

end ORRW.Theorem11.Coupling
