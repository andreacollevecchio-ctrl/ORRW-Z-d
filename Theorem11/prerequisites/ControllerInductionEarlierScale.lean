import ControllerInductionOrder

/-!
# The induction with the controller at the smaller scale `⌊R/20⌋`

`RecordedScaleComparison.lean` shows that the recorded comparison at scale `R` uses the controller
estimate `D ⌊R/20⌋` as well as `D R` and `Bm (R²)`.  The interface `hCstep` of
`ControllerInductionOrder` receives only `D R` and `Bm (R²)`.  Here:

* `hCstep` is replaced by `hCstep'`, which also receives `D (R / 20)` (natural-number division);
* `induction_closes_earlier`, `all_estimates_earlier`, `exists_aG_earlier` are the revised
  theorems; the old theorems in `ControllerInductionOrder` are untouched;
* at stage `N = 100 R²` the hypothesis `D (R/20)` is read off a strictly earlier stage:
  `100 (R/20)² < 100 R²` (`div_scale_lt`, `child_stage_lt`), and `R0 ≤ R/20` holds as soon as
  `jStar ≤ R` and **`20 * R0 ≤ jStar`** (`div_scale_ge`); every `R < jStar` is covered by the
  existing base comparison `hC0`.

Remaining inputs: exactly those of `ControllerInductionOrder` (the analytic estimates `hBm`, `hGr`,
`hSstep`, `hDstep`, first-mismatch inputs `hS0`, `hC0`, `hD0`, scale conditions `hs`, `hr`,
`(20 R0)² ≤ nStar`) with `hCstep'` in place of `hCstep`, and the single new numerical condition
`20 * R0 ≤ jStar`.
-/

namespace ORRW.ControllerInductionEarlierScale

open ORRW.ControllerInductionOrder

/-- The revised `hCstep` follows from the old one (which ignores `D (R/20)`), so existing
analytic inputs remain usable. -/
theorem hCstep_of_old (D C Bm : ℕ → Prop) {R0 jStar : ℕ}
    (h : ∀ R, R0 ≤ R → jStar ≤ R → D R → Bm (R ^ 2) → C R) :
    ∀ R, R0 ≤ R → jStar ≤ R → D R → D (R / 20) → Bm (R ^ 2) → C R :=
  fun R hR hj hD _ hB => h R hR hj hD hB

/-- The earlier scale: for `R ≥ jStar ≥ 20 R0` and `R ≥ 1`, `R0 ≤ R/20` and the stage of `R/20`
is strictly before that of `R`. -/
theorem earlier_scale {R0 jStar R : ℕ} (h20 : 20 * R0 ≤ jStar) (hR : jStar ≤ R) (hR1 : 1 ≤ R) :
    R0 ≤ R / 20 ∧ 100 * (R / 20) ^ 2 < 100 * R ^ 2 :=
  ⟨div_scale_ge (by norm_num) (le_trans h20 hR),
    child_stage_lt (div_scale_lt hR1 (by norm_num))⟩

section Induction

variable (S Bm Gr D C : ℕ → Prop)

/-- **The induction closes, with `D ⌊R/20⌋` passed to the comparison step.** -/
theorem induction_closes_earlier {R0 Rstar nStar jStar : ℕ} {s r : ℕ → ℕ}
    (hR0 : 1 ≤ R0) (hn : (20 * R0) ^ 2 ≤ nStar) (h20 : 20 * R0 ≤ jStar)
    (hs : ∀ R, Rstar < R → R0 ≤ s R ∧ s R < R) (hr : ∀ R, Rstar < R → R0 ≤ r R ∧ r R < R)
    (hS0 : ∀ N, N < nStar → S N)
    (hD0 : ∀ R, R0 ≤ R → R ≤ Rstar → D R)
    (hC0 : ∀ j, R0 ≤ j → j < jStar → C j)
    (hBm : ∀ n, (∀ k, k ≤ n → S k) → Bm n)
    (hGr : ∀ n, (∀ k, k ≤ n → S k) → (∀ j, R0 ≤ j → 100 * j ^ 2 < n → C j) → Gr n)
    (hSstep : ∀ N, nStar ≤ N → Bm (N - 1) → Gr (N - 1) → D (Nat.sqrt N / 20) → S N)
    (hDstep : ∀ R, Rstar < R → D (s R) → D (r R) → Bm (4 * R ^ 2) → Gr (4 * R ^ 2) → D R)
    (hCstep : ∀ R, R0 ≤ R → jStar ≤ R → D R → D (R / 20) → Bm (R ^ 2) → C R) :
    ∀ N, S N ∧ ∀ R, R0 ≤ R → 100 * R ^ 2 = N → D R ∧ C R := by
  intro N
  refine Nat.strong_induction_on N ?_
  intro N ih
  have hSlt : ∀ k, k < N → S k := fun k hk => (ih k hk).1
  have hDC : ∀ R, R0 ≤ R → 100 * R ^ 2 < N → D R ∧ C R :=
    fun R hR hlt => (ih _ hlt).2 R hR rfl
  have hSthru : ∀ n, n < N → ∀ k, k ≤ n → S k :=
    fun n hn' k hk => hSlt k (lt_of_le_of_lt hk hn')
  have hCall : ∀ n, n < N → ∀ j, R0 ≤ j → 100 * j ^ 2 < n → C j :=
    fun n hn' j hj hlt => (hDC j hj (lt_trans hlt hn')).2
  have hBmlt : ∀ n, n < N → Bm n := fun n hn' => hBm n (hSthru n hn')
  have hGrlt : ∀ n, n < N → Gr n := fun n hn' => hGr n (hSthru n hn') (hCall n hn')
  have hnpos : 0 < (20 * R0) ^ 2 := pow_pos (by omega) 2
  have hSN : S N := by
    by_cases hN : N < nStar
    · exact hS0 N hN
    · push_neg at hN
      have hN1 : 1 ≤ N := by omega
      exact hSstep N hN (hBmlt (N - 1) (by omega)) (hGrlt (N - 1) (by omega))
        ((hDC (Nat.sqrt N / 20) (splice_scale_ge (le_trans hn hN)) (splice_stage_lt hN1)).1)
  refine ⟨hSN, fun R hR hRN => ?_⟩
  have hR1 : 1 ≤ R := le_trans hR0 hR
  have hR2 : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hlen : 4 * R ^ 2 < N := by rw [← hRN]; linarith
  have hlen2 : R ^ 2 < N := by rw [← hRN]; linarith
  have hD : D R := by
    by_cases hRs : R ≤ Rstar
    · exact hD0 R hR hRs
    · push_neg at hRs
      obtain ⟨hs0, hs1⟩ := hs R hRs
      obtain ⟨hr0, hr1⟩ := hr R hRs
      exact hDstep R hRs
        ((hDC _ hs0 (by rw [← hRN]; exact child_stage_lt hs1)).1)
        ((hDC _ hr0 (by rw [← hRN]; exact child_stage_lt hr1)).1)
        (hBmlt _ hlen) (hGrlt _ hlen)
  by_cases hRj : R < jStar
  · exact ⟨hD, hC0 R hR hRj⟩
  · push_neg at hRj
    obtain ⟨hR20, hst⟩ := earlier_scale h20 hRj hR1
    have hD20 : D (R / 20) := (hDC _ hR20 (by rw [← hRN]; exact hst)).1
    exact ⟨hD, hCstep R hR hRj hD hD20 (hBmlt _ hlen2)⟩

/-- All estimates for all horizons (revised interface). -/
theorem all_estimates_earlier {R0 Rstar nStar jStar : ℕ} {s r : ℕ → ℕ}
    (hR0 : 1 ≤ R0) (hn : (20 * R0) ^ 2 ≤ nStar) (h20 : 20 * R0 ≤ jStar)
    (hs : ∀ R, Rstar < R → R0 ≤ s R ∧ s R < R) (hr : ∀ R, Rstar < R → R0 ≤ r R ∧ r R < R)
    (hS0 : ∀ N, N < nStar → S N)
    (hD0 : ∀ R, R0 ≤ R → R ≤ Rstar → D R)
    (hC0 : ∀ j, R0 ≤ j → j < jStar → C j)
    (hBm : ∀ n, (∀ k, k ≤ n → S k) → Bm n)
    (hGr : ∀ n, (∀ k, k ≤ n → S k) → (∀ j, R0 ≤ j → 100 * j ^ 2 < n → C j) → Gr n)
    (hSstep : ∀ N, nStar ≤ N → Bm (N - 1) → Gr (N - 1) → D (Nat.sqrt N / 20) → S N)
    (hDstep : ∀ R, Rstar < R → D (s R) → D (r R) → Bm (4 * R ^ 2) → Gr (4 * R ^ 2) → D R)
    (hCstep : ∀ R, R0 ≤ R → jStar ≤ R → D R → D (R / 20) → Bm (R ^ 2) → C R) :
    (∀ N, S N) ∧ (∀ R, R0 ≤ R → D R ∧ C R) ∧ (∀ n, Bm n ∧ Gr n) := by
  have H := induction_closes_earlier S Bm Gr D C hR0 hn h20 hs hr hS0 hD0 hC0 hBm hGr hSstep
    hDstep hCstep
  have hS : ∀ N, S N := fun N => (H N).1
  have hDC : ∀ R, R0 ≤ R → D R ∧ C R := fun R hR => (H (100 * R ^ 2)).2 R hR rfl
  exact ⟨hS, hDC, fun n => ⟨hBm n (fun k _ => hS k),
    hGr n (fun k _ => hS k) (fun j hj _ => (hDC j hj).2)⟩⟩

end Induction

/-- **A single `a_G < 1`, revised interface.**  As `exists_aG`, with the comparison step receiving
`D a (R / 20)`, and the extra condition `20 * R0 ≤ jStar`. -/
theorem exists_aG_earlier (S Bm Gr D C : ℝ → ℕ → Prop) {R0 Rstar nStar jStar : ℕ} {s r : ℕ → ℕ}
    (c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1 / 32768)
    (hR0 : 1 ≤ R0) (hRs : 1 ≤ Rstar) (hjs : 1 ≤ jStar) (hn : (20 * R0) ^ 2 ≤ nStar)
    (h20 : 20 * R0 ≤ jStar)
    (hs : ∀ R, Rstar < R → R0 ≤ s R ∧ s R < R) (hr : ∀ R, Rstar < R → R0 ≤ r R ∧ r R < R)
    (hS_zero : ∀ a, S a 0)
    (hS0 : ∀ a, a ≤ 1 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (1 - a) ≤ 1 / (n : ℝ) ^ 200 → S a n)
    (hC0 : ∀ a, a ≤ 1 → ∀ j : ℕ, 1 ≤ j → (j : ℝ) ^ 2 * (1 - a) ≤ 1 / (j : ℝ) ^ 200 → C a j)
    (hD0 : ∀ a, a ≤ 1 → ∀ R : ℕ, R0 ≤ R →
      (∀ m : ℝ, 1 ≤ m → m ≤ 4 * (R : ℝ) ^ 2 → m * (1 - a) ≤ (m ^ 6)⁻¹ / 2) → D a R)
    (aStep : ℝ) (hastep : aStep < 1)
    (hBm : ∀ a, aStep ≤ a → a ≤ 1 → ∀ n, (∀ k, k ≤ n → S a k) → Bm a n)
    (hGr : ∀ a, aStep ≤ a → a ≤ 1 → ∀ n, (∀ k, k ≤ n → S a k) →
      (∀ j, R0 ≤ j → 100 * j ^ 2 < n → C a j) → Gr a n)
    (hSstep : ∀ a, aStep ≤ a → a ≤ 1 → ∀ N, nStar ≤ N → Bm a (N - 1) → Gr a (N - 1) →
      D a (Nat.sqrt N / 20) → S a N)
    (hDstep : ∀ a, aStep ≤ a → a ≤ 1 → ∀ R, Rstar < R → D a (s R) → D a (r R) →
      Bm a (4 * R ^ 2) → Gr a (4 * R ^ 2) → D a R)
    (hCstep : ∀ a, aStep ≤ a → a ≤ 1 → ∀ R, R0 ≤ R → jStar ≤ R → D a R → D a (R / 20) →
      Bm a (R ^ 2) → C a R) :
    ∃ aG : ℝ, aG < 1 ∧ ∀ a, aG ≤ a → a ≤ 1 →
      (∀ N, S a N) ∧ (∀ R, R0 ≤ R → D a R ∧ C a R) ∧ (∀ n, Bm a n ∧ Gr a n) := by
  have hRs0 : (0 : ℝ) < (Rstar : ℝ) ^ 16 := pow_pos (Nat.cast_pos.2 (by omega)) 16
  have hnS : 1 ≤ nStar := by
    have : 0 < (20 * R0) ^ 2 := pow_pos (by omega) 2
    omega
  have hn0 : (0 : ℝ) < (nStar : ℝ) ^ 201 := pow_pos (Nat.cast_pos.2 (by omega)) 201
  have hj0 : (0 : ℝ) < (jStar : ℝ) ^ 202 := pow_pos (Nat.cast_pos.2 (by omega)) 202
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (c * ((Rstar : ℝ) ^ 16)⁻¹)
      (min (1 / (nStar : ℝ) ^ 201) (1 / (jStar : ℝ) ^ 202)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (mul_pos hc0 (inv_pos.2 hRs0)) (lt_min (one_div_pos.2 hn0) (one_div_pos.2 hj0))
  refine ⟨max aStep (1 - δ), max_lt hastep (by linarith), ?_⟩
  intro a haG ha1
  have haStep : aStep ≤ a := le_trans (le_max_left _ _) haG
  have hδa : 1 - a ≤ δ := by
    have := le_trans (le_max_right _ _) haG
    linarith
  have hδ1 : 1 - a ≤ c * ((Rstar : ℝ) ^ 16)⁻¹ := by
    rw [hδdef] at hδa; exact hδa.trans (min_le_left _ _)
  have hδ2 : 1 - a ≤ 1 / (nStar : ℝ) ^ 201 := by
    rw [hδdef] at hδa; exact hδa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : 1 - a ≤ 1 / (jStar : ℝ) ^ 202 := by
    rw [hδdef] at hδa; exact hδa.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine all_estimates_earlier (S a) (Bm a) (Gr a) (D a) (C a) hR0 hn h20 hs hr ?_ ?_ ?_
    (hBm a haStep ha1) (hGr a haStep ha1) (hSstep a haStep ha1) (hDstep a haStep ha1)
    (hCstep a haStep ha1)
  · intro N hN
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; exact hS_zero a
    · exact hS0 a ha1 N hpos (splice_mismatch hpos hN.le hδ2)
  · intro R hR hRR
    exact hD0 a ha1 R hR fun m hm1 hm =>
      controller_mismatch hc hc0.le (le_trans hR0 hR) hRR hδ1 hm1 hm
  · intro j hj hjj
    exact hC0 a ha1 j (le_trans hR0 hj) (comparison_mismatch (le_trans hR0 hj) hjj.le hδ3)

end ORRW.ControllerInductionEarlierScale

open ORRW.ControllerInductionEarlierScale in
#print axioms earlier_scale
open ORRW.ControllerInductionEarlierScale in
#print axioms induction_closes_earlier
open ORRW.ControllerInductionEarlierScale in
#print axioms all_estimates_earlier
open ORRW.ControllerInductionEarlierScale in
#print axioms exists_aG_earlier
