import InitialControllerScales
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The strong-induction schedule of the periodic-lattice induction

Manuscript: `ORRW.tex`, paragraphs "Order of the induction" (L531-532), "Using the coupling at
stage `N`" (L710-713), "Closing the periodic-lattice induction" and "Uniform choice of
reinforcement" (L957-980) on `lean/theorem-1-1-dependencies`.

## What is formalized
Predicates `S n` (splice `S(n)`), `Bm n` (Lemma `bm`, Gaussian comparison with `n₀ = n`),
`Gr n` (Lemma `green`, `G_n ≤ C(1+|x|)^{-2}`), `D R` (controller assertion `D(R)`) and `C R`
(recorded comparison at scale `R`) are abstract; every analytic estimate of the manuscript is a
*named input* whose hypotheses are exactly the estimates it uses, and the theorem checks that the
hypotheses always lie at strictly earlier stages:

* `Bm n` uses `S k` for `k ≤ n` (Lemma `bm`: "Assume `S(j)` for `j ≤ n₀`");
* `Gr n` uses `S k`, `k ≤ n`, and `C j` for `R₀ ≤ j`, `100 j² < n` (Lemma `green`);
* `S N` (`N ≥ n_*`) uses `Bm (N-1)`, `Gr (N-1)` and `D ⌊√N/20⌋` (stage `100⌊√N/20⌋² ≤ N/4`,
  `splice_stage_le`);
* `D R` at stage `N = 100R²` (`R > R_*`) uses the controllers at the two strictly smaller child
  scales `s R`, `r R` and the comparisons `Bm`, `Gr` at horizon `4R² < N`;
* `C R` uses `D R` (proved at the same stage, before it) and `Bm (R²)`.

`induction_closes` runs strong induction on `N` and proves, at every stage,
`S N` and (for `N = 100R²`, `R ≥ R₀`) `D R ∧ C R`; `all_estimates` then also gives `Bm n`, `Gr n`
for every `n`.

The stage inequalities are proved: `splice_stage_le/lt`, `splice_scale_ge` (`⌊√N/20⌋ ≥ R₀` for
`N ≥ (20R₀)²`), `child_stage_lt`, `div_scale_lt/ge` (child scale `⌊R/C_*⌋`), `ceil_rpow_lt`
(child scale `⌈R^η⌉ < R`).

## The single threshold `a_G < 1`
Finite initial cutoffs are covered by one number:
`a_G = max (a_step, 1/2, 1 - min {c R_*^{-16}, n_*^{-201}, j_*^{-202}})`.
* `splice_mismatch`: `1 ≤ n ≤ n_*` and `1 - a ≤ n_*^{-201}` give `n (1-a) ≤ n^{-200}`;
* `comparison_mismatch`: `1 ≤ j ≤ j_*` and `1 - a ≤ j_*^{-202}` give `j² (1-a) ≤ j^{-200}`;
* `controller_mismatch`: `1 ≤ R ≤ R_*`, `1-a ≤ c R_*^{-16}` give `m (1-a) ≤ m^{-6}/2` for all
  `1 ≤ m ≤ 4R²` (this applies the checked `InitialControllerScales.mismatch_budget`).
`exists_aG` combines these with `induction_closes`: for every `a ∈ [a_G, 1]` all the estimates hold.

## Inputs that remain hypotheses
Each analytic estimate: `hBm`, `hGr`, `hSstep`, `hDstep`, `hCstep` (valid for `a ∈ [a_step, 1]`,
"`a` sufficiently close to one, uniformly in `n`"), and the three first-mismatch inputs `hS0`,
`hC0`, `hD0` (a splice, a recorded comparison, resp. the initial controller estimate holds once its
first-mismatch budget is met).  Also the scale conditions `hs`, `hr` (both child scales exceed `R₀`
and are `< R` for `R > R_*`; the concrete maps `⌊R/C_*⌋` and `⌈R^η⌉` satisfy them by the stage
lemmas) and `(20 R₀)² ≤ n_*`.
-/

namespace ORRW.ControllerInductionOrder

/-! ## 1. Stage inequalities -/

/-- `100 ⌊√N/20⌋² ≤ N/4`: the controller used by the splice at stage `N` lives at a stage at
most `N/4`. -/
theorem splice_stage_le (N : ℕ) : 100 * (Nat.sqrt N / 20) ^ 2 ≤ N / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h1 : 20 * (Nat.sqrt N / 20) ≤ Nat.sqrt N := Nat.mul_div_le _ _
  have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have h3 : (20 * (Nat.sqrt N / 20)) * (20 * (Nat.sqrt N / 20)) ≤ Nat.sqrt N * Nat.sqrt N :=
    Nat.mul_le_mul h1 h1
  nlinarith [h2, h3]

theorem splice_stage_lt {N : ℕ} (hN : 1 ≤ N) : 100 * (Nat.sqrt N / 20) ^ 2 < N :=
  lt_of_le_of_lt (splice_stage_le N) (Nat.div_lt_self hN (by norm_num))

/-- For `N ≥ (20 R₀)²` the splice scale `⌊√N/20⌋` is at least `R₀`. -/
theorem splice_scale_ge {R0 N : ℕ} (h : (20 * R0) ^ 2 ≤ N) : R0 ≤ Nat.sqrt N / 20 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have : 20 * R0 ≤ Nat.sqrt N := Nat.le_sqrt'.2 h
  omega

/-- A strictly smaller child scale has a strictly earlier stage. -/
theorem child_stage_lt {s R : ℕ} (h : s < R) : 100 * s ^ 2 < 100 * R ^ 2 := by
  have := Nat.pow_lt_pow_left h (by norm_num : (2 : ℕ) ≠ 0)
  linarith

/-- The child scale `⌊R/C⌋` is below `R`. -/
theorem div_scale_lt {R C : ℕ} (hR : 1 ≤ R) (hC : 2 ≤ C) : R / C < R :=
  Nat.div_lt_self hR (by omega)

/-- The child scale `⌊R/C⌋` is at least `R₀` once `R ≥ C R₀`. -/
theorem div_scale_ge {R0 R C : ℕ} (hC : 1 ≤ C) (h : C * R0 ≤ R) : R0 ≤ R / C := by
  rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
  exact h

/-- The child scale `⌈R^η⌉` (`η ≤ 1/2`) is below `R` for `R ≥ 3`. -/
theorem ceil_rpow_lt {R : ℕ} (hR : 3 ≤ R) {η : ℝ} (hη : η ≤ 1 / 2) :
    ⌈(R : ℝ) ^ η⌉₊ < R := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hR3 : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : (R : ℝ) ^ η ≤ (R : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hR1 hη
  have h2 : (R : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt R := (Real.sqrt_eq_rpow _).symm
  have ht0 := Real.sqrt_nonneg (R : ℝ)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ R by linarith)
  have ht : (17 : ℝ) / 10 ≤ Real.sqrt R := by
    by_contra h
    push_neg at h
    nlinarith [mul_pos (sub_pos.2 h) (by linarith : (0 : ℝ) < 17 / 10 + Real.sqrt R)]
  have h3 : Real.sqrt R ≤ (R : ℝ) - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) ht0]
  have h4 : (R : ℝ) ^ η ≤ ((R - 1 : ℕ) : ℝ) := by
    have e : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [e]
    linarith
  have h5 : ⌈(R : ℝ) ^ η⌉₊ ≤ R - 1 := Nat.ceil_le.2 h4
  omega

/-! ## 2. The strong induction -/

section Induction

variable (S Bm Gr D C : ℕ → Prop)

/-- **The induction closes.**  Under the named inputs, at every stage `N` we have `S N`, and for
`N = 100 R²`, `R ≥ R₀`, `D R` and the recorded comparison `C R`. -/
theorem induction_closes {R0 Rstar nStar jStar : ℕ} {s r : ℕ → ℕ}
    (hR0 : 1 ≤ R0) (hn : (20 * R0) ^ 2 ≤ nStar)
    (hs : ∀ R, Rstar < R → R0 ≤ s R ∧ s R < R) (hr : ∀ R, Rstar < R → R0 ≤ r R ∧ r R < R)
    -- initial cutoffs
    (hS0 : ∀ N, N < nStar → S N)
    (hD0 : ∀ R, R0 ≤ R → R ≤ Rstar → D R)
    (hC0 : ∀ j, R0 ≤ j → j < jStar → C j)
    -- the analytic estimates, with the stages they use
    (hBm : ∀ n, (∀ k, k ≤ n → S k) → Bm n)
    (hGr : ∀ n, (∀ k, k ≤ n → S k) → (∀ j, R0 ≤ j → 100 * j ^ 2 < n → C j) → Gr n)
    (hSstep : ∀ N, nStar ≤ N → Bm (N - 1) → Gr (N - 1) → D (Nat.sqrt N / 20) → S N)
    (hDstep : ∀ R, Rstar < R → D (s R) → D (r R) → Bm (4 * R ^ 2) → Gr (4 * R ^ 2) → D R)
    (hCstep : ∀ R, R0 ≤ R → jStar ≤ R → D R → Bm (R ^ 2) → C R) :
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
    exact ⟨hD, hCstep R hR hRj hD (hBmlt _ hlen2)⟩

/-- Consequences for all horizons: all splices, all controllers and recorded comparisons, and the
Gaussian comparison and Green estimates at every horizon. -/
theorem all_estimates {R0 Rstar nStar jStar : ℕ} {s r : ℕ → ℕ}
    (hR0 : 1 ≤ R0) (hn : (20 * R0) ^ 2 ≤ nStar)
    (hs : ∀ R, Rstar < R → R0 ≤ s R ∧ s R < R) (hr : ∀ R, Rstar < R → R0 ≤ r R ∧ r R < R)
    (hS0 : ∀ N, N < nStar → S N)
    (hD0 : ∀ R, R0 ≤ R → R ≤ Rstar → D R)
    (hC0 : ∀ j, R0 ≤ j → j < jStar → C j)
    (hBm : ∀ n, (∀ k, k ≤ n → S k) → Bm n)
    (hGr : ∀ n, (∀ k, k ≤ n → S k) → (∀ j, R0 ≤ j → 100 * j ^ 2 < n → C j) → Gr n)
    (hSstep : ∀ N, nStar ≤ N → Bm (N - 1) → Gr (N - 1) → D (Nat.sqrt N / 20) → S N)
    (hDstep : ∀ R, Rstar < R → D (s R) → D (r R) → Bm (4 * R ^ 2) → Gr (4 * R ^ 2) → D R)
    (hCstep : ∀ R, R0 ≤ R → jStar ≤ R → D R → Bm (R ^ 2) → C R) :
    (∀ N, S N) ∧ (∀ R, R0 ≤ R → D R ∧ C R) ∧ (∀ n, Bm n ∧ Gr n) := by
  have H := induction_closes S Bm Gr D C hR0 hn hs hr hS0 hD0 hC0 hBm hGr hSstep hDstep hCstep
  have hS : ∀ N, S N := fun N => (H N).1
  have hDC : ∀ R, R0 ≤ R → D R ∧ C R := fun R hR => (H (100 * R ^ 2)).2 R hR rfl
  exact ⟨hS, hDC, fun n => ⟨hBm n (fun k _ => hS k),
    hGr n (fun k _ => hS k) (fun j hj _ => (hDC j hj).2)⟩⟩

end Induction

/-! ## 3. First-mismatch budgets: covering the finite cutoffs -/

/-- Cutoff transfer: `δ ≤ J^{-(k+e)}` and `1 ≤ j ≤ J` give `j^k δ ≤ j^{-e}`. -/
theorem mismatch_cutoff {δ j J : ℝ} (k e : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J)
    (hδ : δ ≤ 1 / J ^ (k + e)) : j ^ k * δ ≤ 1 / j ^ e := by
  have hj0 : 0 < j := by linarith
  have hJ0 : 0 < J := by linarith
  have h1 : j ^ (k + e) ≤ J ^ (k + e) := pow_le_pow_left₀ hj0.le hjJ _
  have h2 : 1 / J ^ (k + e) ≤ 1 / j ^ (k + e) :=
    one_div_le_one_div_of_le (by positivity) h1
  calc j ^ k * δ ≤ j ^ k * (1 / j ^ (k + e)) :=
        mul_le_mul_of_nonneg_left (hδ.trans h2) (by positivity)
    _ = 1 / j ^ e := by rw [pow_add]; field_simp

/-- A splice at `n ≤ n_*`: first-mismatch bound `n (1-a) ≤ n^{-200}`. -/
theorem splice_mismatch {a : ℝ} {n nStar : ℕ} (hn : 1 ≤ n) (hnN : n ≤ nStar)
    (ha : 1 - a ≤ 1 / (nStar : ℝ) ^ 201) : (n : ℝ) * (1 - a) ≤ 1 / (n : ℝ) ^ 200 := by
  have h := mismatch_cutoff (δ := 1 - a) (j := (n : ℝ)) (J := (nStar : ℝ)) 1 200
    (by exact_mod_cast hn) (by exact_mod_cast hnN) (by simpa using ha)
  simpa using h

/-- A recorded comparison at `j ≤ j_*`: `j² (1-a) ≤ j^{-200}` per start. -/
theorem comparison_mismatch {a : ℝ} {j jStar : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ jStar)
    (ha : 1 - a ≤ 1 / (jStar : ℝ) ^ 202) : (j : ℝ) ^ 2 * (1 - a) ≤ 1 / (j : ℝ) ^ 200 :=
  mismatch_cutoff (δ := 1 - a) (j := (j : ℝ)) (J := (jStar : ℝ)) 2 200
    (by exact_mod_cast hj) (by exact_mod_cast hjJ) (by simpa using ha)

/-- Initial controller scales `1 ≤ R ≤ R_*`: `1 - a ≤ c R_*^{-16}` gives the comparison mismatch
budget `m (1-a) ≤ m^{-6}/2` for all `1 ≤ m ≤ 4R²` (the checked `mismatch_budget`). -/
theorem controller_mismatch {a c : ℝ} {R Rstar : ℕ} (hc : c ≤ 1 / 32768) (hc0 : 0 ≤ c)
    (hR : 1 ≤ R) (hRR : R ≤ Rstar) (ha : 1 - a ≤ c * ((Rstar : ℝ) ^ 16)⁻¹) {m : ℝ}
    (hm1 : 1 ≤ m) (hm : m ≤ 4 * (R : ℝ) ^ 2) : m * (1 - a) ≤ (m ^ 6)⁻¹ / 2 := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRR' : (R : ℝ) ≤ Rstar := by exact_mod_cast hRR
  have hR0 : (0 : ℝ) < R := by linarith
  have hinv : ((Rstar : ℝ) ^ 16)⁻¹ ≤ ((R : ℝ) ^ 16)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos hR0 16) (pow_le_pow_left₀ hR0.le hRR' 16)
  exact ORRW.InitialControllerScales.mismatch_budget hc hc0 hR1 hm1 hm
    (ha.trans (mul_le_mul_of_nonneg_left hinv hc0))

/-! ## 4. The single threshold `a_G` -/

/-- **A single `a_G < 1`.**  Given the analytic estimates for `a ∈ [a_step, 1]` (uniformly in `n`)
and the first-mismatch inputs, the choice
`a_G = max a_step (1 - min {c R_*^{-16}, n_*^{-201}, j_*^{-202}})` makes every estimate hold for
all `a ∈ [a_G, 1]`. -/
theorem exists_aG (S Bm Gr D C : ℝ → ℕ → Prop) {R0 Rstar nStar jStar : ℕ} {s r : ℕ → ℕ}
    (c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1 / 32768)
    (hR0 : 1 ≤ R0) (hRs : 1 ≤ Rstar) (hjs : 1 ≤ jStar) (hn : (20 * R0) ^ 2 ≤ nStar)
    (hs : ∀ R, Rstar < R → R0 ≤ s R ∧ s R < R) (hr : ∀ R, Rstar < R → R0 ≤ r R ∧ r R < R)
    -- first-mismatch inputs
    (hS_zero : ∀ a, S a 0)
    (hS0 : ∀ a, a ≤ 1 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (1 - a) ≤ 1 / (n : ℝ) ^ 200 → S a n)
    (hC0 : ∀ a, a ≤ 1 → ∀ j : ℕ, 1 ≤ j → (j : ℝ) ^ 2 * (1 - a) ≤ 1 / (j : ℝ) ^ 200 → C a j)
    (hD0 : ∀ a, a ≤ 1 → ∀ R : ℕ, R0 ≤ R →
      (∀ m : ℝ, 1 ≤ m → m ≤ 4 * (R : ℝ) ^ 2 → m * (1 - a) ≤ (m ^ 6)⁻¹ / 2) → D a R)
    -- analytic estimates for `a` close to one
    (aStep : ℝ) (hastep : aStep < 1)
    (hBm : ∀ a, aStep ≤ a → a ≤ 1 → ∀ n, (∀ k, k ≤ n → S a k) → Bm a n)
    (hGr : ∀ a, aStep ≤ a → a ≤ 1 → ∀ n, (∀ k, k ≤ n → S a k) →
      (∀ j, R0 ≤ j → 100 * j ^ 2 < n → C a j) → Gr a n)
    (hSstep : ∀ a, aStep ≤ a → a ≤ 1 → ∀ N, nStar ≤ N → Bm a (N - 1) → Gr a (N - 1) →
      D a (Nat.sqrt N / 20) → S a N)
    (hDstep : ∀ a, aStep ≤ a → a ≤ 1 → ∀ R, Rstar < R → D a (s R) → D a (r R) →
      Bm a (4 * R ^ 2) → Gr a (4 * R ^ 2) → D a R)
    (hCstep : ∀ a, aStep ≤ a → a ≤ 1 → ∀ R, R0 ≤ R → jStar ≤ R → D a R → Bm a (R ^ 2) → C a R) :
    ∃ aG : ℝ, 0 < aG ∧ aG < 1 ∧ ∀ a, aG ≤ a → a ≤ 1 →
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
  refine ⟨max (max aStep (1 / 2)) (1 - δ), ?_,
    max_lt (max_lt hastep (by norm_num)) (by linarith), ?_⟩
  · exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le
      ((le_max_right aStep (1 / 2)).trans (le_max_left _ _))
  intro a haG ha1
  have haStep : aStep ≤ a := (le_max_left aStep (1 / 2)).trans
    ((le_max_left _ _).trans haG)
  have hδa : 1 - a ≤ δ := by
    have := le_trans (le_max_right _ _) haG
    linarith
  have hδ1 : 1 - a ≤ c * ((Rstar : ℝ) ^ 16)⁻¹ := by
    rw [hδdef] at hδa; exact hδa.trans (min_le_left _ _)
  have hδ2 : 1 - a ≤ 1 / (nStar : ℝ) ^ 201 := by
    rw [hδdef] at hδa; exact hδa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : 1 - a ≤ 1 / (jStar : ℝ) ^ 202 := by
    rw [hδdef] at hδa; exact hδa.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine all_estimates (S a) (Bm a) (Gr a) (D a) (C a) hR0 hn hs hr ?_ ?_ ?_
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

end ORRW.ControllerInductionOrder

open ORRW.ControllerInductionOrder in
#print axioms splice_stage_le
open ORRW.ControllerInductionOrder in
#print axioms splice_scale_ge
open ORRW.ControllerInductionOrder in
#print axioms ceil_rpow_lt
open ORRW.ControllerInductionOrder in
#print axioms induction_closes
open ORRW.ControllerInductionOrder in
#print axioms all_estimates
open ORRW.ControllerInductionOrder in
#print axioms controller_mismatch
open ORRW.ControllerInductionOrder in
#print axioms exists_aG
