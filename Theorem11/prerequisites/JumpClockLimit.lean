import JumpCountSplice
import Mathlib.Analysis.PSeries

/-!
Task 29: the jump clock of the manuscript.

Section `Sequences`: purely real-analytic consequences of an almost-additive mean and
an almost-Pythagorean standard deviation.
 * `mean_dyadic`, `mean_all`: |a(i+j) - a i - a j| <= C (i+j)^0.06 gives a theta with
   |a n - n theta| <= D n^0.06.
 * `sd_dyadic`, `sd_all`: s(i+j) <= sqrt(s i^2 + s j^2) + C (i+j)^0.06 gives s n <= D sqrt n.

Section `Moments`: the L^2 clock splice (`ClockSplice`) feeds those lemmas.
 * `mean_splice`, `sd_splice`: the two splice inequalities for the ordered iid word.
 * `mean_var_bounds`: E C_n = n theta + O(n^0.06), Var C_n = O(n).

Section `AlmostSure`: Chebyshev and Borel-Cantelli along the squares, then monotonicity.
 * `jump_clock_limit`: C_n / n -> theta almost surely.

Section `InverseClock`: for theta > 0 the inverse-clock processes tau_{floor(nt)}/n
converge to t/theta locally uniformly (deterministic lemma `ClockPath.uniform`, and the
almost sure statement `jump_clock_inverse_limit`).

A change of type inside one cell is a genuine jump: `freshCount_snoc_type_change`.

Mathematical inputs that remain: the splice `ClockSplice T nu o C` (from
`jumpCountSplice`), an iid process realising the word law (`hlaw`), and theta > 0
(a/M <= theta in the manuscript) for the inverse clock.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical Topology

namespace ORRW.Theorem11.JumpClock

open ProposalArrays PathMaximum TypeSynchronization Coupling

/-! ### Elementary facts on `scale` -/

lemma scale_nonneg (n : ℕ) : 0 ≤ scale n := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma scale_mono {m n : ℕ} (h : m ≤ n) : scale m ≤ scale n :=
  Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by norm_num)

lemma scale_zero : scale 0 = 0 := by
  show ((0:ℕ):ℝ)^(0.06:ℝ) = 0
  rw [Nat.cast_zero]
  exact Real.zero_rpow (by norm_num)

lemma scale_two_pow (k : ℕ) : scale (2^k) = ((2:ℝ)^(0.06:ℝ))^k := by
  show (((2^k : ℕ) : ℝ))^(0.06:ℝ) = _
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2:ℝ) k,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]

lemma two_rpow_lt_two : (2:ℝ)^(0.06:ℝ) < 2 := by
  calc (2:ℝ)^(0.06:ℝ) < (2:ℝ)^(1:ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

lemma one_lt_two_rpow : 1 < (2:ℝ)^(0.06:ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)

lemma one_div_two_rpow_lt : 1 / (2:ℝ)^(0.06:ℝ) < 1 := by
  rw [div_lt_one (by positivity : (0:ℝ) < (2:ℝ)^(0.06:ℝ))]
  exact one_lt_two_rpow

lemma one_div_two_rpow_pos : 0 < 1 / (2:ℝ)^(0.06:ℝ) := by positivity

lemma scale_half {r n : ℕ} (h : 2 * r ≤ n) : scale r ≤ (1 / (2:ℝ)^(0.06:ℝ)) * scale n := by
  have h2 : (r:ℝ) ≤ (n:ℝ) / 2 := by
    have : (2 * r : ℝ) ≤ n := by exact_mod_cast h
    linarith
  calc scale r = (r:ℝ)^(0.06:ℝ) := rfl
    _ ≤ ((n:ℝ) / 2)^(0.06:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (by norm_num)
    _ = (n:ℝ)^(0.06:ℝ) / (2:ℝ)^(0.06:ℝ) := Real.div_rpow (Nat.cast_nonneg _) (by norm_num) _
    _ = (1 / (2:ℝ)^(0.06:ℝ)) * (n:ℝ)^(0.06:ℝ) := by ring

lemma scale_le_sqrt (n : ℕ) : scale n ≤ Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [scale_zero]; simp
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) (by norm_num)

lemma sqrt_two_pow (k : ℕ) : Real.sqrt ((2^k : ℕ) : ℝ) = (Real.sqrt 2)^k := by
  have h : ((Real.sqrt 2)^k)^2 = (2:ℝ)^k := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  rw [← h]
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)

lemma abs_add_le' (x y : ℝ) : |x + y| ≤ |x| + |y| :=
  abs_le.2 ⟨by linarith [neg_abs_le x, neg_abs_le y], by linarith [le_abs_self x, le_abs_self y]⟩

lemma abs_add_three' (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
  abs_le.2 ⟨by linarith [neg_abs_le x, neg_abs_le y, neg_abs_le z],
    by linarith [le_abs_self x, le_abs_self y, le_abs_self z]⟩

/-! ### Real sequences with almost additive mean -/

section Sequences

lemma mean_dyadic (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i j, |a (i+j) - a i - a j| ≤ C * scale (i+j)) :
    ∃ θ D0 : ℝ, 0 ≤ D0 ∧
      ∀ k : ℕ, |a (2^k) - ((2^k : ℕ) : ℝ) * θ| ≤ D0 * scale (2^k) := by
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = (2:ℝ)^(0.06:ℝ) := ⟨_, rfl⟩
  have hβ1 : 1 < β := by rw [hβdef]; exact one_lt_two_rpow
  have hβ2 : β < 2 := by rw [hβdef]; exact two_rpow_lt_two
  have hsc : ∀ k : ℕ, scale (2^k) = β^k := fun k => by rw [hβdef]; exact scale_two_pow k
  have hr : β / 2 < 1 := by linarith
  have hr0 : 0 < β / 2 := by linarith
  let b : ℕ → ℝ := fun k => a (2^k) / (2:ℝ)^k
  have hu : ∀ k, dist (b k) (b (k+1)) ≤ (C * (β/2)) * (β/2)^k := by
    intro k
    have hk : 2^(k+1) = 2^k + 2^k := by ring
    have hh := h (2^k) (2^k)
    rw [← hk] at hh
    have e : b k - b (k+1) = -(a (2^(k+1)) - a (2^k) - a (2^k)) / (2:ℝ)^(k+1) := by
      simp only [b]
      field_simp; ring
    have hpos2 : (0:ℝ) < (2:ℝ)^(k+1) := by positivity
    rw [Real.dist_eq, e, abs_div, abs_neg, abs_of_pos hpos2, div_le_iff₀ hpos2]
    calc |a (2^(k+1)) - a (2^k) - a (2^k)| ≤ C * scale (2^(k+1)) := hh
      _ = C * β^(k+1) := by rw [hsc]
      _ = C * (β/2) * (β/2)^k * (2:ℝ)^(k+1) := by field_simp; ring
  have hcs : CauchySeq b := cauchySeq_of_le_geometric (β/2) (C * (β/2)) hr hu
  obtain ⟨θ, hθ⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨θ, C * (β/2) / (1 - β/2), ?_, fun k => ?_⟩
  · exact div_nonneg (mul_nonneg hC hr0.le) (by linarith)
  · have hd := dist_le_of_le_geometric_of_tendsto (β/2) (C * (β/2)) hr hu hθ k
    rw [Real.dist_eq] at hd
    have hne : (2:ℝ)^k ≠ 0 := by positivity
    have e : a (2^k) - ((2^k:ℕ):ℝ) * θ = (2:ℝ)^k * (b k - θ) := by
      simp only [b]
      push_cast
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ)^k), hsc]
    have h2 : (2:ℝ)^k * (β/2)^k = β^k := by
      rw [← mul_pow]; congr 1; ring
    calc (2:ℝ)^k * |b k - θ|
        ≤ (2:ℝ)^k * (C * (β/2) * (β/2)^k / (1 - β/2)) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = C * (β/2) / (1 - β/2) * ((2:ℝ)^k * (β/2)^k) := by ring
      _ = C * (β/2) / (1 - β/2) * β^k := by rw [h2]

lemma mean_all (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i j, |a (i+j) - a i - a j| ≤ C * scale (i+j)) (θ D0 : ℝ) (hD0 : 0 ≤ D0)
    (hd : ∀ k : ℕ, |a (2^k) - ((2^k : ℕ) : ℝ) * θ| ≤ D0 * scale (2^k)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, |a n - (n:ℝ) * θ| ≤ D * scale n := by
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = 1 / (2:ℝ)^(0.06:ℝ) := ⟨_, rfl⟩
  have hq1 : q < 1 := by rw [hqdef]; exact one_div_two_rpow_lt
  have hq0 : 0 < q := by rw [hqdef]; exact one_div_two_rpow_pos
  have hne : 1 - q ≠ 0 := ne_of_gt (by linarith)
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (C + D0) / (1 - q) := ⟨_, rfl⟩
  have hDq : D * (1 - q) = C + D0 := by rw [hDdef]; exact div_mul_cancel₀ _ hne
  have hD0' : 0 ≤ D := by rw [hDdef]; exact div_nonneg (by linarith) (by linarith)
  have hDD : D0 ≤ D := by nlinarith [mul_nonneg hD0' hq0.le]
  have ha0 : a 0 = 0 := by
    have h00 := h 0 0
    rw [show (0:ℕ) + 0 = 0 from rfl, scale_zero, mul_zero] at h00
    have := abs_nonpos_iff.1 h00
    linarith
  refine ⟨D, hD0', fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ha0, scale_zero, Nat.cast_zero]; simp
    · have hn0 : n ≠ 0 := by omega
      obtain ⟨K, h1, h2⟩ : ∃ K : ℕ, 2^K ≤ n ∧ n < 2^(K+1) :=
        ⟨Nat.log 2 n, Nat.pow_log_le_self 2 hn0, Nat.lt_pow_succ_log_self (by norm_num) n⟩
      have hKpos : 0 < 2^K := pow_pos (by norm_num) K
      have h2' : n < 2 * 2^K := by rw [pow_succ] at h2; omega
      by_cases hr : n = 2^K
      · rw [hr]
        calc |a (2^K) - ((2^K : ℕ) : ℝ) * θ| ≤ D0 * scale (2^K) := hd K
          _ ≤ D * scale (2^K) := mul_le_mul_of_nonneg_right hDD (scale_nonneg _)
      · obtain ⟨r, hrdef⟩ : ∃ r : ℕ, r = n - 2^K := ⟨_, rfl⟩
        have hrpos : 0 < r := by omega
        have hrn : r < n := by omega
        have hsum : 2^K + r = n := by omega
        have hhalf : 2 * r ≤ n := by omega
        have hs := h (2^K) r
        rw [hsum] at hs
        have hK' := hd K
        have hr' := ih r hrn
        have hcast : ((2^K : ℕ) : ℝ) + (r:ℝ) = (n:ℝ) := by exact_mod_cast hsum
        have hsc1 : scale (2^K) ≤ scale n := scale_mono h1
        have hsc2 : scale r ≤ (1 / (2:ℝ)^(0.06:ℝ)) * scale n := scale_half hhalf
        rw [← hqdef] at hsc2
        have tri : |a n - (n:ℝ) * θ| ≤ |a n - a (2^K) - a r|
            + |a (2^K) - ((2^K : ℕ) : ℝ) * θ| + |a r - (r:ℝ) * θ| := by
          have e : a n - (n:ℝ) * θ = (a n - a (2^K) - a r)
              + (a (2^K) - ((2^K : ℕ) : ℝ) * θ) + (a r - (r:ℝ) * θ) := by
            rw [← hcast]; ring
          rw [e]
          exact abs_add_three' _ _ _
        have h3 : D0 * scale (2^K) ≤ D0 * scale n := mul_le_mul_of_nonneg_left hsc1 hD0
        have h4 : |a r - (r:ℝ) * θ| ≤ D * (q * scale n) :=
          hr'.trans (mul_le_mul_of_nonneg_left hsc2 hD0')
        have h5 : |a n - (n:ℝ) * θ| ≤ C * scale n + D0 * scale n + D * (q * scale n) := by
          linarith [hs, hK', h3, h4, tri]
        have h6 : C * scale n + D0 * scale n + D * (q * scale n) = D * scale n := by
          have : C + D0 + D * q = D := by linarith [hDq]
          calc C * scale n + D0 * scale n + D * (q * scale n)
              = (C + D0 + D * q) * scale n := by ring
            _ = D * scale n := by rw [this]
        linarith [h5, h6]

/-! ### Real sequences with almost Pythagorean standard deviation -/

lemma sqrt_add_sq_le {x y z : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt (x^2 + (y + z)^2) ≤ Real.sqrt (x^2 + y^2) + z := by
  have hS : (Real.sqrt (x^2 + y^2))^2 = x^2 + y^2 := Real.sq_sqrt (by positivity)
  have hy' : y ≤ Real.sqrt (x^2 + y^2) :=
    calc y = Real.sqrt (y^2) := (Real.sqrt_sq hy).symm
      _ ≤ Real.sqrt (x^2 + y^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg hz (sub_nonneg.2 hy')]

lemma sd_dyadic (s : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hs0 : ∀ n, 0 ≤ s n)
    (h : ∀ i j, s (i+j) ≤ Real.sqrt (s i ^ 2 + s j ^ 2) + C * scale (i+j)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, s (2^k) ≤ D * (Real.sqrt 2)^k := by
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = (2:ℝ)^(0.06:ℝ) := ⟨_, rfl⟩
  have hβ1 : 1 < β := by rw [hβdef]; exact one_lt_two_rpow
  have hsc : ∀ k : ℕ, scale (2^k) = β^k := fun k => by rw [hβdef]; exact scale_two_pow k
  have hβρ : β < Real.sqrt 2 := by
    rw [hβdef, Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hρ0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hρβ : Real.sqrt 2 - β ≠ 0 := ne_of_gt (by linarith)
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = C * β / (Real.sqrt 2 - β) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hEdef]; exact div_nonneg (mul_nonneg hC (by linarith)) (by linarith)
  have hE : E * (Real.sqrt 2 - β) = C * β := by rw [hEdef]; exact div_mul_cancel₀ _ hρβ
  have claim : ∀ k : ℕ, s (2^k) ≤ (s 1 + E) * (Real.sqrt 2)^k - E * β^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : 2^(k+1) = 2^k + 2^k := by ring
      have hh := h (2^k) (2^k)
      rw [← hk, hsc] at hh
      have hx := hs0 (2^k)
      have hsq : Real.sqrt (s (2^k) ^ 2 + s (2^k) ^ 2) = Real.sqrt 2 * s (2^k) := by
        rw [← two_mul, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_sq hx]
      rw [hsq] at hh
      have h1 : Real.sqrt 2 * s (2^k) ≤ Real.sqrt 2 * ((s 1 + E) * (Real.sqrt 2)^k - E * β^k) :=
        mul_le_mul_of_nonneg_left ih hρ0.le
      have h2 : Real.sqrt 2 * ((s 1 + E) * (Real.sqrt 2)^k - E * β^k) + C * β^(k+1)
          = (s 1 + E) * (Real.sqrt 2)^(k+1) - E * β^(k+1) := by
        linear_combination (-(β^k)) * hE
      linarith [hh, h1, h2]
  refine ⟨s 1 + E, add_nonneg (hs0 1) hE0, fun k => ?_⟩
  have := claim k
  have h3 : 0 ≤ E * β^k := mul_nonneg hE0 (pow_nonneg (by linarith) _)
  linarith

lemma sd_all (s : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hs0 : ∀ n, 0 ≤ s n) (hz : s 0 = 0)
    (h : ∀ i j, s (i+j) ≤ Real.sqrt (s i ^ 2 + s j ^ 2) + C * scale (i+j))
    (D0 : ℝ) (hD0 : 0 ≤ D0) (hd : ∀ k : ℕ, s (2^k) ≤ D0 * (Real.sqrt 2)^k) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ n : ℕ, s n ≤ D0 * Real.sqrt n + F * scale n := by
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = 1 / (2:ℝ)^(0.06:ℝ) := ⟨_, rfl⟩
  have hq1 : q < 1 := by rw [hqdef]; exact one_div_two_rpow_lt
  have hq0 : 0 < q := by rw [hqdef]; exact one_div_two_rpow_pos
  have hne : 1 - q ≠ 0 := ne_of_gt (by linarith)
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = C / (1 - q) := ⟨_, rfl⟩
  have hFq : F * (1 - q) = C := by rw [hFdef]; exact div_mul_cancel₀ _ hne
  have hF0 : 0 ≤ F := by rw [hFdef]; exact div_nonneg hC (by linarith)
  refine ⟨F, hF0, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hz, scale_zero]; simp
    · have hn0 : n ≠ 0 := by omega
      obtain ⟨K, h1, h2⟩ : ∃ K : ℕ, 2^K ≤ n ∧ n < 2^(K+1) :=
        ⟨Nat.log 2 n, Nat.pow_log_le_self 2 hn0, Nat.lt_pow_succ_log_self (by norm_num) n⟩
      have hKpos : 0 < 2^K := pow_pos (by norm_num) K
      have h2' : n < 2 * 2^K := by rw [pow_succ] at h2; omega
      have hKd : s (2^K) ≤ D0 * Real.sqrt ((2^K : ℕ) : ℝ) := by
        rw [sqrt_two_pow]; exact hd K
      by_cases hr : n = 2^K
      · rw [hr]
        have := mul_nonneg hF0 (scale_nonneg (2^K))
        linarith [hKd]
      · obtain ⟨r, hrdef⟩ : ∃ r : ℕ, r = n - 2^K := ⟨_, rfl⟩
        have hrpos : 0 < r := by omega
        have hrn : r < n := by omega
        have hsum : 2^K + r = n := by omega
        have hhalf : 2 * r ≤ n := by omega
        have hs := h (2^K) r
        rw [hsum] at hs
        have hr' := ih r hrn
        have hcast : ((2^K : ℕ) : ℝ) + (r:ℝ) = (n:ℝ) := by exact_mod_cast hsum
        have hsc2 : scale r ≤ q * scale n := by
          rw [hqdef]; exact scale_half hhalf
        have hx0 : 0 ≤ D0 * Real.sqrt ((2^K : ℕ) : ℝ) := mul_nonneg hD0 (Real.sqrt_nonneg _)
        have hy0 : 0 ≤ D0 * Real.sqrt (r:ℝ) := mul_nonneg hD0 (Real.sqrt_nonneg _)
        have hz0 : 0 ≤ F * scale r := mul_nonneg hF0 (scale_nonneg _)
        have hsq1 : s (2^K) ^ 2 ≤ (D0 * Real.sqrt ((2^K : ℕ) : ℝ))^2 :=
          pow_le_pow_left₀ (hs0 _) hKd 2
        have hsq2 : s r ^ 2 ≤ (D0 * Real.sqrt (r:ℝ) + F * scale r)^2 :=
          pow_le_pow_left₀ (hs0 _) hr' 2
        have step1 : Real.sqrt (s (2^K) ^ 2 + s r ^ 2)
            ≤ Real.sqrt ((D0 * Real.sqrt ((2^K : ℕ) : ℝ))^2
                + (D0 * Real.sqrt (r:ℝ) + F * scale r)^2) :=
          Real.sqrt_le_sqrt (by linarith)
        have step2 := sqrt_add_sq_le hx0 hy0 hz0
        have hxy : (D0 * Real.sqrt ((2^K : ℕ) : ℝ))^2 + (D0 * Real.sqrt (r:ℝ))^2
            = (D0 * Real.sqrt (n:ℝ))^2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), ← hcast]
          ring
        rw [hxy, Real.sqrt_sq (mul_nonneg hD0 (Real.sqrt_nonneg _))] at step2
        have h3 : F * scale r ≤ F * (q * scale n) := mul_le_mul_of_nonneg_left hsc2 hF0
        have h4 : F * (q * scale n) + C * scale n = F * scale n := by
          have : F * q + C = F := by linarith [hFq]
          calc F * (q * scale n) + C * scale n = (F * q + C) * scale n := by ring
            _ = F * scale n := by rw [this]
        linarith [hs, step1, step2, h3, h4]

end Sequences

/-! ### An L² toolbox on a finite probability space -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma fint_add (f g : Ω → ℝ) :
    ∫ ω, (f ω + g ω) ∂μ = ∫ ω, f ω ∂μ + ∫ ω, g ω ∂μ :=
  integral_add Integrable.of_finite Integrable.of_finite

lemma fint_sub (f g : Ω → ℝ) :
    ∫ ω, (f ω - g ω) ∂μ = ∫ ω, f ω ∂μ - ∫ ω, g ω ∂μ :=
  integral_sub Integrable.of_finite Integrable.of_finite

omit [Finite Ω] [MeasurableSingletonClass Ω] in
lemma fint_const (c : ℝ) : ∫ _ : Ω, c ∂μ = c := by
  rw [integral_const, measureReal_univ_eq_one, one_smul]

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
lemma fint_const_mul (c : ℝ) (f : Ω → ℝ) :
    ∫ ω, c * f ω ∂μ = c * ∫ ω, f ω ∂μ := integral_const_mul c f

lemma var_expand (f : Ω → ℝ) (c : ℝ) :
    ∫ ω, (f ω - c)^2 ∂μ = ∫ ω, f ω ^ 2 ∂μ - 2 * c * ∫ ω, f ω ∂μ + c^2 := by
  have e : (fun ω => (f ω - c)^2) = fun ω => (f ω ^ 2 - 2 * c * f ω) + c^2 := by
    funext ω; ring
  rw [e, fint_add, fint_sub, fint_const_mul, fint_const]

lemma sq_integral_le (f : Ω → ℝ) : (∫ ω, f ω ∂μ)^2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ ω, (f ω - ∫ ω', f ω' ∂μ)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [var_expand] at h0
  nlinarith [h0]

lemma var_le (f : Ω → ℝ) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂μ)^2 ∂μ ≤ ∫ ω, f ω ^ 2 ∂μ := by
  rw [var_expand]
  nlinarith [sq_nonneg (∫ ω, f ω ∂μ)]

lemma sq_le_of_forall {S A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → S ≤ (1 + l) * A + (1 + 1 / l) * B) :
    S ≤ (Real.sqrt A + Real.sqrt B)^2 := by
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = Real.sqrt A := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = Real.sqrt B := ⟨_, rfl⟩
  rw [← hadef, ← hbdef]
  have ha : a^2 = A := by rw [hadef]; exact Real.sq_sqrt hA
  have hb : b^2 = B := by rw [hbdef]; exact Real.sq_sqrt hB
  have ha0 : 0 ≤ a := by rw [hadef]; exact Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := by rw [hbdef]; exact Real.sqrt_nonneg _
  by_contra hlt
  push_neg at hlt
  have hε : 0 < S - (a + b)^2 := by linarith
  have hpos : 0 < 2 * (a + b + 1) := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (S - (a + b)^2) / (2 * (a + b + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact div_pos hε hpos
  have hδle : δ * (a + b) ≤ (S - (a + b)^2) / 2 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith [hε]
  obtain ⟨l, hldef⟩ : ∃ l : ℝ, l = (b + δ) / (a + δ) := ⟨_, rfl⟩
  have hl : 0 < l := by rw [hldef]; exact div_pos (by linarith) (by linarith)
  have h0 := h l hl
  rw [← ha, ← hb] at h0
  have h1 : l * a^2 ≤ (b + δ) * a := by
    rw [hldef, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < a + δ)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ b + δ) ha0) hδ0.le]
  have h2 : (1 / l) * b^2 ≤ (a + δ) * b := by
    have e : 1 / l = (a + δ) / (b + δ) := by rw [hldef, one_div_div]
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < b + δ)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ a + δ) hb0) hδ0.le]
  nlinarith [h0, h1, h2, hδle]

lemma l2_add_le (f g : Ω → ℝ) :
    Real.sqrt (∫ ω, (f ω + g ω)^2 ∂μ)
      ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) + Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hB : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have key : ∀ l : ℝ, 0 < l →
      ∫ ω, (f ω + g ω)^2 ∂μ ≤ (1 + l) * ∫ ω, f ω ^ 2 ∂μ + (1 + 1 / l) * ∫ ω, g ω ^ 2 ∂μ := by
    intro l hl
    have hl0 : l ≠ 0 := hl.ne'
    have pt : ∀ ω, (f ω + g ω)^2 ≤ (1 + l) * f ω ^ 2 + (1 + 1 / l) * g ω ^ 2 := by
      intro ω
      have e : (1 + l) * f ω ^ 2 + (1 + 1 / l) * g ω ^ 2 - (f ω + g ω)^2
          = (l * f ω - g ω)^2 / l := by
        field_simp
        ring
      have := div_nonneg (sq_nonneg (l * f ω - g ω)) hl.le
      linarith
    calc ∫ ω, (f ω + g ω)^2 ∂μ
        ≤ ∫ ω, ((1 + l) * f ω ^ 2 + (1 + 1 / l) * g ω ^ 2) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite pt
      _ = (1 + l) * ∫ ω, f ω ^ 2 ∂μ + (1 + 1 / l) * ∫ ω, g ω ^ 2 ∂μ := by
          rw [fint_add, fint_const_mul, fint_const_mul]
  have hS := sq_le_of_forall hA hB key
  have hnn : 0 ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) + Real.sqrt (∫ ω, g ω ^ 2 ∂μ) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.2 ⟨hnn, hS⟩

/-- A pointwise sum split `G = X + Y + Z` with `X`, `Y` independent: the centred L² norm of
`G` is at most the Pythagorean combination of those of `X`, `Y` plus the L² norm of
the remainder; and the means differ by at most the L² norm of the remainder. -/
lemma l2_decomp (X Y G : Ω → ℝ) (hind : IndepFun X Y μ) (a b g : ℝ)
    (ha : ∫ ω, X ω ∂μ = a) (hb : ∫ ω, Y ω ∂μ = b) (hg : ∫ ω, G ω ∂μ = g) :
    Real.sqrt (∫ ω, (G ω - g)^2 ∂μ)
        ≤ Real.sqrt ((∫ ω, (X ω - a)^2 ∂μ) + ∫ ω, (Y ω - b)^2 ∂μ)
          + Real.sqrt (∫ ω, (G ω - X ω - Y ω)^2 ∂μ) ∧
      |g - a - b| ≤ Real.sqrt (∫ ω, (G ω - X ω - Y ω)^2 ∂μ) := by
  have hζ : ∫ ω, (G ω - X ω - Y ω) ∂μ = g - a - b := by
    rw [fint_sub μ (fun ω => G ω - X ω) Y, fint_sub μ G X, ha, hb, hg]
  have hX0 : ∫ ω, (X ω - a) ∂μ = 0 := by rw [fint_sub, fint_const, ha]; ring
  have hY0 : ∫ ω, (Y ω - b) ∂μ = 0 := by rw [fint_sub, fint_const, hb]; ring
  have hind' := hind.comp (φ := fun x : ℝ => x - a) (ψ := fun y : ℝ => y - b)
    (continuous_id.sub continuous_const).measurable
    (continuous_id.sub continuous_const).measurable
  have hcross : ∫ ω, (X ω - a) * (Y ω - b) ∂μ = 0 := by
    have hc : ∫ ω, (X ω - a) * (Y ω - b) ∂μ
        = (∫ ω, (X ω - a) ∂μ) * ∫ ω, (Y ω - b) ∂μ :=
      hind'.integral_mul_of_integrable Integrable.of_finite Integrable.of_finite
    rw [hc, hX0, zero_mul]
  have hf2 : ∫ ω, ((X ω - a) + (Y ω - b))^2 ∂μ
      = (∫ ω, (X ω - a)^2 ∂μ) + ∫ ω, (Y ω - b)^2 ∂μ := by
    have e : (fun ω => ((X ω - a) + (Y ω - b))^2)
        = fun ω => ((X ω - a)^2 + (Y ω - b)^2) + 2 * ((X ω - a) * (Y ω - b)) := by
      funext ω; ring
    rw [e, fint_add, fint_add, fint_const_mul, hcross]
    ring
  have hv : ∫ ω, ((G ω - X ω - Y ω) - (g - a - b))^2 ∂μ ≤ ∫ ω, (G ω - X ω - Y ω)^2 ∂μ := by
    rw [← hζ]
    exact var_le μ (fun ω => G ω - X ω - Y ω)
  refine ⟨?_, ?_⟩
  · have e : (fun ω => (G ω - g)^2)
        = fun ω => (((X ω - a) + (Y ω - b)) + ((G ω - X ω - Y ω) - (g - a - b)))^2 := by
      funext ω; ring
    rw [e]
    have := l2_add_le μ (fun ω => (X ω - a) + (Y ω - b))
      (fun ω => (G ω - X ω - Y ω) - (g - a - b))
    rw [hf2] at this
    have h2 := Real.sqrt_le_sqrt hv
    linarith
  · rw [← hζ]
    exact Real.abs_le_sqrt (sq_integral_le μ (fun ω => G ω - X ω - Y ω))

end Moments

/-! ### Integrals over a product against one factor -/

lemma integral_fst' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : α → ℝ) :
    ∫ z : α × β, f z.1 ∂μ.prod ν = ∫ x, f x ∂μ := by
  have h := integral_map (f := f) (measurable_fst.aemeasurable (μ := μ.prod ν))
    (measurable_of_countable f).aestronglyMeasurable
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h.symm

lemma integral_snd' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : β → ℝ) :
    ∫ z : α × β, f z.2 ∂μ.prod ν = ∫ x, f x ∂ν := by
  have h := integral_map (f := f) (measurable_snd.aemeasurable (μ := μ.prod ν))
    (measurable_of_countable f).aestronglyMeasurable
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h.symm

/-! ### Mean and variance of the jump count on the ordered word -/

section Concrete

variable {G I L : Type*} [AddCommGroup G]
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
variable (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (o : I)

noncomputable def meanCount (n : ℕ) : ℝ :=
  ∫ w : Word I L n, freshCount T o (List.ofFn w) ∂words ν n

noncomputable def varCount (n : ℕ) : ℝ :=
  ∫ w : Word I L n, (freshCount T o (List.ofFn w) - meanCount T ν o n)^2 ∂words ν n

noncomputable def sdCount (n : ℕ) : ℝ := Real.sqrt (varCount T ν o n)

omit [Fintype I] [Fintype L] [MeasurableSingletonClass L] [IsProbabilityMeasure ν] in
lemma varCount_nonneg (n : ℕ) : 0 ≤ varCount T ν o n :=
  integral_nonneg (fun _ => sq_nonneg _)

omit [Fintype I] [Fintype L] [MeasurableSingletonClass L] [IsProbabilityMeasure ν] in
lemma sdCount_sq (n : ℕ) : sdCount T ν o n ^ 2 = varCount T ν o n :=
  Real.sq_sqrt (varCount_nonneg T ν o n)

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma freshCount_nil : freshCount T o [] = 0 := by
  simp [freshCount, jumpCount]

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma freshCount_nonneg (w : List (Rows I L)) : 0 ≤ freshCount T o w := by
  unfold freshCount; positivity

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma freshCount_le_length (w : List (Rows I L)) : freshCount T o w ≤ w.length := by
  unfold freshCount
  exact_mod_cast jumpCount_le_length T (0, o, ∅) w

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma freshCount_snoc (u : List (Rows I L)) (r : Rows I L) :
    freshCount T o (u ++ [r]) = freshCount T o u
      + (jump (vertex (run T (0, o, ∅) u)) (vertex (tick T r (run T (0, o, ∅) u))) : ℝ) := by
  simp [freshCount, jumpCount_append, jumpCount]

lemma jump_le_one {V : Type*} (x y : V) : jump x y ≤ 1 := by
  unfold jump; split_ifs <;> simp

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma freshCount_snoc_le (u : List (Rows I L)) (r : Rows I L) :
    freshCount T o u ≤ freshCount T o (u ++ [r]) ∧
      freshCount T o (u ++ [r]) ≤ freshCount T o u + 1 := by
  rw [freshCount_snoc]
  have h0 : (0:ℝ) ≤ (jump (vertex (run T (0, o, ∅) u))
    (vertex (tick T r (run T (0, o, ∅) u))) : ℝ) := Nat.cast_nonneg _
  have h1 : (jump (vertex (run T (0, o, ∅) u))
    (vertex (tick T r (run T (0, o, ∅) u))) : ℝ) ≤ 1 := by exact_mod_cast jump_le_one _ _
  constructor <;> linarith

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
/-- A change of type inside the same cell is a genuine jump of the count. -/
lemma freshCount_snoc_type_change (u : List (Rows I L)) (r : Rows I L) {x : G} {i j : I}
    (hi : vertex (run T (0, o, ∅) u) = (x, i))
    (hj : vertex (tick T r (run T (0, o, ∅) u)) = (x, j)) (hij : i ≠ j) :
    freshCount T o (u ++ [r]) = freshCount T o u + 1 := by
  rw [freshCount_snoc, hi, hj, jump_sameCell hij, Nat.cast_one]

lemma mean_splice (C : ℝ) (hC : ClockSplice T ν o C) (i j : ℕ) :
    |meanCount T ν o (i+j) - meanCount T ν o i - meanCount T ν o j| ≤ C * scale (i+j) := by
  have hind : IndepFun (fun z : Word I L i × Word I L j => freshCount T o (List.ofFn z.1))
      (fun z : Word I L i × Word I L j => freshCount T o (List.ofFn z.2))
      ((words ν i).prod (words ν j)) :=
    (hC i j).1.comp (φ := fun u : Word I L i => freshCount T o (List.ofFn u))
      (ψ := fun r : ℝ => r) (measurable_of_countable _) measurable_id'
  have e1 : ∫ z : Word I L i × Word I L j, freshCount T o (List.ofFn z.1)
      ∂(words ν i).prod (words ν j) = meanCount T ν o i :=
    integral_fst' (words ν i) (words ν j) (fun u => freshCount T o (List.ofFn u))
  have e2 : ∫ z : Word I L i × Word I L j, freshCount T o (List.ofFn z.2)
      ∂(words ν i).prod (words ν j) = meanCount T ν o j :=
    integral_snd' (words ν i) (words ν j) (fun u => freshCount T o (List.ofFn u))
  have e3 : ∫ z : Word I L i × Word I L j,
      freshCount T o (List.ofFn z.1 ++ List.ofFn z.2) ∂(words ν i).prod (words ν j)
        = meanCount T ν o (i+j) :=
    (wordIntegral ν i j (freshCount T o)).symm
  have key := (l2_decomp ((words ν i).prod (words ν j))
    (fun z : Word I L i × Word I L j => freshCount T o (List.ofFn z.1))
    (fun z : Word I L i × Word I L j => freshCount T o (List.ofFn z.2))
    (fun z : Word I L i × Word I L j => freshCount T o (List.ofFn z.1 ++ List.ofFn z.2))
    hind _ _ _ e1 e2 e3).2
  have hz : Real.sqrt (∫ z : Word I L i × Word I L j,
      (freshCount T o (List.ofFn z.1 ++ List.ofFn z.2) - freshCount T o (List.ofFn z.1)
        - freshCount T o (List.ofFn z.2))^2 ∂(words ν i).prod (words ν j))
      ≤ C * scale (i+j) := (hC i j).2.2
  exact key.trans hz

lemma sd_splice (C : ℝ) (hC : ClockSplice T ν o C) (i j : ℕ) :
    sdCount T ν o (i+j)
      ≤ Real.sqrt (sdCount T ν o i ^ 2 + sdCount T ν o j ^ 2) + C * scale (i+j) := by
  have hind : IndepFun (fun z : Word I L i × Word I L j => freshCount T o (List.ofFn z.1))
      (fun z : Word I L i × Word I L j => freshCount T o (List.ofFn z.2))
      ((words ν i).prod (words ν j)) :=
    (hC i j).1.comp (φ := fun u : Word I L i => freshCount T o (List.ofFn u))
      (ψ := fun r : ℝ => r) (measurable_of_countable _) measurable_id'
  have e1 : ∫ z : Word I L i × Word I L j, freshCount T o (List.ofFn z.1)
      ∂(words ν i).prod (words ν j) = meanCount T ν o i :=
    integral_fst' (words ν i) (words ν j) (fun u => freshCount T o (List.ofFn u))
  have e2 : ∫ z : Word I L i × Word I L j, freshCount T o (List.ofFn z.2)
      ∂(words ν i).prod (words ν j) = meanCount T ν o j :=
    integral_snd' (words ν i) (words ν j) (fun u => freshCount T o (List.ofFn u))
  have e3 : ∫ z : Word I L i × Word I L j,
      freshCount T o (List.ofFn z.1 ++ List.ofFn z.2) ∂(words ν i).prod (words ν j)
        = meanCount T ν o (i+j) :=
    (wordIntegral ν i j (freshCount T o)).symm
  have e4 : ∫ z : Word I L i × Word I L j,
      (freshCount T o (List.ofFn z.1) - meanCount T ν o i)^2 ∂(words ν i).prod (words ν j)
        = varCount T ν o i :=
    integral_fst' (words ν i) (words ν j)
      (fun u => (freshCount T o (List.ofFn u) - meanCount T ν o i)^2)
  have e5 : ∫ z : Word I L i × Word I L j,
      (freshCount T o (List.ofFn z.2) - meanCount T ν o j)^2 ∂(words ν i).prod (words ν j)
        = varCount T ν o j :=
    integral_snd' (words ν i) (words ν j)
      (fun u => (freshCount T o (List.ofFn u) - meanCount T ν o j)^2)
  have e6 : ∫ z : Word I L i × Word I L j,
      (freshCount T o (List.ofFn z.1 ++ List.ofFn z.2) - meanCount T ν o (i+j))^2
        ∂(words ν i).prod (words ν j) = varCount T ν o (i+j) :=
    (wordIntegral ν i j (fun l => (freshCount T o l - meanCount T ν o (i+j))^2)).symm
  have key := (l2_decomp ((words ν i).prod (words ν j))
    (fun z : Word I L i × Word I L j => freshCount T o (List.ofFn z.1))
    (fun z : Word I L i × Word I L j => freshCount T o (List.ofFn z.2))
    (fun z : Word I L i × Word I L j => freshCount T o (List.ofFn z.1 ++ List.ofFn z.2))
    hind _ _ _ e1 e2 e3).1
  have hz : Real.sqrt (∫ z : Word I L i × Word I L j,
      (freshCount T o (List.ofFn z.1 ++ List.ofFn z.2) - freshCount T o (List.ofFn z.1)
        - freshCount T o (List.ofFn z.2))^2 ∂(words ν i).prod (words ν j))
      ≤ C * scale (i+j) := (hC i j).2.2
  rw [e6, e4, e5] at key
  rw [sdCount_sq, sdCount_sq]
  exact (key.trans (add_le_add_left hz _) : _)

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma freshCount_word_zero (w : Word I L 0) : freshCount T o (List.ofFn w) = 0 := by
  simp [freshCount, jumpCount]

omit [Fintype I] [Fintype L] [MeasurableSingletonClass L] [IsProbabilityMeasure ν] in
lemma meanCount_zero : meanCount T ν o 0 = 0 := by
  simp [meanCount, freshCount_word_zero, freshCount_nil]

omit [Fintype I] [Fintype L] [MeasurableSingletonClass L] [IsProbabilityMeasure ν] in
lemma varCount_zero : varCount T ν o 0 = 0 := by
  simp [varCount, meanCount_zero, freshCount_word_zero, freshCount_nil]

omit [Fintype I] [Fintype L] [MeasurableSingletonClass L] [IsProbabilityMeasure ν] in
lemma sdCount_zero : sdCount T ν o 0 = 0 := by
  simp [sdCount, varCount_zero]

/-- The mean jump count is `n θ + O(n^0.06)` and the variance is `O(n)`. -/
theorem mean_var_bounds (C : ℝ) (hC0 : 0 ≤ C) (hC : ClockSplice T ν o C) :
    ∃ θ D : ℝ, 0 ≤ D ∧
      (∀ n : ℕ, |meanCount T ν o n - (n:ℝ) * θ| ≤ D * scale n) ∧
      (∀ n : ℕ, varCount T ν o n ≤ D * n) := by
  obtain ⟨θ, D0, hD0, hd⟩ := mean_dyadic (meanCount T ν o) C hC0 (mean_splice T ν o C hC)
  obtain ⟨Dm, hDm0, hDm⟩ := mean_all (meanCount T ν o) C hC0 (mean_splice T ν o C hC) θ D0 hD0 hd
  have hs0 : ∀ n, 0 ≤ sdCount T ν o n := fun n => Real.sqrt_nonneg _
  obtain ⟨Ds, hDs0, hDs⟩ := sd_dyadic (sdCount T ν o) C hC0 hs0 (sd_splice T ν o C hC)
  obtain ⟨F, hF0, hF⟩ := sd_all (sdCount T ν o) C hC0 hs0 (sdCount_zero T ν o)
    (sd_splice T ν o C hC) Ds hDs0 hDs
  refine ⟨θ, max Dm ((Ds + F)^2), le_trans (sq_nonneg _) (le_max_right _ _),
    fun n => (hDm n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (scale_nonneg _)),
    fun n => ?_⟩
  have h1 : sdCount T ν o n ≤ (Ds + F) * Real.sqrt n := by
    have := hF n
    have h2 : F * scale n ≤ F * Real.sqrt n := mul_le_mul_of_nonneg_left (scale_le_sqrt n) hF0
    linarith
  have h2 : sdCount T ν o n ^ 2 ≤ ((Ds + F) * Real.sqrt n)^2 :=
    pow_le_pow_left₀ (hs0 n) h1 2
  rw [sdCount_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))

end Concrete

/-! ### Almost sure convergence of `C_n / n` -/

section AlmostSure

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma cheb (Y : Ω → ℝ) (hY : Integrable (fun ω => Y ω ^ 2) P) (c : ℝ) (hc : 0 < c) :
    c^2 * P.real {ω | c ≤ |Y ω|} ≤ ∫ ω, Y ω ^ 2 ∂P := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => Y ω ^ 2)
    (ae_of_all _ fun ω => sq_nonneg (Y ω)) hY (c^2)
  have hset : {ω | c^2 ≤ Y ω ^ 2} = {ω | c ≤ |Y ω|} := by
    ext ω
    simp only [mem_setOf_eq]
    constructor
    · intro h'
      by_contra hlt
      push_neg at hlt
      nlinarith [abs_nonneg (Y ω), sq_abs (Y ω),
        mul_pos (sub_pos.2 hlt) (by linarith [abs_nonneg (Y ω)] : 0 < c + |Y ω|)]
    · intro h'
      nlinarith [sq_abs (Y ω),
        mul_nonneg (sub_nonneg.2 h') (by linarith [abs_nonneg (Y ω)] : 0 ≤ |Y ω| + c)]
  rw [hset] at h
  exact h

lemma integrable_sq_sub (f : Ω → ℝ) (hf : Measurable f) (B : ℝ)
    (hB : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B) (c : ℝ) :
    Integrable (fun ω => (f ω - c)^2) P := by
  refine Integrable.mono' (integrable_const ((B + |c|)^2))
    ((hf.sub measurable_const).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h0 := hB ω
  have hb : |f ω - c| ≤ B + |c| :=
    abs_le.2 ⟨by linarith [le_abs_self c, h0.1, h0.2],
      by linarith [neg_abs_le c, h0.2]⟩
  calc (f ω - c)^2 = |f ω - c|^2 := (sq_abs _).symm
    _ ≤ (B + |c|)^2 := pow_le_pow_left₀ (abs_nonneg _) hb 2

/-- Chebyshev along the squares and Borel-Cantelli: the centred counts are eventually
below `ε n` on every subsequence `n = (k+1)^2`. -/
lemma dev_ae (C : ℕ → Ω → ℝ) (M : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hmeas : ∀ n, Measurable (C n)) (hbd : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ n)
    (hvar : ∀ n, ∫ ω, (C n ω - M n)^2 ∂P ≤ D * n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |C ((k+1)^2) ω - M ((k+1)^2)| < ε * (((k+1)^2 : ℕ) : ℝ) := by
  let s : ℕ → Set Ω := fun k =>
    {ω | ε * (((k+1)^2 : ℕ) : ℝ) ≤ |C ((k+1)^2) ω - M ((k+1)^2)|}
  have hb : ∀ k : ℕ, P (s k) ≤ ENNReal.ofReal (D / ε^2 * (1 / ((k:ℝ) + 1)^2)) := by
    intro k
    have hN : (0:ℝ) < (((k+1)^2 : ℕ) : ℝ) := by positivity
    have hc : 0 < ε * (((k+1)^2 : ℕ) : ℝ) := mul_pos hε hN
    have hint : Integrable (fun ω => (C ((k+1)^2) ω - M ((k+1)^2))^2) P :=
      integrable_sq_sub P (C ((k+1)^2)) (hmeas _) (((k+1)^2 : ℕ) : ℝ) (hbd _) (M ((k+1)^2))
    have h1 := cheb P (fun ω => C ((k+1)^2) ω - M ((k+1)^2)) hint _ hc
    have h2 := hvar ((k+1)^2)
    have hq : (ε * (((k+1)^2 : ℕ) : ℝ))^2 * P.real (s k) ≤ D * (((k+1)^2 : ℕ) : ℝ) :=
      h1.trans h2
    push_cast at hq
    rw [← ofReal_measureReal (measure_ne_top P (s k))]
    apply ENNReal.ofReal_le_ofReal
    have hu : 0 < ((k:ℝ) + 1) := by positivity
    have e : D / ε^2 * (1 / ((k:ℝ) + 1)^2) = D * ((k:ℝ) + 1)^2 / (ε * ((k:ℝ) + 1)^2)^2 := by
      field_simp; ring
    have hden : 0 < (ε * ((k:ℝ) + 1)^2)^2 := by positivity
    rw [e, le_div_iff₀ hden]
    linarith [hq]
  have hsum : Summable (fun k : ℕ => D / ε^2 * (1 / ((k:ℝ) + 1)^2)) := by
    have h0 : Summable (fun k : ℕ => 1 / ((k:ℝ) + 1)^2) := by
      have := (summable_nat_add_iff 1).2
        ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num))
      simpa [Nat.cast_add, Nat.cast_one] using this
    exact h0.mul_left _
  have hnn : ∀ k : ℕ, 0 ≤ D / ε^2 * (1 / ((k:ℝ) + 1)^2) := fun k =>
    mul_nonneg (div_nonneg hD (sq_nonneg _)) (by positivity)
  have hne : ∑' k, P (s k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact ENNReal.ofReal_ne_top
  have h0 : P (limsup s atTop) = 0 := measure_limsup_atTop_eq_zero hne
  have h3 : ∀ᵐ ω ∂P, ω ∉ limsup s atTop := measure_zero_iff_ae_nmem.1 h0
  filter_upwards [h3] with ω hω
  rw [mem_limsup_iff_frequently_mem] at hω
  have h4 := not_frequently.1 hω
  filter_upwards [h4] with k hk
  simpa [s, not_le] using hk

lemma scale_div_tendsto : Tendsto (fun n : ℕ => scale n / (n:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x ^ (-(0.94:ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 := h.comp tendsto_natCast_atTop_atTop
  refine Tendsto.congr' ?_ h2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  show (n:ℝ) ^ (-(0.94:ℝ)) = scale n / (n:ℝ)
  rw [show (-(0.94:ℝ)) = (0.06:ℝ) - 1 by norm_num, Real.rpow_sub_one hn']

lemma tendsto_squares (C : ℕ → Ω → ℝ) (θ D : ℝ) (hD : 0 ≤ D)
    (hmeas : ∀ n, Measurable (C n)) (hbd : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ n)
    (hmean : ∀ n : ℕ, |∫ ω, C n ω ∂P - (n:ℝ) * θ| ≤ D * scale n)
    (hvar : ∀ n : ℕ, ∫ ω, (C n ω - ∫ ω', C n ω' ∂P)^2 ∂P ≤ D * n) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => C (k^2) ω / ((k:ℝ))^2) atTop (𝓝 θ) := by
  have hae : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k : ℕ in atTop,
      |C ((k+1)^2) ω - ∫ ω', C ((k+1)^2) ω' ∂P|
        < (1 / ((m:ℝ) + 1)) * (((k+1)^2 : ℕ) : ℝ) :=
    ae_all_iff.2 fun m =>
      dev_ae P C (fun n => ∫ ω', C n ω' ∂P) D hD hmeas hbd hvar _ (by positivity)
  filter_upwards [hae] with ω hω
  have hg : Tendsto (fun k : ℕ => C ((k+1)^2) ω / (((k+1)^2 : ℕ) : ℝ)) atTop (𝓝 θ) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hη)
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hω m)
    have hsq : Tendsto (fun k : ℕ => scale ((k+1)^2) / (((k+1)^2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      scale_div_tendsto.comp ((tendsto_pow_atTop (two_ne_zero)).comp (tendsto_add_atTop_nat 1))
    have h2 : ∀ᶠ k : ℕ in atTop,
        D * (scale ((k+1)^2) / (((k+1)^2 : ℕ) : ℝ)) < η / 2 := by
      have := hsq.const_mul D
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds (half_pos hη))
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 h2
    refine ⟨max N1 N2, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hNpos : (0:ℝ) < (((k+1)^2 : ℕ) : ℝ) := by positivity
    have hA := hN1 k (le_trans (le_max_left _ _) hk)
    have hB := hN2 k (le_trans (le_max_right _ _) hk)
    have hmk := hmean ((k+1)^2)
    obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (((k+1)^2 : ℕ) : ℝ) := ⟨_, rfl⟩
    obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∫ ω', C ((k+1)^2) ω' ∂P := ⟨_, rfl⟩
    rw [← hNdef] at hNpos hA hB hmk ⊢
    rw [← hMdef] at hA hmk
    have hN0 : N ≠ 0 := hNpos.ne'
    have e : C ((k+1)^2) ω / N - θ = (C ((k+1)^2) ω - M) / N + (M - N * θ) / N := by
      field_simp
    rw [e]
    refine lt_of_le_of_lt (abs_add_le' _ _) ?_
    rw [abs_div, abs_div, abs_of_pos hNpos]
    have h1 : |C ((k+1)^2) ω - M| / N < η / 2 := by
      rw [div_lt_iff₀ hNpos]
      calc |C ((k+1)^2) ω - M| < 1 / ((m:ℝ) + 1) * N := hA
        _ ≤ η / 2 * N := mul_le_mul_of_nonneg_right hm.le hNpos.le
    have h2' : |M - N * θ| / N ≤ D * (scale ((k+1)^2) / N) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hmk hNpos.le
    linarith
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  exact Tendsto.congr (fun k => by simp) hg

lemma tendsto_sqrt_nat : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b * b, fun _ hn => Nat.le_sqrt.2 hn⟩

/-- A nondecreasing nonnegative sequence whose values along the squares have the right
limit has the right limit (the squares are never more than a factor `1 + O(1/k)` apart). -/
lemma tendsto_of_squares (c : ℕ → ℝ) (hmono : ∀ n, c n ≤ c (n+1)) (hnn : ∀ n, 0 ≤ c n)
    (θ : ℝ) (h : Tendsto (fun k : ℕ => c (k^2) / ((k:ℝ))^2) atTop (𝓝 θ)) :
    Tendsto (fun n : ℕ => c n / (n:ℝ)) atTop (𝓝 θ) := by
  have hm : Monotone c := monotone_nat_of_le_succ hmono
  have hf1 : Tendsto (fun n : ℕ => c ((Nat.sqrt n)^2) / ((Nat.sqrt n : ℕ) : ℝ)^2) atTop (𝓝 θ) :=
    h.comp tendsto_sqrt_nat
  have hf2 : Tendsto
      (fun n : ℕ => c ((Nat.sqrt n + 1)^2) / (((Nat.sqrt n + 1 : ℕ)) : ℝ)^2) atTop (𝓝 θ) :=
    ((Filter.tendsto_add_atTop_iff_nat 1).2 h).comp tendsto_sqrt_nat
  have hr1 : Tendsto (fun k : ℕ => ((k:ℝ) / ((k:ℝ) + 1))^2) atTop (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop (1:ℝ)).pow 2
    simpa using this
  have hr2 : Tendsto (fun k : ℕ => (((k:ℝ) + 1) / (k:ℝ))^2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (1:ℝ) + 1 / (k:ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    have h3 : Tendsto (fun k : ℕ => ((1:ℝ) + 1 / (k:ℝ))^2) atTop (𝓝 1) := by
      simpa using h1.pow 2
    refine Tendsto.congr' ?_ h3
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    have : (1:ℝ) + 1 / (k:ℝ) = ((k:ℝ) + 1) / (k:ℝ) := by
      field_simp
    rw [this]
  have hg : Tendsto (fun n : ℕ => c ((Nat.sqrt n)^2) / ((Nat.sqrt n : ℕ) : ℝ)^2
      * (((Nat.sqrt n : ℕ) : ℝ) / (((Nat.sqrt n : ℕ) : ℝ) + 1))^2) atTop (𝓝 θ) := by
    have := hf1.mul (hr1.comp tendsto_sqrt_nat)
    rwa [mul_one] at this
  have hh : Tendsto (fun n : ℕ => c ((Nat.sqrt n + 1)^2) / (((Nat.sqrt n + 1 : ℕ)) : ℝ)^2
      * ((((Nat.sqrt n : ℕ) : ℝ) + 1) / ((Nat.sqrt n : ℕ) : ℝ))^2) atTop (𝓝 θ) := by
    have := hf2.mul (hr2.comp tendsto_sqrt_nat)
    rwa [mul_one] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hk1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
    have hk2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hk3 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hkR : (1:ℝ) ≤ ((Nat.sqrt n : ℕ) : ℝ) := Nat.one_le_cast.2 hk1
    have hnpos : (0:ℝ) < (n:ℝ) := Nat.cast_pos.2 (by omega)
    have hk3R : (n:ℝ) ≤ (((Nat.sqrt n : ℕ) : ℝ) + 1)^2 := by
      have : (n:ℝ) < (((Nat.sqrt n + 1) * (Nat.sqrt n + 1) : ℕ) : ℝ) := by exact_mod_cast hk3
      push_cast at this
      nlinarith
    have hk0 : ((Nat.sqrt n : ℕ) : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hk0' : ((Nat.sqrt n : ℕ) : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
    have hle : (Nat.sqrt n)^2 ≤ n := by rw [pow_two]; exact hk2
    calc c ((Nat.sqrt n)^2) / ((Nat.sqrt n : ℕ) : ℝ)^2
          * (((Nat.sqrt n : ℕ) : ℝ) / (((Nat.sqrt n : ℕ) : ℝ) + 1))^2
        = c ((Nat.sqrt n)^2) / (((Nat.sqrt n : ℕ) : ℝ) + 1)^2 := by
          field_simp
      _ ≤ c ((Nat.sqrt n)^2) / (n:ℝ) :=
          div_le_div_of_nonneg_left (hnn _) hnpos hk3R
      _ ≤ c n / (n:ℝ) := div_le_div_of_nonneg_right (hm hle) hnpos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hk1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
    have hk2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hk3 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hkR : (1:ℝ) ≤ ((Nat.sqrt n : ℕ) : ℝ) := Nat.one_le_cast.2 hk1
    have hnpos : (0:ℝ) < (n:ℝ) := Nat.cast_pos.2 (by omega)
    have hk2R : ((Nat.sqrt n : ℕ) : ℝ)^2 ≤ (n:ℝ) := by
      have : (((Nat.sqrt n * Nat.sqrt n : ℕ)) : ℝ) ≤ (n:ℝ) := by exact_mod_cast hk2
      push_cast at this
      nlinarith
    have hk0 : ((Nat.sqrt n : ℕ) : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hk0' : ((Nat.sqrt n : ℕ) : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
    have hup : n ≤ (Nat.sqrt n + 1)^2 := by rw [pow_two]; exact hk3.le
    have hkpos : (0:ℝ) < ((Nat.sqrt n : ℕ) : ℝ)^2 := by positivity
    calc c n / (n:ℝ) ≤ c ((Nat.sqrt n + 1)^2) / (n:ℝ) :=
          div_le_div_of_nonneg_right (hm hup) hnpos.le
      _ ≤ c ((Nat.sqrt n + 1)^2) / ((Nat.sqrt n : ℕ) : ℝ)^2 :=
          div_le_div_of_nonneg_left (hnn _) hkpos hk2R
      _ = c ((Nat.sqrt n + 1)^2) / (((Nat.sqrt n + 1 : ℕ)) : ℝ)^2
          * ((((Nat.sqrt n : ℕ) : ℝ) + 1) / ((Nat.sqrt n : ℕ) : ℝ))^2 := by
          push_cast
          field_simp

/-- Almost sure convergence of `C_n / n` for a nondecreasing process with
`E C_n = n θ + O(n^0.06)` and `Var C_n = O(n)`. -/
theorem as_limit (C : ℕ → Ω → ℝ) (θ D : ℝ) (hD : 0 ≤ D)
    (hmeas : ∀ n, Measurable (C n)) (hbd : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ n)
    (hmono : ∀ n ω, C n ω ≤ C (n+1) ω)
    (hmean : ∀ n : ℕ, |∫ ω, C n ω ∂P - (n:ℝ) * θ| ≤ D * scale n)
    (hvar : ∀ n : ℕ, ∫ ω, (C n ω - ∫ ω', C n ω' ∂P)^2 ∂P ≤ D * n) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => C n ω / (n:ℝ)) atTop (𝓝 θ) := by
  filter_upwards [tendsto_squares P C θ D hD hmeas hbd hmean hvar] with ω hω
  exact tendsto_of_squares (fun n => C n ω) (fun n => hmono n ω) (fun n => (hbd n ω).1) θ hω

end AlmostSure

/-! ### Inverse clock -/

section InverseClock

/-- The inverse clock: the first time the count reaches `m`. -/
noncomputable def invClock (C : ℕ → ℝ) (m : ℕ) : ℕ := sInf {n : ℕ | (m:ℝ) ≤ C n}

/-- A counting path with unit steps, started at zero, with positive linear growth. -/
structure ClockPath (C : ℕ → ℝ) (θ : ℝ) : Prop where
  zero : C 0 = 0
  mono : ∀ n, C n ≤ C (n+1)
  step : ∀ n, C (n+1) ≤ C n + 1
  lim : Tendsto (fun n : ℕ => C n / (n:ℝ)) atTop (𝓝 θ)
  pos : 0 < θ

namespace ClockPath

variable {C : ℕ → ℝ} {θ : ℝ}

lemma le_self (h : ClockPath C θ) (n : ℕ) : C n ≤ n := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    have := h.step n
    push_cast
    linarith

lemma unbounded (h : ClockPath C θ) (m : ℕ) : ∃ n : ℕ, (m:ℝ) ≤ C n := by
  have hθ := h.pos
  have hev : ∀ᶠ n : ℕ in atTop, θ / 2 < C n / n :=
    h.lim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max N (⌈2 * (m:ℝ) / θ⌉₊ + 1), ?_⟩
  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = max N (⌈2 * (m:ℝ) / θ⌉₊ + 1) := ⟨_, rfl⟩
  rw [← hndef]
  have hn1 : N ≤ n := by rw [hndef]; exact le_max_left _ _
  have hn2 : ⌈2 * (m:ℝ) / θ⌉₊ + 1 ≤ n := by rw [hndef]; exact le_max_right _ _
  have hnpos : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have h1 := hN n hn1
  rw [lt_div_iff₀ hnpos] at h1
  have h2 : 2 * (m:ℝ) / θ ≤ n := by
    have h3 := Nat.le_ceil (2 * (m:ℝ) / θ)
    have h4 : ((⌈2 * (m:ℝ) / θ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
    push_cast at h4
    linarith
  have h5 := (div_le_iff₀ hθ).1 h2
  linarith

lemma invClock_mem (h : ClockPath C θ) (m : ℕ) : (m:ℝ) ≤ C (invClock C m) :=
  Nat.sInf_mem (s := {n : ℕ | (m:ℝ) ≤ C n}) (h.unbounded m)

lemma invClock_le (m n : ℕ) (hn : (m:ℝ) ≤ C n) : invClock C m ≤ n := Nat.sInf_le hn

lemma self_le_inv (h : ClockPath C θ) (m : ℕ) : m ≤ invClock C m := by
  have h1 := h.invClock_mem m
  have h2 := h.le_self (invClock C m)
  exact_mod_cast h1.trans h2

lemma lt_succ (h : ClockPath C θ) (m : ℕ) : C (invClock C m) < m + 1 := by
  rcases Nat.eq_zero_or_pos (invClock C m) with h0 | hpos
  · rw [h0, h.zero]; positivity
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, invClock C m = t + 1 := ⟨invClock C m - 1, by omega⟩
    have hlt : t < sInf {n : ℕ | (m:ℝ) ≤ C n} := by
      show t < invClock C m
      omega
    have hnot := Nat.not_mem_of_lt_sInf hlt
    have hCt : C t < m := by simpa [not_le] using hnot
    rw [ht]
    have := h.step t
    linarith

lemma inv_mono (h : ClockPath C θ) {m m' : ℕ} (hm : m ≤ m') : invClock C m ≤ invClock C m' :=
  invClock_le m _ ((by exact_mod_cast hm : (m:ℝ) ≤ m').trans (h.invClock_mem m'))

/-- `τ_m / m → 1 / θ`, in the form `|τ_m - m/θ| ≤ δ m` for all large `m`. -/
lemma asymp (h : ClockPath C θ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → |(invClock C m : ℝ) - (m:ℝ) / θ| ≤ δ * m := by
  have hθ := h.pos
  have hθ0 : θ ≠ 0 := hθ.ne'
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = min (θ / 2) (θ^2 * δ / 8) := ⟨_, rfl⟩
  have hθδ : 0 < θ^2 * δ := mul_pos (pow_pos hθ 2) hδ
  have hε'0 : 0 < ε' := by rw [hε'def]; exact lt_min (by linarith) (by linarith)
  have hε'1 : ε' ≤ θ / 2 := by rw [hε'def]; exact min_le_left _ _
  have hε'2 : ε' ≤ θ^2 * δ / 8 := by rw [hε'def]; exact min_le_right _ _
  have hev : ∀ᶠ n : ℕ in atTop, |C n / n - θ| < ε' := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h.lim ε' hε'0
    exact eventually_atTop.2 ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  refine ⟨max (max N0 1) ⌈2 / (θ * δ)⌉₊, fun m hm => ?_⟩
  have hm1 : N0 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm3 : 2 / (θ * δ) ≤ (m:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = invClock C m := ⟨_, rfl⟩
  rw [← htdef]
  have htm : m ≤ t := by rw [htdef]; exact h.self_le_inv m
  have hmR : (1:ℝ) ≤ m := Nat.one_le_cast.2 hm2
  have htR : (m:ℝ) ≤ t := by exact_mod_cast htm
  have htpos : (0:ℝ) < t := by linarith
  have h1 : |C t / t - θ| < ε' := hN0 t (hm1.trans htm)
  have h2 : |C t - t * θ| ≤ ε' * t := by
    have e : C t - t * θ = (C t / t - θ) * t := by
      field_simp
    rw [e, abs_mul, abs_of_pos htpos]
    exact mul_le_mul_of_nonneg_right h1.le htpos.le
  have h3 : (m:ℝ) ≤ C t := by rw [htdef]; exact h.invClock_mem m
  have h4 : C t < m + 1 := by rw [htdef]; exact h.lt_succ m
  have h5 : |t * θ - m| ≤ 1 + ε' * t := by
    have := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have h6 : (t:ℝ) * θ ≤ 2 * (m + 1) := by
    have := (abs_le.1 h5).2
    have h7 := mul_le_mul_of_nonneg_right hε'1 htpos.le
    linarith
  have h7 : |(t:ℝ) * θ - m| * θ ≤ δ * m * θ^2 := by
    have e1 : ε' * t * θ ≤ ε' * (2 * ((m:ℝ) + 1)) := by
      calc ε' * t * θ = ε' * (t * θ) := by ring
        _ ≤ ε' * (2 * ((m:ℝ) + 1)) := mul_le_mul_of_nonneg_left h6 hε'0.le
    have e2 : ε' * (2 * ((m:ℝ) + 1)) ≤ θ^2 * δ / 8 * (4 * m) := by
      calc ε' * (2 * ((m:ℝ) + 1)) ≤ ε' * (4 * m) :=
            mul_le_mul_of_nonneg_left (by linarith) hε'0.le
        _ ≤ θ^2 * δ / 8 * (4 * m) := mul_le_mul_of_nonneg_right hε'2 (by linarith)
    have e3 : θ ≤ δ * m * θ^2 / 2 := by
      have h8 := (div_le_iff₀ (mul_pos hθ hδ)).1 hm3
      nlinarith [mul_le_mul_of_nonneg_left h8 hθ.le]
    calc |(t:ℝ) * θ - m| * θ ≤ (1 + ε' * t) * θ := mul_le_mul_of_nonneg_right h5 hθ.le
      _ = θ + ε' * t * θ := by ring
      _ ≤ δ * m * θ^2 / 2 + δ * m * θ^2 / 2 := by linarith
      _ = δ * m * θ^2 := by ring
  have e : |(t:ℝ) - m / θ| = |(t:ℝ) * θ - m| / θ := by
    rw [show (t:ℝ) - m / θ = ((t:ℝ) * θ - m) / θ by field_simp, abs_div,
      abs_of_pos hθ]
  rw [e, div_le_iff₀ hθ]
  refine le_of_mul_le_mul_right ?_ hθ
  calc |(t:ℝ) * θ - m| * θ ≤ δ * m * θ^2 := h7
    _ = δ * m * θ * θ := by ring

/-- Locally uniform convergence of the rescaled inverse clock `τ_{⌊nt⌋}/n → t/θ`. -/
theorem uniform (h : ClockPath C θ) (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0:ℝ) T,
      |(invClock C ⌊(n:ℝ) * t⌋₊ : ℝ) / n - t / θ| ≤ ε := by
  have hθ := h.pos
  have hT1 : 0 < 2 * (T + 1) := by linarith
  obtain ⟨M, hM⟩ := h.asymp (ε / (2 * (T + 1))) (div_pos hε hT1)
  refine ⟨max (⌈2 / (θ * ε)⌉₊ + 1) (⌈((invClock C M : ℝ) + (M:ℝ) / θ) / ε⌉₊ + 1),
    fun n hn t ht => ?_⟩
  have hn1 : ⌈2 / (θ * ε)⌉₊ + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : ⌈((invClock C M : ℝ) + (M:ℝ) / θ) / ε⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have hnR1 : 2 / (θ * ε) ≤ n := by
    have h1 := Nat.le_ceil (2 / (θ * ε))
    have h2 : ((⌈2 / (θ * ε)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn1
    push_cast at h2
    linarith
  have hnR2 : ((invClock C M : ℝ) + (M:ℝ) / θ) / ε ≤ n := by
    have h1 := Nat.le_ceil (((invClock C M : ℝ) + (M:ℝ) / θ) / ε)
    have h2 : ((⌈((invClock C M : ℝ) + (M:ℝ) / θ) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast hn2
    push_cast at h2
    linarith
  obtain ⟨ht0, htT⟩ := ht
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌊(n:ℝ) * t⌋₊ := ⟨_, rfl⟩
  rw [← hmdef]
  have hm1 : (m:ℝ) ≤ n * t := by rw [hmdef]; exact Nat.floor_le (mul_nonneg hnpos.le ht0)
  have hm2 : (n:ℝ) * t < m + 1 := by rw [hmdef]; exact Nat.lt_floor_add_one _
  have hn0 : (n:ℝ) ≠ 0 := hnpos.ne'
  have hθ0 : θ ≠ 0 := hθ.ne'
  by_cases hbig : M ≤ m
  · have hA := hM m hbig
    have e : (invClock C m : ℝ) / n - t / θ
        = (((invClock C m : ℝ) - (m:ℝ) / θ) + ((m:ℝ) - n * t) / θ) / n := by
      rw [show ((invClock C m : ℝ) - (m : ℝ) / θ) + ((m : ℝ) - n * t) / θ =
        (invClock C m : ℝ) - (n : ℝ) * (t / θ) by ring, sub_div, mul_div_cancel_left₀ _ hn0]
    rw [e, abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
    have hB1 := abs_add_le' ((invClock C m : ℝ) - (m:ℝ) / θ) (((m:ℝ) - n * t) / θ)
    have hB2 : |((m:ℝ) - n * t) / θ| ≤ 1 / θ := by
      rw [abs_div, abs_of_pos hθ]
      refine div_le_div_of_nonneg_right ?_ hθ.le
      rw [abs_le]
      constructor <;> linarith
    have hB3 : ε / (2 * (T + 1)) * m ≤ ε / 2 * n := by
      calc ε / (2 * (T + 1)) * m ≤ ε / (2 * (T + 1)) * (n * T) :=
            mul_le_mul_of_nonneg_left (hm1.trans (mul_le_mul_of_nonneg_left htT hnpos.le))
              (div_pos hε hT1).le
        _ ≤ ε / 2 * n := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hT1]
            nlinarith [mul_pos hε hnpos]
    have hB4 : 1 / θ ≤ ε / 2 * n := by
      rw [div_le_iff₀ hθ]
      have := (div_le_iff₀ (mul_pos hθ hε)).1 hnR1
      nlinarith
    linarith [hA, hB1, hB2, hB3, hB4]
  · have hlt : m < M := not_le.1 hbig
    have hτ : (invClock C m : ℝ) ≤ invClock C M := by exact_mod_cast h.inv_mono hlt.le
    have hnt : (n:ℝ) * t ≤ M := by
      have : (m:ℝ) + 1 ≤ M := by exact_mod_cast hlt
      linarith
    have hx : 0 ≤ (invClock C m : ℝ) / n := by positivity
    have hy : 0 ≤ t / θ := div_nonneg ht0 hθ.le
    have key : |(invClock C m : ℝ) / n - t / θ| ≤ (invClock C m : ℝ) / n + t / θ :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h1 : (invClock C m : ℝ) / n ≤ (invClock C M : ℝ) / n :=
      div_le_div_of_nonneg_right hτ hnpos.le
    have h2 : t ≤ (M:ℝ) / n := by
      rw [le_div_iff₀ hnpos]
      linarith
    have h3 : t / θ ≤ ((M:ℝ) / n) / θ := div_le_div_of_nonneg_right h2 hθ.le
    have h4 : (invClock C M : ℝ) / n + ((M:ℝ) / n) / θ
        = ((invClock C M : ℝ) + (M:ℝ) / θ) / n := by
      field_simp; ring
    have h5 : ((invClock C M : ℝ) + (M:ℝ) / θ) / n ≤ ε := by
      rw [div_le_iff₀ hnpos]
      have := (div_le_iff₀ hε).1 hnR2
      linarith
    linarith

end ClockPath

end InverseClock

/-! ### The jump clock on an iid process -/

section Process

variable {G I L : Type*} [AddCommGroup G]
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
variable (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (o : I)
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
variable (X : ℕ → Ω → Rows I L)

/-- The jump count of the walk driven by the first `n` rows `X 0, ..., X (n-1)`. -/
noncomputable def countAt (n : ℕ) (ω : Ω) : ℝ :=
  freshCount T o (List.ofFn fun k : Fin n => X k ω)

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [MeasurableSpace Ω] in
lemma countAt_zero (ω : Ω) : countAt T o X 0 ω = 0 := by
  simp [countAt, freshCount_nil]

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [MeasurableSpace Ω] in
lemma countAt_succ (n : ℕ) (ω : Ω) :
    countAt T o X (n+1) ω
      = freshCount T o (List.ofFn (fun k : Fin n => X k ω) ++ [X n ω]) := by
  unfold countAt
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [MeasurableSpace Ω] in
lemma countAt_mono (n : ℕ) (ω : Ω) : countAt T o X n ω ≤ countAt T o X (n+1) ω := by
  rw [countAt_succ]
  exact (freshCount_snoc_le T o _ _).1

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [MeasurableSpace Ω] in
lemma countAt_step (n : ℕ) (ω : Ω) : countAt T o X (n+1) ω ≤ countAt T o X n ω + 1 := by
  rw [countAt_succ]
  exact (freshCount_snoc_le T o _ _).2

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [MeasurableSpace Ω] in
lemma countAt_bounds (n : ℕ) (ω : Ω) : 0 ≤ countAt T o X n ω ∧ countAt T o X n ω ≤ n := by
  refine ⟨freshCount_nonneg T o _, ?_⟩
  have := freshCount_le_length T o (List.ofFn fun k : Fin n => X k ω)
  simpa [countAt] using this

lemma countAt_measurable (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable (countAt T o X n) :=
  (measurable_of_countable (fun w : Word I L n => freshCount T o (List.ofFn w))).comp
    (measurable_pi_iff.2 fun k => hX k)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure P] in
lemma integral_countAt (hX : ∀ k, Measurable (X k))
    (hlaw : ∀ n, P.map (fun ω (k : Fin n) => X k ω) = words ν n) (n : ℕ)
    (f : Word I L n → ℝ) :
    ∫ ω, f (fun k : Fin n => X k ω) ∂P = ∫ w, f w ∂words ν n := by
  have hφ : Measurable (fun ω (k : Fin n) => X k ω) := measurable_pi_iff.2 fun k => hX k
  rw [← hlaw n]
  exact (integral_map hφ.aemeasurable (measurable_of_countable f).aestronglyMeasurable).symm

/-- The manuscript's jump-clock law of large numbers: for a nondecreasing count driven by
iid rows, `C_n / n → θ` almost surely, where `θ` is the constant of the mean expansion
`E C_n = n θ + O(n^0.06)`. -/
theorem jump_clock_limit (C : ℝ) (hC0 : 0 ≤ C) (hC : ClockSplice T ν o C)
    (hX : ∀ k, Measurable (X k))
    (hlaw : ∀ n, P.map (fun ω (k : Fin n) => X k ω) = words ν n) :
    ∃ θ D : ℝ, 0 ≤ D ∧
      (∀ n : ℕ, |meanCount T ν o n - (n:ℝ) * θ| ≤ D * scale n) ∧
      (∀ n : ℕ, varCount T ν o n ≤ D * n) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => countAt T o X n ω / (n:ℝ)) atTop (𝓝 θ) := by
  obtain ⟨θ, D, hD, hmean, hvar⟩ := mean_var_bounds T ν o C hC0 hC
  have hint : ∀ n : ℕ, ∫ ω, countAt T o X n ω ∂P = meanCount T ν o n := fun n =>
    integral_countAt ν P X hX hlaw n (fun w => freshCount T o (List.ofFn w))
  refine ⟨θ, D, hD, hmean, hvar, ?_⟩
  refine as_limit P (countAt T o X) θ D hD (countAt_measurable T o X hX)
    (countAt_bounds T o X) (countAt_mono T o X) ?_ ?_
  · intro n
    rw [hint n]
    exact hmean n
  · intro n
    have e : ∫ ω, (countAt T o X n ω - ∫ ω', countAt T o X n ω' ∂P)^2 ∂P
        = varCount T ν o n := by
      simp only [hint n]
      exact integral_countAt ν P X hX hlaw n
        (fun w => (freshCount T o (List.ofFn w) - meanCount T ν o n)^2)
    rw [e]
    exact hvar n

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [IsProbabilityMeasure P] in
/-- For `θ > 0` the rescaled inverse clocks `τ_{⌊nt⌋}/n` converge to `t/θ` locally
uniformly in `t`, almost surely. -/
theorem jump_clock_inverse_limit (θ : ℝ) (hθ : 0 < θ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => countAt T o X n ω / (n:ℝ)) atTop (𝓝 θ)) :
    ∀ᵐ ω ∂P, ∀ T' ε : ℝ, 0 ≤ T' → 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ t ∈ Set.Icc (0:ℝ) T',
        |(invClock (fun n => countAt T o X n ω) ⌊(n:ℝ) * t⌋₊ : ℝ) / n - t / θ| ≤ ε := by
  filter_upwards [hlim] with ω hω
  intro T' ε hT' hε
  have hpath : ClockPath (fun n => countAt T o X n ω) θ :=
    ⟨countAt_zero T o X ω, fun n => countAt_mono T o X n ω, fun n => countAt_step T o X n ω,
      hω, hθ⟩
  exact hpath.uniform T' ε hT' hε

end Process

#print axioms mean_dyadic
#print axioms mean_all
#print axioms sd_dyadic
#print axioms sd_all
#print axioms mean_splice
#print axioms sd_splice
#print axioms mean_var_bounds
#print axioms freshCount_snoc_type_change
#print axioms tendsto_of_squares
#print axioms as_limit
#print axioms ClockPath.uniform
#print axioms jump_clock_limit
#print axioms jump_clock_inverse_limit

end ORRW.Theorem11.JumpClock
