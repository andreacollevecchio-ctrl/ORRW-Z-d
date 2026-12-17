import GaussianComparison

/-!
# Lévy's midpoint construction: the deterministic path

For a noise array `z : ℕ × ℕ → ℝ` we build a continuous path `bm z : ℝ → ℝ` with `bm z 0 = 0` and, when
`Good z` holds, with prescribed values `bm z (dy m a) = ∑_{k<a} D z m k` at the dyadic times
`dy m a = a / 2^m`.  Here `D z m k` is the level-`m` increment over `[k/2^m, (k+1)/2^m]`:

* `D z 0 k = z (0,k)` (an increment over a unit interval),
* `D z (m+1) (2q) = D z m q / 2 + γ_m z (m+1,q)`, `D z (m+1) (2q+1) = D z m q / 2 - γ_m z (m+1,q)`,
  with `γ_m² = 2^{-(m+2)}`.

The path is the Lévy-Ciesielski series `W_0 + ∑_m (W_{m+1} - W_m)` of piecewise linear interpolations.
All statements are deterministic.
-/

open Finset Filter Topology
open scoped BigOperators Classical

namespace ORRW.Theorem11.Coupling.Levy

/-! ## Ramp and tent -/

noncomputable def rho (u : ℝ) : ℝ := max 0 (min 1 u)

lemma rho_cont : Continuous rho :=
  continuous_const.max (continuous_const.min continuous_id)

lemma rho_of_nonpos {u : ℝ} (h : u ≤ 0) : rho u = 0 := by
  unfold rho
  exact max_eq_left ((min_le_right 1 u).trans h)

lemma rho_of_one_le {u : ℝ} (h : 1 ≤ u) : rho u = 1 := by
  unfold rho
  rw [min_eq_left h]
  exact max_eq_right zero_le_one

lemma rho_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : rho u = u := by
  unfold rho
  rw [min_eq_right h1]
  exact max_eq_right h0

lemma rho_mono : Monotone rho := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma rho_nonneg (u : ℝ) : 0 ≤ rho u := le_max_left _ _

lemma rho_le_one (u : ℝ) : rho u ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma rho_two (u : ℝ) : rho (2 * u) + rho (2 * u - 1) = 2 * rho u := by
  rcases le_total u 0 with h | h
  · rw [rho_of_nonpos h, rho_of_nonpos (by linarith : 2 * u ≤ 0),
      rho_of_nonpos (by linarith : 2 * u - 1 ≤ 0)]
    ring
  rcases le_total u (1 / 2) with h2 | h2
  · rw [rho_of_mem h (by linarith : u ≤ 1), rho_of_mem (by linarith : 0 ≤ 2 * u)
      (by linarith : 2 * u ≤ 1), rho_of_nonpos (by linarith : 2 * u - 1 ≤ 0)]
    ring
  rcases le_total u 1 with h1 | h1
  · rw [rho_of_mem h h1, rho_of_one_le (by linarith : 1 ≤ 2 * u),
      rho_of_mem (by linarith : 0 ≤ 2 * u - 1) (by linarith : 2 * u - 1 ≤ 1)]
    ring
  · rw [rho_of_one_le h1, rho_of_one_le (by linarith : 1 ≤ 2 * u),
      rho_of_one_le (by linarith : 1 ≤ 2 * u - 1)]
    ring

/-- The tent of height one on `[0,1]`. -/
noncomputable def tau (u : ℝ) : ℝ := rho (2 * u) - rho (2 * u - 1)

lemma tau_nonneg (u : ℝ) : 0 ≤ tau u :=
  sub_nonneg.2 (rho_mono (by linarith))

lemma tau_le_one (u : ℝ) : tau u ≤ 1 := by
  unfold tau
  linarith [rho_le_one (2 * u), rho_nonneg (2 * u - 1)]

lemma tau_of_nonpos {u : ℝ} (h : u ≤ 0) : tau u = 0 := by
  unfold tau
  rw [rho_of_nonpos (by linarith : 2 * u ≤ 0), rho_of_nonpos (by linarith : 2 * u - 1 ≤ 0)]
  ring

lemma tau_of_one_le {u : ℝ} (h : 1 ≤ u) : tau u = 0 := by
  unfold tau
  rw [rho_of_one_le (by linarith : 1 ≤ 2 * u), rho_of_one_le (by linarith : 1 ≤ 2 * u - 1)]
  ring

lemma sum_tau_le_one (K : ℕ) (x : ℝ) : ∑ q ∈ range K, tau (x - q) ≤ 1 := by
  by_cases h : ∃ q ∈ range K, 0 < x - q ∧ x - q < 1
  · obtain ⟨q0, hq0, h0, h1⟩ := h
    rw [Finset.sum_eq_single_of_mem q0 hq0]
    · exact tau_le_one _
    · intro q _ hne
      by_contra hne0
      have hq1 : 0 < x - q := by
        by_contra hh
        push_neg at hh
        exact hne0 (tau_of_nonpos hh)
      have hq2 : x - q < 1 := by
        by_contra hh
        push_neg at hh
        exact hne0 (tau_of_one_le hh)
      have a1 : q < q0 + 1 := by exact_mod_cast (show (q : ℝ) < q0 + 1 by linarith)
      have a2 : q0 < q + 1 := by exact_mod_cast (show (q0 : ℝ) < q + 1 by linarith)
      exact hne (by omega)
  · push_neg at h
    rw [Finset.sum_eq_zero]
    · norm_num
    · intro q hq
      rcases le_or_lt (x - q) 0 with h1 | h1
      · exact tau_of_nonpos h1
      · exact tau_of_one_le (h q hq h1)

/-! ## The noise array, the increments and the interpolations -/

/-- `γ_m = (1/2)^{(m+2)/2}`, so `γ_m² = 2^{-(m+2)}`. -/
noncomputable def gam (m : ℕ) : ℝ := (Real.sqrt (1 / 2)) ^ (m + 2)

lemma gam_nonneg (m : ℕ) : 0 ≤ gam m := pow_nonneg (Real.sqrt_nonneg _) _

lemma gam_sq (m : ℕ) : gam m ^ 2 = (1 / 2 : ℝ) ^ (m + 2) := by
  unfold gam
  rw [← pow_mul, mul_comm (m + 2) 2, pow_mul, Real.sq_sqrt (by norm_num)]

/-- Level-`m` increment over `[k/2^m,(k+1)/2^m]`. -/
noncomputable def D (z : ℕ × ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => z (0, k)
  | m + 1, k => D z m (k / 2) / 2 + (if k % 2 = 0 then gam m else -gam m) * z (m + 1, k / 2)

lemma D_even (z : ℕ × ℕ → ℝ) (m q : ℕ) :
    D z (m + 1) (2 * q) = D z m q / 2 + gam m * z (m + 1, q) := by
  have h1 : (2 * q) / 2 = q := by omega
  have h2 : (2 * q) % 2 = 0 := by omega
  simp only [D, h1, if_pos h2]

lemma D_odd (z : ℕ × ℕ → ℝ) (m q : ℕ) :
    D z (m + 1) (2 * q + 1) = D z m q / 2 - gam m * z (m + 1, q) := by
  have h1 : (2 * q + 1) / 2 = q := by omega
  have h2 : ¬ ((2 * q + 1) % 2 = 0) := by omega
  simp only [D, h1, if_neg h2]
  ring

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∑ k ∈ range (2 * K), f k = ∑ q ∈ range K, (f (2 * q) + f (2 * q + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have : 2 * (K + 1) = 2 * K + 1 + 1 := by ring
    rw [this]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Sum of the first `a` level-`m` increments. -/
noncomputable def V (z : ℕ × ℕ → ℝ) (m a : ℕ) : ℝ := ∑ k ∈ range a, D z m k

lemma V_succ (z : ℕ × ℕ → ℝ) (m a : ℕ) : V z (m + 1) (2 * a) = V z m a := by
  unfold V
  rw [sum_range_two_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [D_even, D_odd]
  ring

lemma V_double (z : ℕ × ℕ → ℝ) (m a j : ℕ) : V z (m + j) (2 ^ j * a) = V z m a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 2 ^ (j + 1) * a = 2 * (2 ^ j * a) := by ring
    rw [e]
    exact (V_succ z (m + j) (2 ^ j * a)).trans ih

/-- Piecewise linear interpolation of level `m` on `[0,N]`. -/
noncomputable def W (z : ℕ × ℕ → ℝ) (N m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (N * 2 ^ m), D z m k * rho (2 ^ m * t - k)

lemma W_cont (z : ℕ × ℕ → ℝ) (N m : ℕ) : Continuous (W z N m) := by
  unfold W
  refine continuous_finset_sum _ (fun k _ => continuous_const.mul ?_)
  exact rho_cont.comp ((continuous_const.mul continuous_id).sub continuous_const)

lemma W_succ (z : ℕ × ℕ → ℝ) (N m : ℕ) (t : ℝ) :
    W z N (m + 1) t = W z N m t +
      ∑ q ∈ range (N * 2 ^ m), gam m * z (m + 1, q) * tau (2 ^ m * t - q) := by
  unfold W
  have hK : N * 2 ^ (m + 1) = 2 * (N * 2 ^ m) := by ring
  rw [hK, sum_range_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [D_even, D_odd]
  have e1 : (2 : ℝ) ^ (m + 1) * t - ((2 * q : ℕ) : ℝ) = 2 * (2 ^ m * t - q) := by
    push_cast; ring
  have e2 : (2 : ℝ) ^ (m + 1) * t - ((2 * q + 1 : ℕ) : ℝ) = 2 * (2 ^ m * t - q) - 1 := by
    push_cast; ring
  rw [e1, e2]
  have h := rho_two (2 ^ m * t - q)
  unfold tau
  linear_combination (D z m q / 2) * h

lemma abs_W_sub_le {z : ℕ × ℕ → ℝ} {N m : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ q, q < N * 2 ^ m → |z (m + 1, q)| ≤ B) (t : ℝ) :
    |W z N (m + 1) t - W z N m t| ≤ gam m * B := by
  have e : W z N (m + 1) t - W z N m t =
      ∑ q ∈ range (N * 2 ^ m), gam m * z (m + 1, q) * tau (2 ^ m * t - q) := by
    rw [W_succ]; ring
  rw [e]
  have hg := gam_nonneg m
  calc |∑ q ∈ range (N * 2 ^ m), gam m * z (m + 1, q) * tau (2 ^ m * t - q)|
      ≤ ∑ q ∈ range (N * 2 ^ m), |gam m * z (m + 1, q) * tau (2 ^ m * t - q)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ range (N * 2 ^ m), gam m * B * tau (2 ^ m * t - q) := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        rw [Finset.mem_range] at hq
        rw [abs_mul, abs_mul, abs_of_nonneg hg, abs_of_nonneg (tau_nonneg _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB q hq) hg)
          (tau_nonneg _)
    _ = gam m * B * ∑ q ∈ range (N * 2 ^ m), tau (2 ^ m * t - q) := by
        rw [Finset.mul_sum]
    _ ≤ gam m * B * 1 :=
        mul_le_mul_of_nonneg_left (sum_tau_le_one _ _) (mul_nonneg hg hB0)
    _ = gam m * B := mul_one _

lemma W_eq_of_le {z : ℕ × ℕ → ℝ} {N N' m : ℕ} {t : ℝ} (ht : t ≤ N) (hN : N ≤ N') :
    W z N' m t = W z N m t := by
  unfold W
  symm
  apply Finset.sum_subset
  · exact Finset.range_subset.2 (Nat.mul_le_mul_right _ hN)
  · intro k _ hk'
    rw [Finset.mem_range] at hk'
    push_neg at hk'
    have h1 : ((N * 2 ^ m : ℕ) : ℝ) ≤ k := by exact_mod_cast hk'
    have hp : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
    have h2 : (2 : ℝ) ^ m * t ≤ ((N * 2 ^ m : ℕ) : ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left ht hp.le]
    rw [rho_of_nonpos (by linarith), mul_zero]

/-! ## Dyadic times -/

/-- The dyadic time `a / 2^m`. -/
noncomputable def dy (m a : ℕ) : ℝ := (a : ℝ) * (1 / 2) ^ m

lemma dy_nonneg (m a : ℕ) : 0 ≤ dy m a := by unfold dy; positivity

lemma two_pow_mul_dy (m a : ℕ) : (2 : ℝ) ^ m * dy m a = a := by
  unfold dy
  rw [mul_left_comm, ← mul_pow]
  norm_num

lemma dy_double (m a j : ℕ) : dy (m + j) (2 ^ j * a) = dy m a := by
  unfold dy
  push_cast
  rw [pow_add]
  have h : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((a : ℝ) * (1 / 2) ^ m) * h

lemma W_dyadic (z : ℕ × ℕ → ℝ) {N m a : ℕ} (hN : a ≤ N * 2 ^ m) :
    W z N m (dy m a) = V z m a := by
  unfold W V
  have e : ∀ k ∈ range (N * 2 ^ m),
      D z m k * rho (2 ^ m * dy m a - k) = if k < a then D z m k else 0 := by
    intro k _
    rw [two_pow_mul_dy]
    by_cases hk : k < a
    · have h1 : (k : ℝ) + 1 ≤ a := by exact_mod_cast hk
      rw [if_pos hk, rho_of_one_le (by linarith), mul_one]
    · have h1 : (a : ℝ) ≤ k := by exact_mod_cast not_lt.1 hk
      rw [if_neg hk, rho_of_nonpos (by linarith), mul_zero]
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma W_dyadic_high (z : ℕ × ℕ → ℝ) {N m a : ℕ} (hN : a ≤ N * 2 ^ m) (j : ℕ) :
    W z N (m + j) (dy m a) = V z m a := by
  have h1 : 2 ^ j * a ≤ N * 2 ^ (m + j) := by
    calc 2 ^ j * a ≤ 2 ^ j * (N * 2 ^ m) := Nat.mul_le_mul_left _ hN
      _ = N * 2 ^ (m + j) := by ring
  rw [← dy_double m a j, W_dyadic z h1, V_double]

/-! ## Summability and the path -/

lemma summable_majorant (R : ℝ) : Summable (fun m : ℕ => gam m * (R * ((m : ℝ) + 2))) := by
  have hr0 : (0 : ℝ) ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
  have hr1 : Real.sqrt (1 / 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    norm_num
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
    (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0] : ‖Real.sqrt (1 / 2)‖ < 1)
  have h2 := summable_geometric_of_lt_one hr0 hr1
  have h3 : Summable (fun m : ℕ =>
      ((m : ℝ) ^ 1 * Real.sqrt (1 / 2) ^ m + 2 * Real.sqrt (1 / 2) ^ m)) :=
    h1.add (h2.mul_left 2)
  have h4 := h3.mul_left (R * Real.sqrt (1 / 2) ^ 2)
  refine h4.congr (fun m => ?_)
  unfold gam
  ring

/-- The noise array has at most polynomial growth in the level, uniformly on each time horizon. -/
def Good (z : ℕ × ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ R : ℕ, ∀ m q : ℕ, q < N * 2 ^ m → |z (m + 1, q)| ≤ (R : ℝ) * ((m : ℝ) + 2)

lemma good_of_eventually (z : ℕ × ℕ → ℝ) (N : ℕ)
    (h : ∃ m0 : ℕ, ∀ m, m0 ≤ m → ∀ q, q < N * 2 ^ m → |z (m + 1, q)| ≤ (m : ℝ) + 2) :
    ∃ R : ℕ, ∀ m q : ℕ, q < N * 2 ^ m → |z (m + 1, q)| ≤ (R : ℝ) * ((m : ℝ) + 2) := by
  obtain ⟨m0, hm0⟩ := h
  set S : ℝ := ∑ m ∈ range m0, ∑ q ∈ range (N * 2 ^ m), |z (m + 1, q)|
  refine ⟨⌈S⌉₊ + 1, fun m q hq => ?_⟩
  have hR : (1 : ℝ) ≤ ((⌈S⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌈S⌉₊]
  have hm2 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  by_cases hm : m0 ≤ m
  · calc |z (m + 1, q)| ≤ (m : ℝ) + 2 := hm0 m hm q hq
      _ = 1 * ((m : ℝ) + 2) := (one_mul _).symm
      _ ≤ ((⌈S⌉₊ + 1 : ℕ) : ℝ) * ((m : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hR (by linarith)
  · push_neg at hm
    have h1 : |z (m + 1, q)| ≤ ∑ q' ∈ range (N * 2 ^ m), |z (m + 1, q')| :=
      Finset.single_le_sum (f := fun q' => |z (m + 1, q')|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hq)
    have h2 : ∑ q' ∈ range (N * 2 ^ m), |z (m + 1, q')| ≤ S :=
      Finset.single_le_sum (f := fun m' => ∑ q' ∈ range (N * 2 ^ m'), |z (m' + 1, q')|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_range.2 hm)
    have h3 : S ≤ ((⌈S⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil S]
    calc |z (m + 1, q)| ≤ ((⌈S⌉₊ + 1 : ℕ) : ℝ) := h1.trans (h2.trans h3)
      _ = ((⌈S⌉₊ + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((⌈S⌉₊ + 1 : ℕ) : ℝ) * ((m : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hm2 (by linarith)

/-- The path on the horizon `[0,N]`. -/
noncomputable def pathN (z : ℕ × ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  W z N 0 t + ∑' m : ℕ, (W z N (m + 1) t - W z N m t)

lemma summable_diff {z : ℕ × ℕ → ℝ} (hz : Good z) (N : ℕ) (t : ℝ) :
    Summable (fun m : ℕ => W z N (m + 1) t - W z N m t) := by
  obtain ⟨R, hR⟩ := hz N
  refine Summable.of_norm_bounded _ (summable_majorant (R : ℝ)) (fun m => ?_)
  rw [Real.norm_eq_abs]
  exact abs_W_sub_le (by positivity) (hR m) t

lemma pathN_cont {z : ℕ × ℕ → ℝ} (hz : Good z) (N : ℕ) : Continuous (pathN z N) := by
  obtain ⟨R, hR⟩ := hz N
  unfold pathN
  refine (W_cont z N 0).add ?_
  refine continuous_tsum (f := fun (m : ℕ) (t : ℝ) => W z N (m + 1) t - W z N m t)
    (u := fun m : ℕ => gam m * ((R : ℝ) * ((m : ℝ) + 2)))
    (fun m => (W_cont z N (m + 1)).sub (W_cont z N m)) (summable_majorant (R : ℝ))
    (fun m t => ?_)
  rw [Real.norm_eq_abs]
  exact abs_W_sub_le (by positivity) (hR m) t

lemma tendsto_W {z : ℕ × ℕ → ℝ} (hz : Good z) (N : ℕ) (t : ℝ) :
    Tendsto (fun m => W z N m t) atTop (𝓝 (pathN z N t)) := by
  have h := (summable_diff hz N t).hasSum.tendsto_sum_nat
  have h2 := h.const_add (W z N 0 t)
  refine h2.congr (fun n => ?_)
  rw [Finset.sum_range_sub (fun i => W z N i t) n]
  ring

lemma pathN_eq {z : ℕ × ℕ → ℝ} {N N' : ℕ} {t : ℝ} (ht : t ≤ N) (hN : N ≤ N') :
    pathN z N' t = pathN z N t := by
  unfold pathN
  simp only [W_eq_of_le ht hN]

lemma pathN_dyadic {z : ℕ × ℕ → ℝ} {N m a : ℕ} (hN : a ≤ N * 2 ^ m) :
    pathN z N (dy m a) = V z m a := by
  unfold pathN
  have hz : ∀ b ∉ range m, (W z N (b + 1) (dy m a) - W z N b (dy m a)) = 0 := by
    intro b hb
    rw [Finset.mem_range] at hb
    push_neg at hb
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [show m + j + 1 = m + (j + 1) by ring, W_dyadic_high z hN (j + 1),
      W_dyadic_high z hN j]
    ring
  rw [tsum_eq_sum hz, Finset.sum_range_sub (fun i => W z N i (dy m a)) m]
  have h0 := W_dyadic_high z hN 0
  simp only [add_zero] at h0
  rw [h0]
  ring

/-- The Brownian path attached to a noise array (zero if the array is not good). -/
noncomputable def bm (z : ℕ × ℕ → ℝ) (t : ℝ) : ℝ :=
  if Good z then pathN z ⌈max t 0⌉₊ (max t 0) else 0

lemma bm_of_not_good {z : ℕ × ℕ → ℝ} (hz : ¬ Good z) (t : ℝ) : bm z t = 0 := by
  unfold bm
  rw [if_neg hz]

lemma bm_cont (z : ℕ × ℕ → ℝ) : Continuous (bm z) := by
  by_cases hz : Good z
  · rw [continuous_iff_continuousAt]
    intro t0
    set N : ℕ := ⌈max t0 0⌉₊ + 1 with hN
    have hlt : t0 < N := by
      have h1 : max t0 0 ≤ ⌈max t0 0⌉₊ := Nat.le_ceil _
      have h2 : t0 ≤ max t0 0 := le_max_left _ _
      rw [hN]
      push_cast
      linarith
    have hcont : ContinuousAt (fun t => pathN z N (max t 0)) t0 :=
      ((pathN_cont hz N).comp (continuous_id.max continuous_const)).continuousAt
    refine hcont.congr ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    have hmax : max t 0 ≤ N := max_le (Set.mem_Iio.1 ht).le (Nat.cast_nonneg N)
    have hceil : ⌈max t 0⌉₊ ≤ N := Nat.ceil_le.2 hmax
    show pathN z N (max t 0) = bm z t
    unfold bm
    rw [if_pos hz]
    exact pathN_eq (Nat.le_ceil _) hceil
  · have : bm z = fun _ => 0 := funext (bm_of_not_good hz)
    rw [this]
    exact continuous_const

lemma bm_zero (z : ℕ × ℕ → ℝ) : bm z 0 = 0 := by
  unfold bm
  by_cases hz : Good z
  · rw [if_pos hz]
    simp [pathN, W]
  · rw [if_neg hz]

lemma bm_dyadic {z : ℕ × ℕ → ℝ} (hz : Good z) (m a : ℕ) : bm z (dy m a) = V z m a := by
  unfold bm
  rw [if_pos hz, max_eq_left (dy_nonneg m a)]
  apply pathN_dyadic
  have h1 : dy m a ≤ ⌈dy m a⌉₊ := Nat.le_ceil _
  have h2 : (a : ℝ) ≤ (⌈dy m a⌉₊ * 2 ^ m : ℕ) := by
    push_cast
    have hp : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
    nlinarith [two_pow_mul_dy m a, mul_le_mul_of_nonneg_left h1 hp.le]
  exact_mod_cast h2

/-! ## Measurability in the noise array -/

lemma measurable_D (m k : ℕ) : Measurable (fun z : ℕ × ℕ → ℝ => D z m k) := by
  induction m generalizing k with
  | zero => exact measurable_pi_apply (0, k)
  | succ m ih =>
    show Measurable (fun z : ℕ × ℕ → ℝ =>
      D z m (k / 2) / 2 + (if k % 2 = 0 then gam m else -gam m) * z (m + 1, k / 2))
    exact ((ih (k / 2)).div_const 2).add (measurable_const.mul (measurable_pi_apply _))

lemma measurable_W (N m : ℕ) (t : ℝ) : Measurable (fun z : ℕ × ℕ → ℝ => W z N m t) := by
  unfold W
  exact Finset.measurable_sum _ (fun k _ => (measurable_D m k).mul_const _)

lemma measurableSet_good : MeasurableSet {z : ℕ × ℕ → ℝ | Good z} := by
  have h : {z : ℕ × ℕ → ℝ | Good z} = ⋂ N : ℕ, ⋃ R : ℕ, ⋂ m : ℕ, ⋂ q : ℕ, ⋂ (_ : q < N * 2 ^ m),
      {z | |z (m + 1, q)| ≤ (R : ℝ) * ((m : ℝ) + 2)} := by
    ext z
    simp [Good]
  rw [h]
  refine MeasurableSet.iInter (fun N => MeasurableSet.iUnion (fun R =>
    MeasurableSet.iInter (fun m => MeasurableSet.iInter (fun q => MeasurableSet.iInter
      (fun _ => ?_)))))
  exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply (m + 1, q)))
    measurable_const

lemma measurable_bm (t : ℝ) : Measurable (fun z : ℕ × ℕ → ℝ => bm z t) := by
  set N : ℕ := ⌈max t 0⌉₊
  have hf : ∀ m : ℕ, Measurable (fun z : ℕ × ℕ → ℝ => if Good z then W z N m (max t 0) else 0) :=
    fun m => Measurable.ite measurableSet_good (measurable_W N m _) measurable_const
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 (fun z => ?_))
  by_cases hz : Good z
  · simp only [if_pos hz]
    have h := tendsto_W hz N (max t 0)
    have : bm z t = pathN z N (max t 0) := by
      unfold bm
      rw [if_pos hz]
    rw [this]
    exact h
  · simp only [if_neg hz]
    rw [bm_of_not_good hz]
    exact tendsto_const_nhds

#print axioms bm_cont
#print axioms bm_zero
#print axioms bm_dyadic
#print axioms measurable_bm
end ORRW.Theorem11.Coupling.Levy
