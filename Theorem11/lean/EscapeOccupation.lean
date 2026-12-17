/-
  Task 72, part 3.  The first analytic step of Lemma `flux`: the occupation upper bound.

  Checked in the cumulative escape selection build. See README.md.

  Manuscript (proof of Lemma `flux`): "Let `E` be the disjoint union of radius-`l/3` balls about the separated
  points ... The integrated Gaussian density is bounded by `C|x−y|^{2−d}`.  Splitting the integral at radius
  `|E|^{1/d}` yields `sup_x E_x ∫_0^∞ 1_E(B_t^Q) dt ≤ C|E|^{2/d} ≤ C k^{2/d} l²`."

  Proved here at the integer times (those used by every comparison in the bundle), from the checked
  small-ball bound `smallBall` and nothing else:
  * `nearSet_le_one`, `nearSet_le`: at time `n ≥ 1` the probability that `y + B_n` is within `ρ` of one of the
    `k` centres is at most `min(1, k e^{1/2} (ρ²/(0.9 n))^{d/2})`, uniformly in the start `y`.
  * `rpow_split`: `(q/n)^{d/2} ≤ (q/n₀)^{d/2−2} (q/n)²` for `n ≥ n₀`, `d ≥ 4`.
  * `inv_sq_tail`: `Σ_{i<M} (n₀+1+i)^{-2} ≤ 1/n₀`.
  * `occupation_upper`: for every cutoff `n₀ ≥ 1`, uniformly in the start and the horizon `N`,
    `Σ_{n=1}^{N} P(y + B_n ∈ E_ρ) ≤ n₀ + k e^{1/2} (ρ²/(0.9n₀))^{d/2−2} (ρ²/0.9)² / n₀`.
  * `occupation_upper_four`: in dimension four, with `n₀ = ⌈√k ρ²/0.9⌉`,
    `Σ_{n=1}^{N} P(y + B_n ∈ E_ρ) ≤ (1 + e^{1/2}) √k ρ²/0.9 + 1`, i.e. `C k^{2/d} l²` with `ρ = l/3`.
-/
import EscapeSelection

open MeasureTheory ProbabilityTheory Finset
open scoped Classical

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.PathMaximum
open ORRW.Theorem11.Occupation

section Occupation

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The event that `y + B_n` is within `ρ` of one of the centres. -/
def nearSet (B : OccupationBrownian d Ξ) (y : Cell d) (E : Finset (Cell d)) (ρ : ℝ) (n : ℕ) :
    Set Ξ :=
  {b | ∃ x ∈ E, ‖y + B.path (n : ℝ) b - x‖ ≤ ρ}

theorem nearSet_le_one (B : OccupationBrownian d Ξ) (y : Cell d) (E : Finset (Cell d)) (ρ : ℝ)
    (n : ℕ) : B.law.real (nearSet B y E ρ n) ≤ 1 := by
  haveI := B.probability
  calc B.law.real (nearSet B y E ρ n) ≤ B.law.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := measureReal_univ_eq_one

theorem nearSet_le (B : OccupationBrownian d Ξ) (y : Cell d) (E : Finset (Cell d)) {ρ : ℝ}
    (hρ : 0 < ρ) (n : ℕ) (hn : 1 ≤ n) :
    B.law.real (nearSet B y E ρ n) ≤
      (E.card : ℝ) * (Real.exp (1 / 2) * (ρ ^ 2 / (0.9 * (n : ℝ))) ^ ((d : ℝ) / 2)) := by
  haveI := B.probability
  have sub : nearSet B y E ρ n ⊆ ⋃ x ∈ E, {b | ‖B.path (n : ℝ) b - (x - y)‖ ≤ ρ} := by
    intro b hb
    obtain ⟨x, hx, hd⟩ := hb
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    show ‖B.path (n : ℝ) b - (x - y)‖ ≤ ρ
    have e : B.path (n : ℝ) b - (x - y) = y + B.path (n : ℝ) b - x := by abel
    rw [e]
    exact hd
  calc B.law.real (nearSet B y E ρ n)
      ≤ B.law.real (⋃ x ∈ E, {b | ‖B.path (n : ℝ) b - (x - y)‖ ≤ ρ}) := measureReal_mono sub
    _ ≤ ∑ x ∈ E, B.law.real {b | ‖B.path (n : ℝ) b - (x - y)‖ ≤ ρ} :=
        measureReal_biUnion_finset_le E _
    _ ≤ ∑ _x ∈ E, Real.exp (1 / 2) * (ρ ^ 2 / (0.9 * (n : ℝ))) ^ ((d : ℝ) / 2) :=
        Finset.sum_le_sum (fun x _ => smallBall B n hn hρ (x - y))
    _ = (E.card : ℝ) * (Real.exp (1 / 2) * (ρ ^ 2 / (0.9 * (n : ℝ))) ^ ((d : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- `(q/n)^{d/2} ≤ (q/n₀)^{d/2-2} (q/n)²` for `n₀ ≤ n`. -/
theorem rpow_split (hd : 4 ≤ d) {q n0 n : ℝ} (hq : 0 < q) (hn0 : 0 < n0) (hle : n0 ≤ n) :
    (q / n) ^ ((d : ℝ) / 2) ≤ (q / n0) ^ ((d : ℝ) / 2 - 2) * (q / n) ^ 2 := by
  have hn : 0 < n := lt_of_lt_of_le hn0 hle
  have hx : 0 < q / n := div_pos hq hn
  have hexp : 0 ≤ (d : ℝ) / 2 - 2 := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have e : (q / n) ^ ((d : ℝ) / 2) = (q / n) ^ ((d : ℝ) / 2 - 2) * (q / n) ^ 2 := by
    rw [← Real.rpow_natCast (q / n) 2, ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact Real.rpow_le_rpow hx.le (div_le_div_of_nonneg_left hq.le hn0 hle) hexp

/-- `Σ_{i<M} (n₀+1+i)^{-2} ≤ 1/n₀ - 1/(n₀+M)`. -/
theorem inv_sq_tail_aux {n0 : ℝ} (hn0 : 0 < n0) (M : ℕ) :
    ∑ i ∈ range M, 1 / (n0 + 1 + (i : ℝ)) ^ 2 ≤ 1 / n0 - 1 / (n0 + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hm : 0 < n0 + (M : ℝ) := by positivity
    have hm0 : n0 + (M : ℝ) ≠ 0 := hm.ne'
    have hm1 : n0 + ((M : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : (n0 + (M : ℝ)) * (n0 + (M : ℝ) + 1) ≠ 0 := by positivity
    have e1 : 1 / (n0 + (M : ℝ)) - 1 / (n0 + ((M : ℝ) + 1)) =
        1 / ((n0 + M) * (n0 + M + 1)) := by
      field_simp
      ring_nf; simp
    have e2 : n0 + 1 + (M : ℝ) = n0 + M + 1 := by ring
    have step : 1 / (n0 + 1 + (M : ℝ)) ^ 2 ≤ 1 / ((n0 + M) * (n0 + M + 1)) := by
      rw [e2]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [hm]
    linarith [ih, step, e1]

theorem inv_sq_tail {n0 : ℝ} (hn0 : 0 < n0) (M : ℕ) :
    ∑ i ∈ range M, 1 / (n0 + 1 + (i : ℝ)) ^ 2 ≤ 1 / n0 := by
  have h := inv_sq_tail_aux hn0 M
  have : 0 ≤ 1 / (n0 + (M : ℝ)) := by positivity
  linarith

/-- **The occupation upper bound** at the integer times `1, …, N`, for any cutoff `n₀ ≥ 1`, uniformly in
the start `y` and in `N`. -/
theorem occupation_upper (hd : 4 ≤ d) (B : OccupationBrownian d Ξ) (y : Cell d) (E : Finset (Cell d))
    {ρ : ℝ} (hρ : 0 < ρ) (n0 : ℕ) (hn0 : 1 ≤ n0) (N : ℕ) :
    ∑ i ∈ range N, B.law.real (nearSet B y E ρ (i + 1)) ≤
      (n0 : ℝ) + (E.card : ℝ) * Real.exp (1 / 2) *
        (ρ ^ 2 / (0.9 * (n0 : ℝ))) ^ ((d : ℝ) / 2 - 2) * ((ρ ^ 2 / 0.9) ^ 2 / n0) := by
  haveI := B.probability
  set f : ℕ → ℝ := fun i => B.law.real (nearSet B y E ρ (i + 1)) with hf
  have f0 : ∀ i, 0 ≤ f i := fun i => measureReal_nonneg
  have hn0R : (0 : ℝ) < n0 := by exact_mod_cast hn0
  have q0 : 0 < ρ ^ 2 / 0.9 := by positivity
  have mono : ∑ i ∈ range N, f i ≤ ∑ i ∈ range (n0 + N), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => f0 i)
  rw [Finset.sum_range_add] at mono
  have head : ∑ i ∈ range n0, f i ≤ n0 := by
    have h := Finset.sum_le_card_nsmul (range n0) f 1 (fun i _ => nearSet_le_one B y E ρ (i + 1))
    rw [Finset.card_range, nsmul_eq_mul, mul_one] at h
    exact h
  -- the tail
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (E.card : ℝ) * Real.exp (1 / 2) *
      (ρ ^ 2 / (0.9 * (n0 : ℝ))) ^ ((d : ℝ) / 2 - 2) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have term : ∀ i, f (n0 + i) ≤ K * ((ρ ^ 2 / 0.9) ^ 2 * (1 / ((n0 : ℝ) + 1 + (i : ℝ)) ^ 2)) := by
    intro i
    have hn : 1 ≤ n0 + i + 1 := by omega
    have h1 := nearSet_le B y E hρ (n0 + i + 1) hn
    have cast : ((n0 + i + 1 : ℕ) : ℝ) = (n0 : ℝ) + 1 + (i : ℝ) := by push_cast; ring
    rw [cast] at h1
    have hle : (n0 : ℝ) ≤ (n0 : ℝ) + 1 + (i : ℝ) := by
      have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
      linarith
    have h2 := rpow_split hd q0 hn0R hle
    have e1 : ρ ^ 2 / (0.9 * ((n0 : ℝ) + 1 + (i : ℝ))) = (ρ ^ 2 / 0.9) / ((n0 : ℝ) + 1 + (i : ℝ)) :=
      (div_div _ _ _).symm
    have e2 : ρ ^ 2 / (0.9 * (n0 : ℝ)) = (ρ ^ 2 / 0.9) / (n0 : ℝ) := (div_div _ _ _).symm
    have e3 : ((ρ ^ 2 / 0.9) / ((n0 : ℝ) + 1 + (i : ℝ))) ^ 2 =
        (ρ ^ 2 / 0.9) ^ 2 * (1 / ((n0 : ℝ) + 1 + (i : ℝ)) ^ 2) := by
      rw [div_pow]; ring
    show B.law.real (nearSet B y E ρ (n0 + i + 1)) ≤ _
    rw [e1] at h1
    rw [hK, e2]
    rw [e3] at h2
    have hc0 : 0 ≤ (E.card : ℝ) * Real.exp (1 / 2) := by positivity
    calc B.law.real (nearSet B y E ρ (n0 + i + 1))
        ≤ (E.card : ℝ) * (Real.exp (1 / 2) *
            ((ρ ^ 2 / 0.9) / ((n0 : ℝ) + 1 + (i : ℝ))) ^ ((d : ℝ) / 2)) := h1
      _ = (E.card : ℝ) * Real.exp (1 / 2) *
            ((ρ ^ 2 / 0.9) / ((n0 : ℝ) + 1 + (i : ℝ))) ^ ((d : ℝ) / 2) := by ring
      _ ≤ (E.card : ℝ) * Real.exp (1 / 2) * (((ρ ^ 2 / 0.9) / (n0 : ℝ)) ^ ((d : ℝ) / 2 - 2) *
            ((ρ ^ 2 / 0.9) ^ 2 * (1 / ((n0 : ℝ) + 1 + (i : ℝ)) ^ 2))) :=
          mul_le_mul_of_nonneg_left h2 hc0
      _ = _ := by ring
  have tail : ∑ i ∈ range N, f (n0 + i) ≤ K * ((ρ ^ 2 / 0.9) ^ 2 / n0) := by
    calc ∑ i ∈ range N, f (n0 + i)
        ≤ ∑ i ∈ range N, K * ((ρ ^ 2 / 0.9) ^ 2 * (1 / ((n0 : ℝ) + 1 + (i : ℝ)) ^ 2)) :=
          Finset.sum_le_sum (fun i _ => term i)
      _ = K * ((ρ ^ 2 / 0.9) ^ 2 * ∑ i ∈ range N, 1 / ((n0 : ℝ) + 1 + (i : ℝ)) ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ K * ((ρ ^ 2 / 0.9) ^ 2 * (1 / (n0 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_sq_tail hn0R N)
            (sq_nonneg _)) K0
      _ = K * ((ρ ^ 2 / 0.9) ^ 2 / n0) := by ring
  rw [← hK]
  linarith [mono, head, tail]

/-- **Dimension four**: the occupation of `k` balls of radius `ρ` at the integer times is at most
`(1 + e^{1/2}) √k ρ²/0.9 + 1`, uniformly in the start and the horizon. -/
theorem occupation_upper_four (hd : d = 4) (B : OccupationBrownian d Ξ) (y : Cell d)
    (E : Finset (Cell d)) {ρ : ℝ} (hρ : 0 < ρ) (hk : 1 ≤ E.card) (N : ℕ) :
    ∑ i ∈ range N, B.law.real (nearSet B y E ρ (i + 1)) ≤
      (1 + Real.exp (1 / 2)) * Real.sqrt E.card * (ρ ^ 2 / 0.9) + 1 := by
  have hk0 : (0 : ℝ) < E.card := by exact_mod_cast hk
  have hsq : 0 < Real.sqrt E.card := Real.sqrt_pos.mpr hk0
  have q0 : 0 < ρ ^ 2 / 0.9 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt E.card * (ρ ^ 2 / 0.9) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have hn0 : 1 ≤ ⌈s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr s0).ne'
  have up := occupation_upper (by omega) B y E hρ ⌈s⌉₊ hn0 N
  have hexp : (d : ℝ) / 2 - 2 = 0 := by subst hd; norm_num
  rw [hexp, Real.rpow_zero, mul_one] at up
  have c1 : (⌈s⌉₊ : ℝ) ≤ s + 1 := (Nat.ceil_lt_add_one s0.le).le
  have c2 : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
  have c3 : (ρ ^ 2 / 0.9) ^ 2 / (⌈s⌉₊ : ℝ) ≤ (ρ ^ 2 / 0.9) ^ 2 / s :=
    div_le_div_of_nonneg_left (sq_nonneg _) s0 c2
  have c4 : (E.card : ℝ) * ((ρ ^ 2 / 0.9) ^ 2 / s) = Real.sqrt E.card * (ρ ^ 2 / 0.9) := by
    rw [hs]
    have hs1 : Real.sqrt E.card ≠ 0 := hsq.ne'
    have hs2 : ρ ^ 2 / 0.9 ≠ 0 := q0.ne'
    calc (E.card : ℝ) * ((ρ ^ 2 / 0.9) ^ 2 / (Real.sqrt E.card * (ρ ^ 2 / 0.9)))
        = (Real.sqrt E.card * Real.sqrt E.card) *
            ((ρ ^ 2 / 0.9) ^ 2 / (Real.sqrt E.card * (ρ ^ 2 / 0.9))) := by
          rw [Real.mul_self_sqrt hk0.le]
      _ = Real.sqrt E.card * (ρ ^ 2 / 0.9) := by
          field_simp
          ring_nf; rw [Real.sq_sqrt hk0.le]; ring
  have c5 : (E.card : ℝ) * Real.exp (1 / 2) * ((ρ ^ 2 / 0.9) ^ 2 / (⌈s⌉₊ : ℝ)) ≤
      Real.exp (1 / 2) * (Real.sqrt E.card * (ρ ^ 2 / 0.9)) := by
    have h := mul_le_mul_of_nonneg_left c3 (by positivity : (0 : ℝ) ≤ (E.card : ℝ) * Real.exp (1 / 2))
    rw [← c4]
    linarith [h]
  have c1' : (⌈s⌉₊ : ℝ) ≤ Real.sqrt E.card * (ρ ^ 2 / 0.9) + 1 := by
    rw [← hs]
    exact c1
  linarith [up, c1', c5]

end Occupation

end ORRW.Theorem11.Coupling
