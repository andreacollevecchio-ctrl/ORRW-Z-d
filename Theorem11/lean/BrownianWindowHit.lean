/-
  Task 64, part 2b.  The probability that the occupation Brownian motion visits a small ball during a
  dyadic window of integer times.

  `window_hit`: for `d ≥ 4`, an integer `a ≥ 1`, a radius `b` with `3d ≤ b` and `5 b² ≤ a`, and any centre `w`,
      `P(∃ i ∈ [a, 2a], ‖B_i − w‖ ≤ b) ≤ cHit d · (b² / a)`,   `cHit d = 1500 d²`.
  Proof: let `K = ⌊b²/(9d²)⌋ ≥ 1`.  The first hit time `k ∈ [a, 2a]` of the `b`-ball is a function of the
  past `(B_j)_{j ≤ k}`; the next block `(B_{k+j} − B_k)_{j ≤ K}` stays in `b` with probability `≥ 1/2`
  (`block_max_good` and `exp(−x) ≤ 1/(1+x)`), independently of the past (`indep_past_block`).  On this
  event the `K+1` times `k, …, k+K` lie in the `2b`-ball, so a counting (Markov) argument gives
  `(K+1) · Σ_k P(E_k ∩ G_k) ≤ Σ_{i ≤ 2a+K} P(‖B_i − w‖ ≤ 2b)`, and each term is bounded by the small-ball
  estimate `smallBall` (`d ≥ 4` is used to turn `q^{d/2}` into `q²`).

  
-/
import BrownianTubeProbability
import BrownianSmallBall

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace Real

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation

/-- The window-hit constant. -/
noncomputable def cHit (d : ℕ) : ℝ := 1500 * (d : ℝ) ^ 2

theorem cHit_nonneg (d : ℕ) : 0 ≤ cHit d := by
  unfold cHit
  positivity

/-! ## 1. A counting (Markov) inequality -/

section Count

theorem markov_count {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a K : ℕ) (D : ℕ → Set Ω) (Ba : ℕ → Set Ω)
    (hD : ∀ k, MeasurableSet (D k)) (hBa : ∀ i, MeasurableSet (Ba i))
    (hdisj : ∀ k k', a ≤ k → a ≤ k' → k ≠ k' → ∀ c, c ∈ D k → c ∈ D k' → False)
    (hcov : ∀ k, a ≤ k → k ≤ 2 * a → ∀ c ∈ D k, ∀ j ≤ K, c ∈ Ba (k + j)) :
    ((K : ℝ) + 1) * ∑ k ∈ Finset.Icc a (2 * a), μ.real (D k) ≤
      ∑ i ∈ Finset.Icc a (2 * a + K), μ.real (Ba i) := by
  have hint : ∀ S : Set Ω, MeasurableSet S → Integrable (S.indicator (1 : Ω → ℝ)) μ :=
    fun S hS => (integrable_const (1 : ℝ)).indicator hS
  have e1 : ∑ k ∈ Finset.Icc a (2 * a), μ.real (D k) =
      ∫ c, ∑ k ∈ Finset.Icc a (2 * a), (D k).indicator (1 : Ω → ℝ) c ∂μ := by
    rw [integral_finset_sum _ (fun k _ => hint _ (hD k))]
    exact Finset.sum_congr rfl (fun k _ => (integral_indicator_one (hD k)).symm)
  have e2 : ∑ i ∈ Finset.Icc a (2 * a + K), μ.real (Ba i) =
      ∫ c, ∑ i ∈ Finset.Icc a (2 * a + K), (Ba i).indicator (1 : Ω → ℝ) c ∂μ := by
    rw [integral_finset_sum _ (fun i _ => hint _ (hBa i))]
    exact Finset.sum_congr rfl (fun i _ => (integral_indicator_one (hBa i)).symm)
  rw [e1, e2, ← integral_const_mul]
  refine integral_mono ((integrable_finset_sum _ (fun k _ => hint _ (hD k))).const_mul _)
    (integrable_finset_sum _ (fun i _ => hint _ (hBa i))) (fun c => ?_)
  show ((K : ℝ) + 1) * ∑ k ∈ Finset.Icc a (2 * a), (D k).indicator (1 : Ω → ℝ) c ≤
    ∑ i ∈ Finset.Icc a (2 * a + K), (Ba i).indicator (1 : Ω → ℝ) c
  by_cases hex : ∃ k ∈ Finset.Icc a (2 * a), c ∈ D k
  · obtain ⟨k0, hk0, hck0⟩ := hex
    have hk0' := Finset.mem_Icc.1 hk0
    have hsum1 : ∑ k ∈ Finset.Icc a (2 * a), (D k).indicator (1 : Ω → ℝ) c = 1 := by
      rw [Finset.sum_eq_single k0]
      · simp [Set.indicator_of_mem hck0]
      · intro k hkI hk
        have hnot : c ∉ D k := fun h => hdisj k k0 (Finset.mem_Icc.1 hkI).1 hk0'.1 hk c h hck0
        simp [Set.indicator_of_not_mem hnot]
      · intro h
        exact absurd hk0 h
    rw [hsum1, mul_one]
    have h1 : ∀ i ∈ Finset.Icc k0 (k0 + K), (Ba i).indicator (1 : Ω → ℝ) c = 1 := by
      intro i hi
      have hi' := Finset.mem_Icc.1 hi
      have hmem : c ∈ Ba i := by
        have := hcov k0 hk0'.1 hk0'.2 c hck0 (i - k0) (by omega)
        rwa [show k0 + (i - k0) = i by omega] at this
      simp [Set.indicator_of_mem hmem]
    have h2 : ∑ i ∈ Finset.Icc k0 (k0 + K), (Ba i).indicator (1 : Ω → ℝ) c = (K : ℝ) + 1 := by
      rw [Finset.sum_congr rfl h1]
      simp [show k0 + K + 1 - k0 = K + 1 by omega]
    have h3 : ∑ i ∈ Finset.Icc k0 (k0 + K), (Ba i).indicator (1 : Ω → ℝ) c ≤
        ∑ i ∈ Finset.Icc a (2 * a + K), (Ba i).indicator (1 : Ω → ℝ) c := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [Finset.mem_Icc] at hi ⊢
        omega
      · intro i _ _
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) c
    linarith
  · push_neg at hex
    have h0 : ∑ k ∈ Finset.Icc a (2 * a), (D k).indicator (1 : Ω → ℝ) c = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [Set.indicator_of_not_mem (hex k hk)]
    rw [h0, mul_zero]
    exact Finset.sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) c)

end Count

/-! ## 2. First hits and blocks -/

section Hits

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- First hit of the `b`-ball around `w` at time `k`, among the times `≥ a`. -/
def Ek (B : OccupationBrownian d Ξ) (w : EuclideanSpace ℝ (Fin d)) (a : ℕ) (b : ℝ) (k : ℕ) : Set Ξ :=
  {c | ‖B.path (k : ℝ) c - w‖ ≤ b ∧ ∀ i : ℕ, a ≤ i → i < k → b < ‖B.path (i : ℝ) c - w‖}

/-- The block after time `k` stays within `b` of its start for `K` steps. -/
def Gk (B : OccupationBrownian d Ξ) (K : ℕ) (b : ℝ) (k : ℕ) : Set Ξ :=
  {c | ∀ j ≤ K, ‖B.path ((k + j : ℕ) : ℝ) c - B.path (k : ℝ) c‖ ≤ b}

/-- The set of past paths corresponding to `Ek`. -/
def SE (w : EuclideanSpace ℝ (Fin d)) (a : ℕ) (b : ℝ) (k : ℕ) : Set (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) :=
  {x | ‖x (Fin.last k) - w‖ ≤ b} ∩
    ⋂ i : Fin (k + 1), {x | a ≤ i.val → i.val < k → b < ‖x i - w‖}

def SG (K : ℕ) (b : ℝ) : Set (Fin (K + 1) → EuclideanSpace ℝ (Fin d)) :=
  ⋂ l : Fin (K + 1), {y | ‖y l‖ ≤ b}

theorem measurableSet_SE (w : EuclideanSpace ℝ (Fin d)) (a : ℕ) (b : ℝ) (k : ℕ) :
    MeasurableSet (SE w a b k) := by
  have hm (i : Fin (k+1)) : Measurable (fun x : Fin (k+1) → EuclideanSpace ℝ (Fin d) => ‖x i - w‖) :=
    ((continuous_apply i).sub continuous_const).norm.measurable
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => ?_)
  · exact measurableSet_le (hm (Fin.last k))
      measurable_const
  · by_cases h1 : a ≤ i.val
    · by_cases h2 : i.val < k
      · simpa [h1, h2] using
          measurableSet_lt (measurable_const (a := b))
            (hm i)
      · simp [h2]
    · simp [h1]

theorem measurableSet_SG (K : ℕ) (b : ℝ) : MeasurableSet (SG (d := d) K b) :=
  MeasurableSet.iInter fun l =>
    measurableSet_le (measurable_norm.comp (measurable_pi_apply l)) measurable_const

theorem Ek_eq (B : OccupationBrownian d Ξ) (w : EuclideanSpace ℝ (Fin d)) (a : ℕ) (b : ℝ) (k : ℕ) :
    Ek B w a b k = (fun c (j : Fin (k + 1)) => B.path ((j.val : ℕ) : ℝ) c) ⁻¹' SE w a b k := by
  ext c
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, Set.mem_iInter.2 fun i => ?_⟩
    intro hai hik
    exact h2 i.val hai hik
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun i hai hik => ?_⟩
    have := Set.mem_iInter.1 h2 ⟨i, by omega⟩
    exact this hai hik

theorem Gk_eq (B : OccupationBrownian d Ξ) (K : ℕ) (b : ℝ) (k : ℕ) :
    Gk B K b k = (fun c (l : Fin (K + 1)) => B.path ((k + l.val : ℕ) : ℝ) c - B.path (k : ℝ) c) ⁻¹'
      SG K b := by
  ext c
  constructor
  · intro h
    refine Set.mem_iInter.2 fun l => ?_
    exact h l.val (by omega)
  · intro h j hj
    exact Set.mem_iInter.1 h ⟨j, by omega⟩

theorem measurableSet_Ek (B : OccupationBrownian d Ξ) (w : EuclideanSpace ℝ (Fin d)) (a : ℕ) (b : ℝ)
    (k : ℕ) : MeasurableSet (Ek B w a b k) := by
  rw [Ek_eq]
  refine measurableSet_SE w a b k |>.preimage ?_
  exact measurable_pi_iff.2 fun j => B.measurablePath _

theorem measurableSet_Gk (B : OccupationBrownian d Ξ) (K : ℕ) (b : ℝ) (k : ℕ) :
    MeasurableSet (Gk B K b k) := by
  rw [Gk_eq]
  refine measurableSet_SG K b |>.preimage ?_
  exact measurable_pi_iff.2 fun l => (B.measurablePath _).sub (B.measurablePath _)

theorem indep_E_G (B : OccupationBrownian d Ξ) (w : EuclideanSpace ℝ (Fin d)) (a K : ℕ) (b : ℝ) (k : ℕ) :
    B.law (Ek B w a b k ∩ Gk B K b k) = B.law (Ek B w a b k) * B.law (Gk B K b k) := by
  rw [Ek_eq, Gk_eq]
  exact (indep_past_block B k K).measure_inter_preimage_eq_mul _ _ (measurableSet_SE w a b k)
    (measurableSet_SG K b)

/-- A block of `K ≥ 1` steps, `K ≤ b²/(9d²)`, stays within `b` with probability `≥ 1/2`. -/
theorem prob_Gk (B : OccupationBrownian d Ξ) (hd : 1 ≤ d) {b : ℝ} (hb : 0 < b) (K : ℕ) (hK1 : 1 ≤ K)
    (hKle : (K : ℝ) ≤ b ^ 2 / (9 * (d : ℝ) ^ 2)) (k : ℕ) :
    1 / 2 ≤ B.law.real (Gk B K b k) := by
  haveI := B.probability
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have h : B.law.real (Gk B K b k)ᶜ ≤ (2 * d) * Real.exp (-((5 / (11 * d)) * (b ^ 2 / K))) :=
    block_max_good B hd k K hb
  have hsum := measureReal_add_measureReal_compl (μ := B.law) (measurableSet_Gk B K b k)
  rw [measureReal_univ_eq_one] at hsum
  -- exp (-x) ≤ 1 / (x + 1)
  set x : ℝ := (5 / (11 * d)) * (b ^ 2 / K)
  have hxlow : 45 * (d : ℝ) / 11 ≤ x := by
    have h1 : 9 * (d : ℝ) ^ 2 ≤ b ^ 2 / K := by
      rw [le_div_iff₀ hKpos]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 9 * (d : ℝ) ^ 2)).1 hKle
      linarith
    have h2 : (5 / (11 * (d : ℝ))) * (9 * (d : ℝ) ^ 2) ≤ x :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : (5 / (11 * (d : ℝ))) * (9 * (d : ℝ) ^ 2) = 45 * (d : ℝ) / 11 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    linarith
  have hxpos : 0 < x + 1 := by linarith
  have hexp : Real.exp (-x) ≤ (x + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hxpos (Real.add_one_le_exp x)
  have hfin : (2 * (d : ℝ)) * Real.exp (-x) ≤ 1 / 2 := by
    calc (2 * (d : ℝ)) * Real.exp (-x) ≤ (2 * (d : ℝ)) * (x + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hxpos]
          linarith
  linarith

end Hits

/-! ## 3. The window-hit bound -/

section Window

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1 / 2))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  linarith

/-- The `2b`-ball probability at an integer time `i ≥ a`. -/
theorem ball_prob_le (B : OccupationBrownian d Ξ) (hd : 4 ≤ d) (a : ℕ) (ha : 1 ≤ a) {b : ℝ}
    (hb : 0 < b) (hb5 : 5 * b ^ 2 ≤ a) (w : EuclideanSpace ℝ (Fin d)) (i : ℕ) (hi : a ≤ i) :
    B.law.real {c | ‖B.path (i : ℝ) c - w‖ ≤ 2 * b} ≤ 2 * (4 * b ^ 2 / (0.9 * (a : ℝ))) ^ 2 := by
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hi1 : 1 ≤ i := le_trans ha hi
  have hiR : (a : ℝ) ≤ i := by exact_mod_cast hi
  have h1 := smallBall B i hi1 (ρ := 2 * b) (by linarith) w
  set q : ℝ := 4 * b ^ 2 / (0.9 * (a : ℝ)) with hq
  have hqpos : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by positivity)]
    nlinarith
  have hbase : (2 * b) ^ 2 / (0.9 * (i : ℝ)) ≤ q := by
    rw [hq]
    have : (2 * b) ^ 2 = 4 * b ^ 2 := by ring
    rw [this]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have h2 : ((2 * b) ^ 2 / (0.9 * (i : ℝ))) ^ ((d : ℝ) / 2) ≤ q ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hbase (by positivity)
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : q ^ ((d : ℝ) / 2) ≤ q ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hqpos hq1 (by linarith)
  rw [Real.rpow_two] at h3
  calc B.law.real {c | ‖B.path (i : ℝ) c - w‖ ≤ 2 * b}
      ≤ Real.exp (1 / 2) * ((2 * b) ^ 2 / (0.9 * (i : ℝ))) ^ ((d : ℝ) / 2) := h1
    _ ≤ 2 * q ^ 2 :=
        mul_le_mul exp_half_le_two (h2.trans h3) (by positivity) (by norm_num)

set_option maxHeartbeats 900000 in
/-- **The window-hit bound.** -/
theorem window_hit (B : OccupationBrownian d Ξ) (hd : 4 ≤ d) (a : ℕ) (ha : 1 ≤ a) {b : ℝ}
    (hb3 : 3 * (d : ℝ) ≤ b) (hb5 : 5 * b ^ 2 ≤ a) (w : EuclideanSpace ℝ (Fin d)) :
    B.law.real {c | ∃ i : ℕ, a ≤ i ∧ i ≤ 2 * a ∧ ‖B.path (i : ℝ) c - w‖ ≤ b} ≤
      cHit d * (b ^ 2 / a) := by
  haveI := B.probability
  have hd1 : 1 ≤ d := by omega
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hbpos : 0 < b := by linarith
  have h9d : (0 : ℝ) < 9 * (d : ℝ) ^ 2 := by positivity
  -- the block length
  obtain ⟨K, hK1, hKle, hKlt⟩ : ∃ K : ℕ, 1 ≤ K ∧ (K : ℝ) ≤ b ^ 2 / (9 * (d : ℝ) ^ 2) ∧
      b ^ 2 / (9 * (d : ℝ) ^ 2) < K + 1 := by
    refine ⟨⌊b ^ 2 / (9 * (d : ℝ) ^ 2)⌋₊, ?_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
    apply Nat.le_floor
    rw [Nat.cast_one, one_le_div h9d]
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * (d : ℝ)) hb3 2
    nlinarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  -- the events
  let A : Set Ξ := {c | ∃ i : ℕ, a ≤ i ∧ i ≤ 2 * a ∧ ‖B.path (i : ℝ) c - w‖ ≤ b}
  let D : ℕ → Set Ξ := fun k => Ek B w a b k ∩ Gk B K b k
  let Ba : ℕ → Set Ξ := fun i => {c | ‖B.path (i : ℝ) c - w‖ ≤ 2 * b}
  have hDm : ∀ k, MeasurableSet (D k) := fun k => (measurableSet_Ek B w a b k).inter (measurableSet_Gk B K b k)
  have hBam : ∀ i, MeasurableSet (Ba i) := fun i =>
    measurableSet_le (measurable_norm.comp ((B.measurablePath _).sub measurable_const)) measurable_const
  -- (a) A is covered by the first-hit events
  have hcover : A ⊆ ⋃ k ∈ Finset.Icc a (2 * a), Ek B w a b k := by
    intro c hc
    obtain ⟨i0, hai0, hi0, hhit0⟩ := hc
    have hex : ∃ i : ℕ, a ≤ i ∧ ‖B.path (i : ℝ) c - w‖ ≤ b := ⟨i0, hai0, hhit0⟩
    obtain ⟨k, hkspec, hkmin⟩ : ∃ k : ℕ, (a ≤ k ∧ ‖B.path (k : ℝ) c - w‖ ≤ b) ∧
        ∀ i < k, ¬ (a ≤ i ∧ ‖B.path (i : ℝ) c - w‖ ≤ b) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
    have hkle : k ≤ i0 := by
      by_contra hcon
      exact hkmin i0 (by omega) ⟨hai0, hhit0⟩
    simp only [Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨k, ⟨hkspec.1, by omega⟩, hkspec.2, fun i hai hik => ?_⟩
    by_contra hcon
    push_neg at hcon
    exact hkmin i hik ⟨hai, hcon⟩
  -- (b) E_k has probability at most twice P(E_k ∩ G_k)
  have hEG : ∀ k, B.law.real (Ek B w a b k) ≤ 2 * B.law.real (D k) := by
    intro k
    have hind := indep_E_G B w a K b k
    have hG := prob_Gk B hd1 hbpos K hK1 hKle k
    have hreal : B.law.real (D k) = B.law.real (Ek B w a b k) * B.law.real (Gk B K b k) := by
      show B.law.real (Ek B w a b k ∩ Gk B K b k) = _
      rw [measureReal_def, measureReal_def, measureReal_def, hind, ENNReal.toReal_mul]
    rw [hreal]
    have hE0 : 0 ≤ B.law.real (Ek B w a b k) := measureReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hG hE0]
  -- (c) disjointness and coverage of the blocks
  have hdisj : ∀ k k', a ≤ k → a ≤ k' → k ≠ k' → ∀ c, c ∈ D k → c ∈ D k' → False := by
    intro k k' hak hak' hne c hk hk'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd hk.1.1 (not_le.2 (hk'.1.2 k hak hlt))
    · exact absurd hk'.1.1 (not_le.2 (hk.1.2 k' hak' hlt))
  have hcov : ∀ k, a ≤ k → k ≤ 2 * a → ∀ c ∈ D k, ∀ j ≤ K, c ∈ Ba (k + j) := by
    intro k _ _ c hc j hj
    have h1 : ‖B.path (k : ℝ) c - w‖ ≤ b := hc.1.1
    have h2 : ‖B.path ((k + j : ℕ) : ℝ) c - B.path (k : ℝ) c‖ ≤ b := hc.2 j hj
    show ‖B.path ((k + j : ℕ) : ℝ) c - w‖ ≤ 2 * b
    have e : B.path ((k + j : ℕ) : ℝ) c - w =
        (B.path ((k + j : ℕ) : ℝ) c - B.path (k : ℝ) c) + (B.path (k : ℝ) c - w) := by abel
    rw [e]
    calc _ ≤ ‖B.path ((k + j : ℕ) : ℝ) c - B.path (k : ℝ) c‖ + ‖B.path (k : ℝ) c - w‖ :=
          norm_add_le _ _
      _ ≤ 2 * b := by linarith
  have hcount := markov_count B.law a K D Ba hDm hBam hdisj hcov
  -- (d) chain of inequalities
  have hA : B.law.real A ≤ ∑ k ∈ Finset.Icc a (2 * a), B.law.real (Ek B w a b k) :=
    (measureReal_mono hcover).trans (measureReal_biUnion_finset_le _ _)
  have hA2 : B.law.real A ≤ 2 * ∑ k ∈ Finset.Icc a (2 * a), B.law.real (D k) := by
    refine hA.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hEG k)
  have h09 : (0.9 : ℝ) = 9 / 10 := by norm_num
  have hBsum : ∑ i ∈ Finset.Icc a (2 * a + K), B.law.real (Ba i) ≤
      ((a : ℝ) + K + 1) * (2 * (4 * b ^ 2 / (0.9 * (a : ℝ))) ^ 2) := by
    have hterm : ∀ i ∈ Finset.Icc a (2 * a + K),
        B.law.real (Ba i) ≤ 2 * (4 * b ^ 2 / (0.9 * (a : ℝ))) ^ 2 := by
      intro i hi
      exact ball_prob_le B hd a ha hbpos hb5 w i (Finset.mem_Icc.1 hi).1
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hn : (2 * a + K + 1 - a : ℕ) = a + K + 1 := by omega
    rw [hn, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  set S : ℝ := ∑ k ∈ Finset.Icc a (2 * a), B.law.real (D k)
  set q : ℝ := 4 * b ^ 2 / (0.9 * (a : ℝ)) with hq
  set PA : ℝ := B.law.real A
  have hPA0 : 0 ≤ PA := measureReal_nonneg
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  -- numerical facts
  have hb12 : 12 ≤ b := by linarith
  have hb144 : 144 ≤ b ^ 2 := by nlinarith
  have ha720 : 720 ≤ (a : ℝ) := by linarith
  have hd16 : 16 ≤ (d : ℝ) ^ 2 := by nlinarith
  set u : ℝ := b ^ 2 / (9 * (d : ℝ) ^ 2) with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu9 : 9 * (d : ℝ) ^ 2 * u = b ^ 2 := by
    rw [hu, mul_comm]
    exact div_mul_cancel₀ _ h9d.ne'
  have huA : u ≤ (a : ℝ) / 720 := by nlinarith
  have hKb : (a : ℝ) + K + 1 ≤ 2 * a := by linarith
  have hmain : PA * ((K : ℝ) + 1) ≤ 8 * a * q ^ 2 := by
    have h1 : ((K : ℝ) + 1) * S ≤ ((a : ℝ) + K + 1) * (2 * q ^ 2) := hcount.trans hBsum
    have h2 : PA * ((K : ℝ) + 1) ≤ (2 * S) * ((K : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hA2 (by positivity)
    have h3 : ((a : ℝ) + K + 1) * (2 * q ^ 2) ≤ (2 * a) * (2 * q ^ 2) :=
      mul_le_mul_of_nonneg_right hKb (by positivity)
    nlinarith [h1, h2, h3]
  have hPAu : PA * u ≤ 8 * a * q ^ 2 :=
    (mul_le_mul_of_nonneg_left hKlt.le hPA0).trans hmain
  set y : ℝ := b ^ 2 / a with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hay : (a : ℝ) * y = b ^ 2 := by
    rw [hy, mul_comm]
    exact div_mul_cancel₀ _ hapos.ne'
  have hqy : q = (40 / 9) * y := by
    rw [hq, hy, h09]
    ring
  have e1 : 8 * (a : ℝ) * q ^ 2 = (12800 / 81) * b ^ 2 * y := by
    rw [hqy]
    have : 8 * (a : ℝ) * ((40 / 9) * y) ^ 2 = (12800 / 81) * ((a : ℝ) * y) * y := by ring
    rw [this, hay]
  have e2 : (1500 * (d : ℝ) ^ 2 * y) * u = (1500 / 9) * b ^ 2 * y := by
    calc (1500 * (d : ℝ) ^ 2 * y) * u = (1500 / 9) * y * (9 * (d : ℝ) ^ 2 * u) := by ring
      _ = (1500 / 9) * b ^ 2 * y := by rw [hu9]; ring
  have hby : 0 ≤ b ^ 2 * y := mul_nonneg (sq_nonneg b) hy0
  have hfin : PA * u ≤ (1500 * (d : ℝ) ^ 2 * y) * u := by
    rw [e2]
    rw [e1] at hPAu
    nlinarith [hPAu, hby]
  have hres : PA ≤ 1500 * (d : ℝ) ^ 2 * y := le_of_mul_le_mul_right hfin hu0
  show PA ≤ cHit d * y
  unfold cHit
  exact hres

end Window

end ORRW.Theorem11.Coupling

#print axioms ORRW.Theorem11.Coupling.window_hit
