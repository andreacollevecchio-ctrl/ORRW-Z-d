import JumpClockTimeChange
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.CompactOpen
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
Task 38: the proposal-clock limit of Section "Diffusion on the jump chain".

## Part A: the dyadic covariance limit (`dyadic_covariance_limit`)
From `‖V_{i+j} - V_i - V_j‖ ≤ C (i+j)^{.56}` (`i,j ≥ 1`, in any complete real normed space, e.g. matrices)
we construct `L(n) = lim_k 2^{-k} V_{2^k n}` (`dy`, `dy_cauchy`), prove it additive,
hence `L(n) = n Q∞` with `Q∞ = L(1)`, and get
`‖V_n - n Q∞‖ ≤ C' n^{.56}` (`dyadic_covariance_limit`) and `V_n/n → Q∞`
(`normalized_tendsto`, with rate `n^{-.44}`).  `spectral_transfer`: any continuous linear functional
(e.g. `M ↦ ⟨u, M u⟩`) whose values on `V_n` obey two-sided bounds `lo n - K n^{.56} ≤ · ≤ hi n + K n^{.56}`
has `lo ≤ q(Q∞) ≤ hi`; with `lo = .9‖u‖², hi = 1.1‖u‖²` this is `.9 Id ≤ Q∞ ≤ 1.1 Id`.

## Part B: convergence in law of the interpolated proposal path (`proposal_path_limit`)
Inputs: a finite set `ι` of starting types; random paths `Y n i` (normalized coordinates `Γ^{-1/2}πX`,
rescaled and linearly interpolated on `[0,T]`) and Brownian proxies `Bm n i` of the Brownian coupling at
horizon `m_n = ⌈nT⌉` with law `brownY (V_{m_n}/m_n)` (the matrix is common to all starting types), a coupling
error tending to zero in probability for every type, continuity of `Q ↦ brownY Q`, and `V_{m_n}/m_n → Q∞`
(Part A).  Conclusion: for every `i`, `law (Y n i) ⇒ brownY Q∞` (`converging_together` of Task 34), uniformly
over `i` in integrals of bounded continuous functionals (`proposal_path_limit_uniform`), and, after the
change of coordinates `X = A Y` with `A = Γ^{1/2}`, `law (X n i) ⇒ brownX (A Q∞ Aᵀ)` — the covariance
`Σ_tick = Γ^{1/2} Q∞ Γ^{1/2}`.  `tick_functional_limit` is the form consumed by Task 34's
`JumpClockTimeChange.jump_functional_limit` (its hypothesis `hlim` with `brown' Vt := brownX Σ_tick`).

## Remaining hypotheses (inputs)
The splice estimate `‖V_{i+j}-V_i-V_j‖ ≤ C (i+j)^{.56}` (Lemma `bm`); the Brownian coupling error `→ 0` in
probability (Lemma `bm`, `BrownianCoupling.lean`); the law of the Brownian proxy and continuity of the
Brownian law in the covariance (`hlawB`, `hcont`); the identification of the covariance of
`A ∘ (Brownian)` (`hA`); the Borel structures on path spaces and measurability of the random paths.
-/

open Filter Topology MeasureTheory Set Metric ORRW.JumpClockTimeChange
open scoped ENNReal NNReal

namespace ORRW.ProposalClockInvariance

/-! ## Part A: dyadic limit -/

/-- The contraction ratio `2^{.56}/2 = 2^{-.44}`. -/
noncomputable def ratio : ℝ := (2 : ℝ) ^ (0.56 : ℝ) / 2

theorem ratio_pos : 0 < ratio := by unfold ratio; positivity

theorem ratio_lt_one : ratio < 1 := by
  unfold ratio
  have : (2 : ℝ) ^ (0.56 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  rw [Real.rpow_one] at this
  linarith

section Dyadic

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- `2^{-k} V_{2^k n}`. -/
noncomputable def dy (V : ℕ → M) (n k : ℕ) : M := (((2 : ℝ) ^ k)⁻¹) • V (2 ^ k * n)

theorem pow_ratio (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * x) ^ (0.56 : ℝ) = ratio ^ k * x ^ (0.56 : ℝ) := by
  rw [Real.mul_rpow (by positivity) hx,
    ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) (0.56 : ℝ) k]
  unfold ratio
  rw [div_pow]
  ring

/-- The defect of the dyadic approximants. -/
theorem defect (V : ℕ → M) (C : ℝ)
    (hV : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ‖V (i + j) - V i - V j‖ ≤ C * ((i + j : ℕ) : ℝ) ^ (0.56 : ℝ))
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (k : ℕ) :
    ‖dy V (i + j) k - dy V i k - dy V j k‖ ≤ C * ((i + j : ℕ) : ℝ) ^ (0.56 : ℝ) * ratio ^ k := by
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
  have e : dy V (i + j) k - dy V i k - dy V j k =
      (((2 : ℝ) ^ k)⁻¹) • (V (2 ^ k * i + 2 ^ k * j) - V (2 ^ k * i) - V (2 ^ k * j)) := by
    unfold dy
    rw [mul_add, smul_sub, smul_sub]
  have h1 : 1 ≤ 2 ^ k * i := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 1 ≤ 2 ^ k * j := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h3 := hV _ _ h1 h2
  have hc : ((2 ^ k * i + 2 ^ k * j : ℕ) : ℝ) = (2 : ℝ) ^ k * ((i + j : ℕ) : ℝ) := by
    push_cast; ring
  rw [hc] at h3
  rw [e, norm_smul, Real.norm_of_nonneg hpos.le]
  calc ((2 : ℝ) ^ k)⁻¹ * ‖V (2 ^ k * i + 2 ^ k * j) - V (2 ^ k * i) - V (2 ^ k * j)‖
      ≤ ((2 : ℝ) ^ k)⁻¹ * (C * ((2 : ℝ) ^ k * ((i + j : ℕ) : ℝ)) ^ (0.56 : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 hpos.le
    _ = C * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * ((i + j : ℕ) : ℝ)) ^ (0.56 : ℝ)) := by ring
    _ = C * ((i + j : ℕ) : ℝ) ^ (0.56 : ℝ) * ratio ^ k := by
        rw [pow_ratio k _ (Nat.cast_nonneg _)]; ring

/-- Successive differences of `dy V n k` decay geometrically. -/
theorem dy_step (V : ℕ → M) (C : ℝ)
    (hV : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ‖V (i + j) - V i - V j‖ ≤ C * ((i + j : ℕ) : ℝ) ^ (0.56 : ℝ))
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    dist (dy V n k) (dy V n (k + 1)) ≤ (C * ((n + n : ℕ) : ℝ) ^ (0.56 : ℝ) / 2) * ratio ^ k := by
  have h1 : dy V n (k + 1) = (1 / 2 : ℝ) • dy V (n + n) k := by
    unfold dy
    rw [show 2 ^ (k + 1) * n = 2 ^ k * (n + n) by ring, smul_smul]
    congr 1
    rw [pow_succ]
    field_simp
    ring
  have h2 : dy V n k - dy V n (k + 1) =
      (-(1 / 2 : ℝ)) • (dy V (n + n) k - dy V n k - dy V n k) := by
    rw [h1]
    module
  rw [dist_eq_norm, h2, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have := defect V C hV hn hn k
  calc 1 / 2 * ‖dy V (n + n) k - dy V n k - dy V n k‖
      ≤ 1 / 2 * (C * ((n + n : ℕ) : ℝ) ^ (0.56 : ℝ) * ratio ^ k) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
    _ = _ := by ring

theorem dy_cauchy (V : ℕ → M) (C : ℝ)
    (hV : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ‖V (i + j) - V i - V j‖ ≤ C * ((i + j : ℕ) : ℝ) ^ (0.56 : ℝ))
    {n : ℕ} (hn : 1 ≤ n) : CauchySeq (dy V n) :=
  cauchySeq_of_le_geometric ratio _ ratio_lt_one (dy_step V C hV hn)

variable [CompleteSpace M]

/-- **The dyadic limit** `Q∞`: additive limit, linear in `n`, with rate `C' n^{.56}`. -/
theorem dyadic_covariance_limit_explicit (V : ℕ → M) (C : ℝ)
    (hV : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ‖V (i + j) - V i - V j‖ ≤ C * ((i + j : ℕ) : ℝ) ^ (0.56 : ℝ)) :
    ∃ Q : M, ∀ n : ℕ, 1 ≤ n → ‖V n - (n : ℝ) • Q‖ ≤
      (C * (2 : ℝ) ^ (0.56 : ℝ) / 2 / (1 - ratio)) * (n : ℝ) ^ (0.56 : ℝ) := by
  have hex : ∀ n : ℕ, ∃ l : M, 1 ≤ n → Tendsto (dy V n) atTop (𝓝 l) := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (dy_cauchy V C hV hn)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose L hL using hex
  -- additivity
  have hadd : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → L (i + j) = L i + L j := by
    intro i j hi hj
    have hij : 1 ≤ i + j := by omega
    have hlim : Tendsto (fun k => dy V (i + j) k - dy V i k - dy V j k) atTop
        (𝓝 (L (i + j) - L i - L j)) :=
      ((hL _ hij).sub (hL _ hi)).sub (hL _ hj)
    have hzero : Tendsto (fun k => dy V (i + j) k - dy V i k - dy V j k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k => C * ((i + j : ℕ) : ℝ) ^ (0.56 : ℝ) * ratio ^ k)
        (fun k => defect V C hV hi hj k) ?_
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_lt_one).const_mul
        (C * ((i + j : ℕ) : ℝ) ^ (0.56 : ℝ))
      simpa using this
    have := tendsto_nhds_unique hlim hzero
    rw [sub_sub, sub_eq_zero] at this
    rw [this]
  have hlin : ∀ n : ℕ, 1 ≤ n → L n = (n : ℝ) • L 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [hadd n 1 hn le_rfl, ih]
      push_cast
      rw [add_smul, one_smul]
  refine ⟨L 1, fun n hn => ?_⟩
  have hd := dist_le_of_le_geometric_of_tendsto₀ ratio (C * ((n + n : ℕ) : ℝ) ^ (0.56 : ℝ) / 2)
    ratio_lt_one (dy_step V C hV hn) (hL n hn)
  have e0 : dy V n 0 = V n := by simp [dy]
  rw [e0, dist_eq_norm, hlin n hn] at hd
  refine hd.trans (le_of_eq ?_)
  have hc : ((n + n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [hc, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  ring

theorem dyadic_covariance_limit (V : ℕ → M) (C : ℝ)
    (hV : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ‖V (i + j) - V i - V j‖ ≤ C * ((i + j : ℕ) : ℝ) ^ (0.56 : ℝ)) :
    ∃ (Q : M) (C' : ℝ), ∀ n : ℕ, 1 ≤ n → ‖V n - (n : ℝ) • Q‖ ≤ C' * (n : ℝ) ^ (0.56 : ℝ) := by
  obtain ⟨Q,h⟩ := dyadic_covariance_limit_explicit V C hV
  exact ⟨Q,_,h⟩

end Dyadic

section Normalized

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

theorem tendsto_rpow_nat_neg : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(0.44 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.44)).comp tendsto_natCast_atTop_atTop

theorem rpow_div_self {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (0.56 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(0.44 : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_sub_one hn']
  norm_num

/-- `V_n / n → Q∞`, with rate `C' n^{-.44}`. -/
theorem normalized_tendsto (V : ℕ → M) (Q : M) (C' : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → ‖V n - (n : ℝ) • Q‖ ≤ C' * (n : ℝ) ^ (0.56 : ℝ)) :
    Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • V n) atTop (𝓝 Q) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n : ℕ => C' * (n : ℝ) ^ (-(0.44 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_rpow_nat_neg.const_mul C'
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ((n : ℝ)⁻¹) • V n - Q = ((n : ℝ)⁻¹) • (V n - (n : ℝ) • Q) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hn'.ne', one_smul]
  rw [e, norm_smul, norm_inv, Real.norm_natCast, ← rpow_div_self hn]
  calc (n : ℝ)⁻¹ * ‖V n - (n : ℝ) • Q‖ ≤ (n : ℝ)⁻¹ * (C' * (n : ℝ) ^ (0.56 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h n hn) (inv_nonneg.2 hn'.le)
    _ = C' * ((n : ℝ) ^ (0.56 : ℝ) / (n : ℝ)) := by ring

/-- Use the covariance at the actual integer horizon of a path on `[0,T]`. -/
theorem normalized_at_horizon (V : ℕ → M) (Q : M) (C' T : ℝ) (hT : 0 < T)
    (h : ∀ n : ℕ, 1 ≤ n → ‖V n - (n : ℝ) • Q‖ ≤ C' * (n : ℝ) ^ (0.56 : ℝ)) :
    Tendsto (fun n : ℕ => ((⌈(n : ℝ) * T⌉₊ : ℝ)⁻¹) • V ⌈(n : ℝ) * T⌉₊) atTop (𝓝 Q) :=
  (normalized_tendsto V Q C' h).comp
    (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT))

/-- **Spectral bounds pass to `Q∞`.**  `q` is a continuous linear functional (e.g. `M ↦ ⟨u, M u⟩`). -/
theorem spectral_transfer (V : ℕ → M) (Q : M) (C' : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → ‖V n - (n : ℝ) • Q‖ ≤ C' * (n : ℝ) ^ (0.56 : ℝ))
    (q : M →L[ℝ] ℝ) (lo hi K : ℝ)
    (hlo : ∀ n : ℕ, 1 ≤ n → lo * n - K * (n : ℝ) ^ (0.56 : ℝ) ≤ q (V n))
    (hhi : ∀ n : ℕ, 1 ≤ n → q (V n) ≤ hi * n + K * (n : ℝ) ^ (0.56 : ℝ)) :
    lo ≤ q Q ∧ q Q ≤ hi := by
  have hT : Tendsto (fun n : ℕ => q (((n : ℝ)⁻¹) • V n)) atTop (𝓝 (q Q)) :=
    (q.continuous.tendsto Q).comp (normalized_tendsto V Q C' h)
  have hK : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-(0.44 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_rpow_nat_neg.const_mul K
  have hlow : Tendsto (fun n : ℕ => lo - K * (n : ℝ) ^ (-(0.44 : ℝ))) atTop (𝓝 lo) := by
    simpa using tendsto_const_nhds.sub hK
  have hupp : Tendsto (fun n : ℕ => hi + K * (n : ℝ) ^ (-(0.44 : ℝ))) atTop (𝓝 hi) := by
    simpa using tendsto_const_nhds.add hK
  have key : ∀ n : ℕ, 1 ≤ n → q (((n : ℝ)⁻¹) • V n) = (n : ℝ)⁻¹ * q (V n) := fun n _ => by
    rw [map_smul, smul_eq_mul]
  constructor
  · refine le_of_tendsto_of_tendsto hlow hT ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : lo - K * ((n : ℝ) ^ (0.56 : ℝ) / n) =
        (n : ℝ)⁻¹ * (lo * n - K * (n : ℝ) ^ (0.56 : ℝ)) := by
      linear_combination (-lo) * inv_mul_cancel₀ hn'.ne'
    rw [key n hn, ← rpow_div_self hn, e]
    exact mul_le_mul_of_nonneg_left (hlo n hn) (inv_nonneg.2 hn'.le)
  · refine le_of_tendsto_of_tendsto hT hupp ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : hi + K * ((n : ℝ) ^ (0.56 : ℝ) / n) =
        (n : ℝ)⁻¹ * (hi * n + K * (n : ℝ) ^ (0.56 : ℝ)) := by
      linear_combination (-hi) * inv_mul_cancel₀ hn'.ne'
    rw [key n hn, ← rpow_div_self hn, e]
    exact mul_le_mul_of_nonneg_left (hhi n hn) (inv_nonneg.2 hn'.le)

end Normalized

/-! ## Part B: convergence in law of the interpolated proposal path -/

section PathLimit

variable {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
  [MeasurableSpace C(Icc (0 : ℝ) T, E)] [BorelSpace C(Icc (0 : ℝ) T, E)]

omit [NormedSpace ℝ E] in
/-- **Proposal-path limit in the normalized coordinates**, for every starting type. -/
theorem proposal_path_limit {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (brownY : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure C(Icc (0 : ℝ) T, E))
    (Qm : ℕ → Matrix (Fin d) (Fin d) ℝ) (Qinf : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Tendsto Qm atTop (𝓝 Qinf)) (hcont : ContinuousAt brownY Qinf)
    (Y Bm : ℕ → ι → Ω → C(Icc (0 : ℝ) T, E))
    (hY : ∀ n i, Measurable (Y n i)) (hB : ∀ n i, Measurable (Bm n i))
    (hlawB : ∀ n i, lawOf P (hB n i) = brownY (Qm n))
    (hcoup : ∀ i, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => P {ω | δ ≤ dist (Bm n i ω) (Y n i ω)}) atTop (𝓝 0)) (i : ι) :
    Tendsto (fun n => lawOf P (hY n i)) atTop (𝓝 (brownY Qinf)) := by
  have hB' : Tendsto (fun n => lawOf P (hB n i)) atTop (𝓝 (brownY Qinf)) := by
    simp_rw [hlawB]
    exact hcont.tendsto.comp hQ
  exact converging_together P (Bm · i) (Y · i) (hB · i) (hY · i) _ hB' (hcoup i)

omit [NormedSpace ℝ E] in
/-- Uniformity over the (finitely many) starting types, in bounded continuous test functionals. -/
theorem proposal_path_limit_uniform [Finite ι] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (brownY : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure C(Icc (0 : ℝ) T, E))
    (Qm : ℕ → Matrix (Fin d) (Fin d) ℝ) (Qinf : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Tendsto Qm atTop (𝓝 Qinf)) (hcont : ContinuousAt brownY Qinf)
    (Y Bm : ℕ → ι → Ω → C(Icc (0 : ℝ) T, E))
    (hY : ∀ n i, Measurable (Y n i)) (hB : ∀ n i, Measurable (Bm n i))
    (hlawB : ∀ n i, lawOf P (hB n i) = brownY (Qm n))
    (hcoup : ∀ i, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => P {ω | δ ≤ dist (Bm n i ω) (Y n i ω)}) atTop (𝓝 0))
    (f : BoundedContinuousFunction C(Icc (0 : ℝ) T, E) ℝ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ i : ι,
      |∫ γ, f γ ∂(lawOf P (hY n i) : Measure C(Icc (0 : ℝ) T, E)) -
        ∫ γ, f γ ∂(brownY Qinf : Measure C(Icc (0 : ℝ) T, E))| < η := by
  rw [eventually_all]
  intro i
  have h := proposal_path_limit T P brownY Qm Qinf hQ hcont Y Bm hY hB hlawB hcoup i
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h
  have := (Metric.tendsto_nhds.1 (h f)) η hη
  filter_upwards [this] with n hn
  simpa [Real.dist_eq] using hn

/-- **Change of coordinates** `X = A Y`: the limit has covariance `Σ_tick = Γ^{1/2} Q∞ Γ^{1/2}`
(`A = Γ^{1/2}`, `hA` records that post-composition with `A` maps the Brownian law of covariance `Q` to
that of covariance `A Q Aᵀ`).  This is the form consumed by `jump_functional_limit` (Task 34): its
hypothesis `hlim` with `brown' Vt := brownX Σ_tick` on the horizon `[0,T]`. -/
theorem tick_functional_limit [Finite ι] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (brownY brownX : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure C(Icc (0 : ℝ) T, E))
    (Qm : ℕ → Matrix (Fin d) (Fin d) ℝ) (Qinf : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Tendsto Qm atTop (𝓝 Qinf)) (hcont : ContinuousAt brownY Qinf)
    (Y Bm X : ℕ → ι → Ω → C(Icc (0 : ℝ) T, E))
    (hY : ∀ n i, Measurable (Y n i)) (hB : ∀ n i, Measurable (Bm n i))
    (hX : ∀ n i, Measurable (X n i))
    (hlawB : ∀ n i, lawOf P (hB n i) = brownY (Qm n))
    (hcoup : ∀ i, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => P {ω | δ ≤ dist (Bm n i ω) (Y n i ω)}) atTop (𝓝 0))
    (Acl : E →L[ℝ] E) (A : Matrix (Fin d) (Fin d) ℝ)
    (hXY : ∀ n i ω, X n i ω = (ContinuousMap.comp (⟨Acl, Acl.continuous⟩ : C(E, E))) (Y n i ω))
    (hA : ∀ Q, (brownY Q).map (ContinuousMap.continuous_postcomp
        (X := Icc (0 : ℝ) T) (⟨Acl, Acl.continuous⟩ : C(E, E))).measurable.aemeasurable =
      brownX (A * Q * A.transpose)) (i : ι) :
    Tendsto (fun n => lawOf P (hX n i)) atTop (𝓝 (brownX (A * Qinf * A.transpose))) := by
  have hc := ContinuousMap.continuous_postcomp (X := Icc (0 : ℝ) T)
    (⟨Acl, Acl.continuous⟩ : C(E, E))
  have h1 := proposal_path_limit T P brownY Qm Qinf hQ hcont Y Bm hY hB hlawB hcoup i
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h1 hc
  rw [hA Qinf] at h2
  convert h2 using 2 with n
  apply Subtype.ext
  have hXe : X n i = fun ω => (ContinuousMap.comp (⟨Acl, Acl.continuous⟩ : C(E, E))) (Y n i ω) :=
    funext (hXY n i)
  show P.map (X n i) = (P.map (Y n i)).map _
  rw [hXe, Measure.map_map hc.measurable (hY n i)]
  rfl

end PathLimit

/-- Positive definiteness is preserved by the coordinate change `Q ↦ A Q Aᵀ` for invertible `A`
(`Σ_tick = Γ^{1/2} Q∞ Γ^{1/2}` is positive definite when `Q∞` is, `Γ^{1/2}` symmetric invertible). -/
theorem tick_covariance_posdef {d : ℕ} (Q A : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosDef)
    (hA : IsUnit A.det) : (A * Q * A.transpose).PosDef := by
  have hinj : Function.Injective A.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det A).2 hA)
  have := hQ.mul_mul_conjTranspose_same hinj
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this

#print axioms ORRW.ProposalClockInvariance.dyadic_covariance_limit
#print axioms ORRW.ProposalClockInvariance.normalized_tendsto
#print axioms ORRW.ProposalClockInvariance.normalized_at_horizon
#print axioms ORRW.ProposalClockInvariance.spectral_transfer
#print axioms ORRW.ProposalClockInvariance.proposal_path_limit
#print axioms ORRW.ProposalClockInvariance.proposal_path_limit_uniform
#print axioms ORRW.ProposalClockInvariance.tick_functional_limit
#print axioms ORRW.ProposalClockInvariance.tick_covariance_posdef

end ORRW.ProposalClockInvariance
