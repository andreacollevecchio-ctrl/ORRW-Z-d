import ProposalClockInvariance
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
Task 46: the last assertion of Theorem 1.1 on `ℤ^d` ("The nearest-neighbour variance").

Positions are recorded in lattice coordinates `Fin d → ℝ` (the cell coordinates of `ℤ^d`).

## Part A: symmetry (`Symm`, `mean_zero`, `moment_eq`)
Input: for every time `n`, the law of `W_n` is invariant under each coordinate reflection `flipCoord i` and
each coordinate permutation `permCoord σ` (this is the invariance of the fresh genuine-jump law under the
symmetries of `ℤ^d`; it holds for the path law, a fortiori for the time marginals), `W_n` measurable and
`|W_n^{(j)}| ≤ n` (nearest-neighbour steps).  Output: `E W_n = 0` and `E[W_n^{(j)} W_n^{(k)}] = v_n δ_{jk}`
(so `Cov(W_n) = v_n I`).

## Part B: the dyadic argument on the genuine-jump clock (`variance_asymptotics`)
Input (accepted-jump covariance defect): `‖V_{i+j} - V_i - V_j‖ ≤ C (i+j)^{.56}` for the second-moment matrix
`V_n = E[W_n W_nᵀ]`, and the spectral input from `Γ = I/d`:
`(.9/d) n - K n^{.56} ≤ v_n ≤ (1.1/d) n + K n^{.56}`.  Output (apply `dyadic_covariance_limit`,
`normalized_tendsto`, `spectral_transfer` of Task 38): there are `σ²` and `C'` with
`|v_n - n σ²| ≤ C' n^{.56}` for `n ≥ 1` and `.9/d ≤ σ² ≤ 1.1/d`.

## Part C: `a = 1` (`srw_variance`, `sigma_sq_of_exact`)
If `W_n = ∑_{k<n} ξ_k` with independent bounded steps uniform on the `2d` unit steps (the simple random
walk), then `E (W_n^{(j)})² = n/d` exactly and `σ² = 1/d`.

## Part D: identification of limits (`covariance_identification`, `jump_chain_covariance`)
If the interpolated genuine-jump path converges in law to `brown (σ² I)` (functional comparison, input) and to
`brown (θ⁻¹ Σ_tick)` (the jump-chain limit of Task 34, `jump_functional_limit`), and the covariance of the
Brownian law is determined by the law (`brown` injective, input), then `θ⁻¹ Σ_tick = σ² I`
(Hausdorffness of convergence in law).

## Remaining inputs
Symmetry of the fresh genuine-jump law; the accepted-jump covariance defect; the spectral bounds from
`Γ = I/d`; the functional comparison on the genuine-jump clock; the Brownian law determines its covariance.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators
open ORRW.ProposalClockInvariance

namespace ORRW.NearestNeighbourVariance

/-! ## Part A: symmetry -/

section Symmetry

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Reflection of coordinate `i`. -/
def flipCoord (i : Fin d) (x : Fin d → ℝ) : Fin d → ℝ := Function.update x i (-x i)

/-- Permutation of coordinates. -/
def permCoord (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) : Fin d → ℝ := fun j => x (σ j)

theorem measurable_flipCoord (i : Fin d) : Measurable (flipCoord i) := by
  refine measurable_pi_lambda _ (fun j => ?_)
  by_cases h : j = i
  · subst h
    simpa [flipCoord] using (measurable_pi_apply (X := fun _ : Fin d => ℝ) j).neg
  · have e : (fun x : Fin d → ℝ => flipCoord i x j) = fun x => x j := by
      funext x
      simp [flipCoord, h]
    rw [e]
    exact measurable_pi_apply j

theorem measurable_permCoord (σ : Equiv.Perm (Fin d)) : Measurable (permCoord σ) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (σ j))

/-- Symmetry hypotheses on the fresh genuine-jump positions `W n`. -/
structure Symm (P : Measure Ω) (W : ℕ → Ω → Fin d → ℝ) : Prop where
  meas : ∀ n, Measurable (W n)
  bdd : ∀ n ω j, |W n ω j| ≤ n
  refl : ∀ n i, P.map (fun ω => flipCoord i (W n ω)) = P.map (W n)
  perm : ∀ n σ, P.map (fun ω => permCoord σ (W n ω)) = P.map (W n)

variable {P : Measure Ω} {W : ℕ → Ω → Fin d → ℝ}

theorem integral_comp_eq (hW : Symm P W) (n : ℕ) {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hg : Measurable g) (hinv : P.map (fun ω => g (W n ω)) = P.map (W n))
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω, f (g (W n ω)) ∂P = ∫ ω, f (W n ω) ∂P := by
  have h1 : ∫ x, f x ∂(P.map (fun ω => g (W n ω))) = ∫ ω, f (g (W n ω)) ∂P :=
    integral_map (hg.comp (hW.meas n)).aemeasurable hf.aestronglyMeasurable
  have h2 : ∫ x, f x ∂(P.map (W n)) = ∫ ω, f (W n ω) ∂P :=
    integral_map (hW.meas n).aemeasurable hf.aestronglyMeasurable
  rw [← h1, ← h2, hinv]

/-- **Zero mean**, from the reflection of each coordinate. -/
theorem mean_zero (hW : Symm P W) (n : ℕ) (j : Fin d) : ∫ ω, W n ω j ∂P = 0 := by
  have h := integral_comp_eq hW n (measurable_flipCoord j) (hW.refl n j)
    (f := fun x => x j) (measurable_pi_apply j)
  have e : ∀ ω, flipCoord j (W n ω) j = -W n ω j := fun ω => by simp [flipCoord]
  simp only [e, integral_neg] at h
  linarith

/-- Mixed second moments vanish. -/
theorem cross_zero (hW : Symm P W) (n : ℕ) {j k : Fin d} (hjk : j ≠ k) :
    ∫ ω, W n ω j * W n ω k ∂P = 0 := by
  have h := integral_comp_eq hW n (measurable_flipCoord j) (hW.refl n j)
    (f := fun x => x j * x k) ((measurable_pi_apply j).mul (measurable_pi_apply k))
  have e : ∀ ω, flipCoord j (W n ω) j * flipCoord j (W n ω) k = -(W n ω j * W n ω k) :=
    fun ω => by simp [flipCoord, Function.update_of_ne hjk.symm]
  simp only [e, integral_neg] at h
  linarith

/-- Diagonal second moments agree (coordinate permutations). -/
theorem diag_eq (hW : Symm P W) (n : ℕ) (j k : Fin d) :
    ∫ ω, (W n ω k) ^ 2 ∂P = ∫ ω, (W n ω j) ^ 2 ∂P := by
  have h := integral_comp_eq hW n (measurable_permCoord (Equiv.swap j k)) (hW.perm n _)
    (f := fun x => (x j) ^ 2) ((measurable_pi_apply j).pow_const 2)
  have e : ∀ ω, (permCoord (Equiv.swap j k) (W n ω) j) ^ 2 = (W n ω k) ^ 2 :=
    fun ω => by simp [permCoord]
  simp only [e] at h
  exact h

/-- The second-moment matrix `V_n = E[W_n W_nᵀ]` (equal to the covariance, since the mean vanishes). -/
noncomputable def moment (P : Measure Ω) (W : ℕ → Ω → Fin d → ℝ) (n : ℕ) :
    Fin d → Fin d → ℝ := fun j k => ∫ ω, W n ω j * W n ω k ∂P

/-- **`Cov(W_n) = v_n I`**, with `v_n = E (W_n^{(i₀)})²`. -/
theorem moment_eq (hW : Symm P W) (n : ℕ) (i0 j k : Fin d) :
    moment P W n j k = if j = k then moment P W n i0 i0 else 0 := by
  by_cases h : j = k
  · rw [if_pos h, h]
    unfold moment
    simp_rw [← sq]
    exact diag_eq hW n i0 k
  · rw [if_neg h]
    exact cross_zero hW n h

end Symmetry

/-! ## Part B: the dyadic argument -/

section Dyadic

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℕ → Ω → Fin d → ℝ}

/-- **Variance asymptotics.**  From the accepted-jump covariance defect and the spectral bounds. -/
theorem variance_asymptotics (_hW : Symm P W) (i0 : Fin d) (C K : ℝ)
    (hdef : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      ‖moment P W (i + j) - moment P W i - moment P W j‖ ≤
        C * ((i + j : ℕ) : ℝ) ^ (0.56 : ℝ))
    (hlo : ∀ n : ℕ, 1 ≤ n →
      (0.9 / (d : ℝ)) * n - K * (n : ℝ) ^ (0.56 : ℝ) ≤ moment P W n i0 i0)
    (hhi : ∀ n : ℕ, 1 ≤ n →
      moment P W n i0 i0 ≤ (1.1 / (d : ℝ)) * n + K * (n : ℝ) ^ (0.56 : ℝ)) :
    ∃ σ2 C' : ℝ, 0.9 / (d : ℝ) ≤ σ2 ∧ σ2 ≤ 1.1 / (d : ℝ) ∧
      ∀ n : ℕ, 1 ≤ n → |moment P W n i0 i0 - n * σ2| ≤ C' * (n : ℝ) ^ (0.56 : ℝ) := by
  obtain ⟨Q, C', hQ⟩ := dyadic_covariance_limit (M := Fin d → Fin d → ℝ) (moment P W) C hdef
  have hT := normalized_tendsto (moment P W) Q C' hQ
  have hcoord : ∀ j k, Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) * moment P W n j k) atTop (𝓝 (Q j k)) :=
    fun j k => by
      have hc : Continuous (fun M : Fin d → Fin d → ℝ => M j k) :=
        (continuous_apply k).comp (continuous_apply j)
      have := (hc.tendsto Q).comp hT
      simpa [Function.comp_def, Pi.smul_apply, smul_eq_mul] using this
  let q : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => (Fin d → ℝ)) i0)
  have hq : ∀ M : Fin d → Fin d → ℝ, q M = M i0 i0 := fun M => rfl
  obtain ⟨h1, h2⟩ := spectral_transfer (moment P W) Q C' hQ q (0.9 / (d : ℝ)) (1.1 / (d : ℝ)) K
    (fun n hn => by rw [hq]; exact hlo n hn) (fun n hn => by rw [hq]; exact hhi n hn)
  rw [hq] at h1 h2
  refine ⟨Q i0 i0, C', h1, h2, fun n hn => ?_⟩
  have hn1 := hQ n hn
  have hle : ‖((moment P W n - (n : ℝ) • Q) i0) i0‖ ≤ ‖moment P W n - (n : ℝ) • Q‖ :=
    (norm_le_pi_norm ((moment P W n - (n : ℝ) • Q) i0) i0).trans
      (norm_le_pi_norm (moment P W n - (n : ℝ) • Q) i0)
  have e : ((moment P W n - (n : ℝ) • Q) i0) i0 = moment P W n i0 i0 - n * Q i0 i0 := by
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [e, Real.norm_eq_abs] at hle
  exact hle.trans hn1

end Dyadic

/-! ## Part C: the simple random walk, `a = 1` -/

section Simple

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The `2d` unit steps of `ℤ^d`. -/
def stepVec (p : Fin d × Bool) : Fin d → ℝ := Pi.single p.1 (if p.2 then 1 else -1)

theorem step_mean (j : Fin d) : ∑ p : Fin d × Bool, stepVec p j = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases h : j = i <;> simp [stepVec, Pi.single_apply, Fintype.sum_bool, h]

theorem step_sq (j : Fin d) : ∑ p : Fin d × Bool, (stepVec p j) ^ 2 = 2 := by
  rw [Fintype.sum_prod_type]
  have e : ∀ i : Fin d, ∑ b : Bool, (stepVec (i, b) j) ^ 2 = if j = i then 2 else 0 := fun i => by
    by_cases h : j = i <;> simp [stepVec, Pi.single_apply, Fintype.sum_bool, h]
  change ∑ i : Fin d, (∑ b : Bool, (stepVec (i,b) j)^2) = 2
  simp_rw [e]
  simp

/-- The simple random walk steps: independent, bounded by one, uniform on the `2d` unit steps (the
law is recorded by its integrals of all test functions). -/
structure SRWModel (P : Measure Ω) (ξ : ℕ → Ω → Fin d → ℝ) : Prop where
  meas : ∀ k, Measurable (ξ k)
  bdd : ∀ k ω j, |ξ k ω j| ≤ 1
  indep : iIndepFun ξ P
  law : ∀ (k : ℕ) (f : (Fin d → ℝ) → ℝ),
    ∫ ω, f (ξ k ω) ∂P = (1 / (2 * (d : ℝ))) * ∑ p : Fin d × Bool, f (stepVec p)

variable {P : Measure Ω}

theorem bdd_int [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) {c : ℝ}
    (hb : ∀ ω, |f ω| ≤ c) : Integrable f P :=
  Integrable.of_mem_Icc (-c) c hf.aemeasurable (Eventually.of_forall (fun ω => Set.mem_Icc.2 (abs_le.1 (hb ω))))

/-- Second moment of a sum of independent centred bounded variables with common second moment. -/
theorem sum_sq_moment [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hXm : ∀ k, Measurable (X k))
    (hXb : ∀ k ω, |X k ω| ≤ 1) (hind : iIndepFun X P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (c : ℝ) (hsq : ∀ k, ∫ ω, (X k ω) ^ 2 ∂P = c) (n : ℕ) :
    ∫ ω, (∑ k ∈ range n, X k ω) ^ 2 ∂P = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : Measurable (fun ω => ∑ k ∈ range n, X k ω) :=
      Finset.measurable_sum _ (fun k _ => hXm k)
    have hSb : ∀ ω, |∑ k ∈ range n, X k ω| ≤ n := fun ω => by
      calc |∑ k ∈ range n, X k ω| ≤ ∑ k ∈ range n, |X k ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range n, (1 : ℝ) := Finset.sum_le_sum (fun k _ => hXb k ω)
        _ = n := by simp
    have hindep : IndepFun (∑ k ∈ range n, X k) (X n) P :=
      hind.indepFun_finset_sum_of_not_mem hXm (by simp)
    have hfun : (∑ k ∈ range n, X k) = fun ω => ∑ k ∈ range n, X k ω := by
      funext ω
      simp [Finset.sum_apply]
    rw [hfun] at hindep
    have hcross : ∫ ω, (∑ k ∈ range n, X k ω) * X n ω ∂P = 0 := by
      have h := hindep.integral_mul_of_integrable (bdd_int hS hSb) (bdd_int (hXm n) (hXb n))
      rw [hmean n, mul_zero] at h
      exact h
    have e : ∀ ω, (∑ k ∈ range (n + 1), X k ω) ^ 2 =
        (∑ k ∈ range n, X k ω) ^ 2 + 2 * ((∑ k ∈ range n, X k ω) * X n ω) + (X n ω) ^ 2 :=
      fun ω => by
        rw [Finset.sum_range_succ]
        ring
    have i1 : Integrable (fun ω => (∑ k ∈ range n, X k ω) ^ 2) P :=
      bdd_int (hS.pow_const 2) (c := (n : ℝ) ^ 2) (fun ω => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 2)
    have i2 : Integrable (fun ω => 2 * ((∑ k ∈ range n, X k ω) * X n ω)) P :=
      bdd_int ((hS.mul (hXm n)).const_mul 2) (c := 2 * n) (fun ω => by
        have h := mul_le_mul (hSb ω) (hXb n ω) (abs_nonneg _) (Nat.cast_nonneg n)
        rw [abs_mul, abs_mul, abs_two]
        linarith)
    have i3 : Integrable (fun ω => (X n ω) ^ 2) P :=
      bdd_int ((hXm n).pow_const 2) (c := 1) (fun ω => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hXb n ω))
    have i12 : Integrable (fun ω => (∑ k ∈ range n, X k ω) ^ 2 +
        2 * ((∑ k ∈ range n, X k ω) * X n ω)) P := i1.add i2
    simp_rw [e]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, ih, hcross, hsq n]
    push_cast
    ring

/-- **Simple random walk**: `E (W_n^{(j)})² = n/d`. -/
theorem srw_variance [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin d → ℝ} (hξ : SRWModel P ξ)
    (j : Fin d) (n : ℕ) :
    ∫ ω, (∑ k ∈ range n, ξ k ω j) ^ 2 ∂P = n * (1 / (d : ℝ)) := by
  have hmean : ∀ k, ∫ ω, ξ k ω j ∂P = 0 := fun k => by
    have h : ∫ ω, ξ k ω j ∂P = (1 / (2 * (d : ℝ))) * ∑ p : Fin d × Bool, stepVec p j :=
      hξ.law k (fun x => x j)
    rw [step_mean] at h
    simpa using h
  have hsq : ∀ k, ∫ ω, (ξ k ω j) ^ 2 ∂P = 1 / (d : ℝ) := fun k => by
    have h : ∫ ω, (ξ k ω j) ^ 2 ∂P =
        (1 / (2 * (d : ℝ))) * ∑ p : Fin d × Bool, (stepVec p j) ^ 2 :=
      hξ.law k (fun x => (x j) ^ 2)
    rw [step_sq] at h
    rw [h]
    ring
  exact sum_sq_moment (X := fun k ω => ξ k ω j) (fun k => (measurable_pi_apply j).comp (hξ.meas k))
    (fun k ω => hξ.bdd k ω j) (hξ.indep.comp (fun _ x => x j) (fun _ => measurable_pi_apply j))
    hmean _ hsq n

/-- **`σ² = 1/d` at `a = 1`**: if `v_n = n/d` exactly and `|v_n - nσ²| ≤ C n^{.56}` then `σ² = 1/d`. -/
theorem sigma_sq_of_exact {d : ℕ} (_hd : 0 < d) {σ2 C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → |n * (1 / (d : ℝ)) - n * σ2| ≤ C * (n : ℝ) ^ (0.56 : ℝ)) :
    σ2 = 1 / (d : ℝ) := by
  have hb : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(0.44 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_rpow_nat_neg.const_mul C
  have hev : ∀ᶠ n : ℕ in atTop, |1 / (d : ℝ) - σ2| ≤ C * (n : ℝ) ^ (-(0.44 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := h n hn
    rw [← mul_sub, abs_mul, abs_of_pos hn'] at h1
    rw [← rpow_div_self hn, ← mul_div_assoc, le_div_iff₀ hn']
    linarith
  have h0 : |1 / (d : ℝ) - σ2| ≤ 0 := ge_of_tendsto hb hev
  have h2 : 1 / (d : ℝ) - σ2 = 0 := abs_nonpos_iff.1 h0
  linarith

/-- The `a = 1` identification in terms of the walk `W_n = ∑_{k<n} ξ_k`. -/
theorem sigma_sq_one [IsProbabilityMeasure P] (hd : 0 < d) {ξ : ℕ → Ω → Fin d → ℝ}
    {W : ℕ → Ω → Fin d → ℝ} (hξ : SRWModel P ξ) (hWξ : ∀ n ω, W n ω = ∑ k ∈ range n, ξ k ω)
    (i0 : Fin d) {σ2 C' : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → |moment P W n i0 i0 - n * σ2| ≤ C' * (n : ℝ) ^ (0.56 : ℝ)) :
    σ2 = 1 / (d : ℝ) := by
  refine sigma_sq_of_exact hd (C := C') (fun n hn => ?_)
  have hm : moment P W n i0 i0 = n * (1 / (d : ℝ)) := by
    rw [← srw_variance hξ i0 n]
    unfold moment
    refine integral_congr_ae (Eventually.of_forall (fun ω => ?_))
    simp only [hWξ n ω, Finset.sum_apply, sq]
  rw [← hm]
  exact h n hn

end Simple

/-! ## Part D: identification of the limiting covariance -/

section Identification

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- **Uniqueness in law.**  Two Brownian laws that are limits of the same sequence of laws have the same
covariance, when the Brownian law determines its covariance (`brown` injective). -/
theorem covariance_identification {d : ℕ}
    (brown : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure S) (hinj : Function.Injective brown)
    (ν : ℕ → ProbabilityMeasure S) {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : Tendsto ν atTop (𝓝 (brown A))) (hB : Tendsto ν atTop (𝓝 (brown B))) : A = B :=
  hinj (tendsto_nhds_unique hA hB)

/-- The jump-chain limit `Σ_{G,a} = θ⁻¹ Σ_tick` (Task 34) coincides with `σ² I`, where `σ²` is the
limit variance of the genuine-jump clock. -/
theorem jump_chain_covariance {d : ℕ}
    (brown : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure S) (hinj : Function.Injective brown)
    (ν : ℕ → ProbabilityMeasure S) (Stick : Matrix (Fin d) (Fin d) ℝ) (θ σ2 : ℝ)
    (hjump : Tendsto ν atTop (𝓝 (brown ((θ⁻¹ : ℝ) • Stick))))
    (hdirect : Tendsto ν atTop (𝓝 (brown (σ2 • (1 : Matrix (Fin d) (Fin d) ℝ))))) :
    (θ⁻¹ : ℝ) • Stick = σ2 • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  covariance_identification brown hinj ν hjump hdirect

end Identification

/-! ## The exported statement -/

section Export

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℕ → Ω → Fin d → ℝ}

/-- **Last assertion of Theorem 1.1 on `ℤ^d`.**  Zero mean, `Cov(W_n) = v_n I`, and
`|v_n - nσ²| ≤ C n^{.56}` with `.9/d ≤ σ² ≤ 1.1/d`. -/
theorem nearest_neighbour_variance (hW : Symm P W) (i0 : Fin d) (C K : ℝ)
    (hdef : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      ‖moment P W (i + j) - moment P W i - moment P W j‖ ≤
        C * ((i + j : ℕ) : ℝ) ^ (0.56 : ℝ))
    (hlo : ∀ n : ℕ, 1 ≤ n →
      (0.9 / (d : ℝ)) * n - K * (n : ℝ) ^ (0.56 : ℝ) ≤ moment P W n i0 i0)
    (hhi : ∀ n : ℕ, 1 ≤ n →
      moment P W n i0 i0 ≤ (1.1 / (d : ℝ)) * n + K * (n : ℝ) ^ (0.56 : ℝ)) :
    (∀ n j, ∫ ω, W n ω j ∂P = 0) ∧
    (∀ n j k, moment P W n j k = if j = k then moment P W n i0 i0 else 0) ∧
    ∃ σ2 C' : ℝ, 0.9 / (d : ℝ) ≤ σ2 ∧ σ2 ≤ 1.1 / (d : ℝ) ∧
      ∀ n : ℕ, 1 ≤ n → |moment P W n i0 i0 - n * σ2| ≤ C' * (n : ℝ) ^ (0.56 : ℝ) :=
  ⟨mean_zero hW, fun n j k => moment_eq hW n i0 j k,
    variance_asymptotics hW i0 C K hdef hlo hhi⟩

end Export

#print axioms ORRW.NearestNeighbourVariance.mean_zero
#print axioms ORRW.NearestNeighbourVariance.moment_eq
#print axioms ORRW.NearestNeighbourVariance.variance_asymptotics
#print axioms ORRW.NearestNeighbourVariance.srw_variance
#print axioms ORRW.NearestNeighbourVariance.sigma_sq_one
#print axioms ORRW.NearestNeighbourVariance.jump_chain_covariance
#print axioms ORRW.NearestNeighbourVariance.nearest_neighbour_variance

end ORRW.NearestNeighbourVariance
