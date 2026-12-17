import StoppedOccupation
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Independence.Basic

/-!
Task 47: a uniform maximal-displacement bound for `OccupationBrownian` (covariance rate `Q ≤ 1.1 I`).

 * `exp_submartingale`: for independent increments `D_j` with `E exp(λ D_j) ≥ 1`, the process
   `exp(λ ∑_{j<k} D_j)` is a submartingale for the filtration of the first `k` increments (independence of
   `σ(D_j : j<k)` and `σ(D_k)`, via `submartingale_of_setIntegral_le_succ`).
 * `grid_tail`: on any monotone time grid `0 = t_0 ≤ … ≤ t_N`, a unit direction `e`, threshold `u ≥ 0`:
   `P(max_j ⟪e, B_{t_j}⟫ ≥ u) ≤ exp(-u²/(2.2 t_N))`.  Gaussian increment mgf
   (`mgf_gaussianReal`), Doob's maximal inequality (`maximal_ineq`) and the choice `λ = u/(1.1 t_N)`.
 * `grid_norm_tail`: all `2d` signed coordinates: `P(max_j ‖B_{t_j}‖ ≥ u) ≤ 2d exp(-u²/(2.2 d t_N))`.
 * `integer_maximal_tail` (export, the form of `maxTail` in `OccupationHoleHit`): with `C₁ = 2d`, `c₁ = 1/(2.2d)`,
   `B.law.real (brownianMaxEvent-form) ≤ C₁ exp(-(c₁ (u²/n)))` for integer times `0..n`.
 * `continuous_maximal_tail` (export, for `FineKilledOccupation` and `LogRadiusBlockDrift`): the same bound for
   `{∃ t ∈ [0,n], u ≤ ‖B_t‖}` (non-strict), by dyadic grids, monotone union and continuity of the paths and of the
   bound in `u`; `continuous_maximal_tail_strict`: strict threshold (a subset).
 * `good_event_compl_le`: the complement of `{∀ j ≤ m, ‖B_j‖ ≤ s}` is at most `C₁ exp(-c₁ (s²/m))` (the `hε`
   of `LogRadiusBlockDrift.log_block_proxy`).

Remaining inputs: only the `OccupationBrownian` axioms themselves (continuous paths, independent Gaussian
increments with rate between `0.9‖u‖²` and `1.1‖u‖²`).
-/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal InnerProductSpace Classical Topology

namespace ORRW.Theorem11.Occupation

/-! ### Exponential submartingale of independent increments -/

section Doob

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ} (D : Fin N → Ω → ℝ)

/-- Partial sum of the first `k` increments. -/
noncomputable def psum (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin N => j.val < k), D j ω

/-- The filtration of the first `k` increments. -/
noncomputable def incFiltration (hD : ∀ j, Measurable (D j)) : Filtration ℕ mΩ where
  seq k := ⨆ (j : Fin N) (_ : j.val < k), MeasurableSpace.comap (D j) inferInstance
  mono' := fun _ _ hk => iSup_mono fun _ => iSup_mono' fun hj => ⟨lt_of_lt_of_le hj hk, le_rfl⟩
  le' := fun _ => iSup₂_le fun j _ => (hD j).comap_le

omit [MeasurableSpace Ω] in
theorem psum_zero (ω : Ω) : psum D 0 ω = 0 := by
  simp [psum]

omit [MeasurableSpace Ω] in
theorem psum_succ {k : ℕ} (hk : k < N) (ω : Ω) :
    psum D (k + 1) ω = psum D k ω + D ⟨k, hk⟩ ω := by
  have h1 : univ.filter (fun i : Fin N => i.val < k + 1) =
      insert ⟨k, hk⟩ (univ.filter (fun i : Fin N => i.val < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨k, hk⟩ : Fin N) ∉ univ.filter (fun i : Fin N => i.val < k) := by simp
  unfold psum
  rw [h1, sum_insert hnot, add_comm]

omit [MeasurableSpace Ω] in
theorem psum_of_le {k : ℕ} (hk : N ≤ k) (ω : Ω) : psum D (k + 1) ω = psum D k ω := by
  unfold psum
  have all : ∀ p, N ≤ p → univ.filter (fun j : Fin N => j.val < p) = Finset.univ := by
    intro p hp
    ext j
    simp [lt_of_lt_of_le j.isLt hp]
  rw [all _ (by omega), all _ hk]

theorem exp_submartingale (μ : Measure Ω) [IsProbabilityMeasure μ] (hD : ∀ j, Measurable (D j))
    (hind : iIndepFun D μ) (lam : ℝ)
    (hint : ∀ j, Integrable (fun ω => Real.exp (lam * D j ω)) μ)
    (hmgf : ∀ j, 1 ≤ ∫ ω, Real.exp (lam * D j ω) ∂μ) :
    Submartingale (fun k ω => Real.exp (lam * psum D k ω)) (incFiltration D hD) μ := by
  have hmeasF : ∀ k, Measurable[incFiltration D hD k] (fun ω => Real.exp (lam * psum D k ω)) := by
    intro k
    refine Real.measurable_exp.comp (measurable_const.mul ?_)
    unfold psum
    refine Finset.measurable_sum _ (fun j hj => ?_)
    rw [mem_filter] at hj
    rw [measurable_iff_comap_le]
    exact le_iSup₂ (f := fun (i : Fin N) (_ : i.val < k) =>
      MeasurableSpace.comap (D i) inferInstance) j hj.2
  have hintF : ∀ k, Integrable (fun ω => Real.exp (lam * psum D k ω)) μ := by
    intro k
    have := hind.integrable_exp_mul_sum (t := lam) hD
      (s := univ.filter (fun j : Fin N => j.val < k)) (fun i _ => hint i)
    simpa [psum, Finset.sum_apply] using this
  refine submartingale_of_setIntegral_le_succ (fun k => (hmeasF k).stronglyMeasurable) hintF ?_
  intro k s hs
  have hs' : MeasurableSet s := (incFiltration D hD).le k s hs
  by_cases hk : k < N
  · set j : Fin N := ⟨k, hk⟩ with hj
    have hsplit : ∀ ω, Real.exp (lam * psum D (k + 1) ω) =
        Real.exp (lam * psum D k ω) * Real.exp (lam * D j ω) := by
      intro ω
      rw [psum_succ D hk, mul_add, Real.exp_add]
    -- independence of the past and the next increment
    have hind0 := indep_iSup_of_disjoint
      (m := fun i : Fin N => MeasurableSpace.comap (D i) inferInstance)
      (fun i => (hD i).comap_le) hind.iIndep
      (S := {i : Fin N | i.val < k}) (T := {j}) (by simp [hj])
    have hInd : Indep (incFiltration D hD k) (MeasurableSpace.comap (D j) inferInstance) μ := by
      refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind0 ?_) ?_
      · exact le_rfl
      · exact le_iSup₂ (f := fun (i : Fin N) (_ : i ∈ ({j} : Set (Fin N))) =>
          MeasurableSpace.comap (D i) inferInstance) j rfl
    have hIF : IndepFun (s.indicator (fun ω => Real.exp (lam * psum D k ω))) (D j) μ := by
      refine indep_of_indep_of_le_left hInd ?_
      exact ((hmeasF k).indicator hs).comap_le
    have hIE := hIF.comp (φ := id) (ψ := fun v : ℝ => Real.exp (lam * v)) measurable_id (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    have hprod : ∫ ω in s, Real.exp (lam * psum D (k + 1) ω) ∂μ =
        (∫ ω in s, Real.exp (lam * psum D k ω) ∂μ) * ∫ ω, Real.exp (lam * D j ω) ∂μ := by
      have e1 : ∫ ω in s, Real.exp (lam * psum D (k + 1) ω) ∂μ =
          ∫ ω, s.indicator (fun ω => Real.exp (lam * psum D k ω)) ω *
            Real.exp (lam * D j ω) ∂μ := by
        rw [← integral_indicator hs']
        congr 1
        funext ω
        by_cases hω : ω ∈ s
        · simpa only [Set.indicator_of_mem hω] using hsplit ω
        · simp [Set.indicator_of_not_mem hω]
      rw [e1]
      have := hIE.integral_mul
        (((hintF k).indicator hs').aestronglyMeasurable)
        (hint j).aestronglyMeasurable
      rw [← integral_indicator hs']
      exact this
    have hnn : 0 ≤ ∫ ω in s, Real.exp (lam * psum D k ω) ∂μ :=
      setIntegral_nonneg hs' (fun ω _ => (Real.exp_pos _).le)
    rw [hprod]
    nlinarith [hmgf j]
  · have : ∀ ω, Real.exp (lam * psum D (k + 1) ω) = Real.exp (lam * psum D k ω) := by
      intro ω
      rw [psum_of_le D (not_lt.1 hk)]
    simp only [this]
    exact le_rfl

end Doob

/-! ### Grid maximal inequality for one direction -/

section Grid

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)

/-- Increments of `⟪e, B⟫` along a time grid. -/
noncomputable def gridInc (e : EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (N : ℕ) :
    Fin N → Ξ → ℝ := fun j b => ⟪e, B.path (t (j.val + 1)) b - B.path (t j.val) b⟫_ℝ

theorem gridInc_telescope (e : EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (N : ℕ) (b : Ξ)
    (ht0 : t 0 = 0) {k : ℕ} (hk : k ≤ N) :
    psum (gridInc B e t N) k b = ⟪e, B.path (t k) b⟫_ℝ := by
  induction k with
  | zero => simp [psum_zero, ht0, B.zero]
  | succ k ih =>
    have hk' : k < N := hk
    rw [psum_succ _ hk', ih (by omega)]
    simp only [gridInc]
    rw [inner_sub_right]
    ring

theorem gridInc_measurable (e : EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (N : ℕ) (j : Fin N) :
    Measurable (gridInc B e t N j) :=
  ((continuous_const.inner continuous_id : Continuous (fun v : EuclideanSpace ℝ (Fin d) => ⟪e, v⟫_ℝ)).measurable).comp ((B.measurablePath _).sub (B.measurablePath _))

theorem gridInc_indep (e : EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (ht : Monotone t) (ht0 : 0 ≤ t 0)
    (N : ℕ) : iIndepFun (gridInc B e t N) B.law := by
  have := (B.independent N t ht ht0).comp
    (fun _ (v : EuclideanSpace ℝ (Fin d)) => ⟪e, v⟫_ℝ)
    (fun _ => (continuous_const.inner continuous_id).measurable)
  exact this

theorem gridInc_mgf (e : EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (ht : Monotone t)
    (ht0 : 0 ≤ t 0) (N : ℕ) (lam : ℝ) (j : Fin N) :
    mgf (gridInc B e t N j) B.law lam =
      Real.exp (((|t (j.val + 1) - t j.val| : ℝ) * (B.rate e : ℝ)) * lam ^ 2 / 2) := by
  have hlaw := B.gaussian e (t j.val) (t (j.val + 1)) (ht0.trans (ht (Nat.zero_le _)))
    (ht0.trans (ht (Nat.zero_le _)))
  have := mgf_gaussianReal (p := B.law)
    (X := fun b => ⟪e, B.path (t (j.val + 1)) b - B.path (t j.val) b⟫_ℝ) hlaw lam
  unfold gridInc
  rw [this]
  congr 1
  push_cast
  ring

theorem gridInc_integrable (e : EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (ht : Monotone t)
    (ht0 : 0 ≤ t 0) (N : ℕ) (lam : ℝ) (j : Fin N) :
    Integrable (fun b => Real.exp (lam * gridInc B e t N j b)) B.law := by
  by_contra h
  have h0 := mgf_undef h
  rw [gridInc_mgf B e t ht ht0 N lam j] at h0
  exact (Real.exp_pos _).ne' h0

theorem sum_steps (t : ℕ → ℝ) (N : ℕ) : ∑ j : Fin N, (t (j.val + 1) - t j.val) = t N - t 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => t (j + 1) - t j) N]
  exact Finset.sum_range_sub t N

/-- Doob + mgf: the one-direction maximal tail on a grid. -/
theorem grid_tail (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) (t : ℕ → ℝ) (ht : Monotone t)
    (ht0 : t 0 = 0) (N : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    B.law.real {b | ∃ j ≤ N, u ≤ ⟪e, B.path (t j) b⟫_ℝ} ≤
      Real.exp (-(u ^ 2 / ((11 / 5) * t N))) := by
  haveI := B.probability
  rcases hu.eq_or_lt with rfl | hupos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero]
    exact measureReal_le_one
  have hrate : (B.rate e : ℝ) ≤ 11 / 10 := by
    have h0 := (B.spectrum e).2
    rw [he] at h0
    have h11 : (1.1 : ℝ) = 11 / 10 := by norm_num
    rw [h11] at h0
    linarith
  rcases (ht (Nat.zero_le N)).eq_or_lt with hN0 | hNpos
  · have hempty : {b | ∃ j ≤ N, u ≤ ⟪e, B.path (t j) b⟫_ℝ} = ∅ := by
      ext b
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨j, hj, h⟩
      have h1 : t j = 0 := le_antisymm (by rw [← ht0, hN0]; exact ht hj)
        (by rw [← ht0]; exact ht (Nat.zero_le _))
      rw [h1, B.zero, inner_zero_right] at h
      linarith
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  have hTpos : 0 < t N := by rw [ht0] at hNpos; exact hNpos
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = u / ((11 / 10) * t N) := ⟨_, rfl⟩
  have hlampos : 0 < lam := by rw [hlam]; positivity
  have hD := gridInc_measurable B e t N
  have hindp := gridInc_indep B e t ht ht0.ge N
  have hint := gridInc_integrable B e t ht ht0.ge N lam
  have hmgf : ∀ j, 1 ≤ ∫ b, Real.exp (lam * gridInc B e t N j b) ∂B.law := by
    intro j
    have := gridInc_mgf B e t ht ht0.ge N lam j
    unfold mgf at this
    rw [this]
    exact Real.one_le_exp (by positivity)
  have hsub := exp_submartingale (gridInc B e t N) B.law hD hindp lam hint hmgf
  have hnn : 0 ≤ (fun (k : ℕ) (b : Ξ) => Real.exp (lam * psum (gridInc B e t N) k b)) :=
    fun k b => (Real.exp_pos _).le
  have hdoob := maximal_ineq hsub hnn (ε := (Real.exp (lam * u)).toNNReal) N
  set E : Set Ξ := {b | ((Real.exp (lam * u)).toNNReal : ℝ) ≤
    (range (N + 1)).sup' nonempty_range_succ
      fun k => Real.exp (lam * psum (gridInc B e t N) k b)} with hE
  have hsubset : {b | ∃ j ≤ N, u ≤ ⟪e, B.path (t j) b⟫_ℝ} ⊆ E := by
    rintro b ⟨j, hj, hjb⟩
    rw [hE, mem_setOf_eq, Real.coe_toNNReal _ (Real.exp_pos _).le]
    refine le_trans ?_ (Finset.le_sup' (fun k => Real.exp (lam * psum (gridInc B e t N) k b))
      (mem_range.2 (Nat.lt_succ_of_le hj)))
    show Real.exp (lam * u) ≤ Real.exp (lam * psum (gridInc B e t N) j b)
    rw [gridInc_telescope B e t N b ht0 hj]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hjb hlampos.le)
  -- the moment generating function of the endpoint
  have hfN : ∫ b, Real.exp (lam * psum (gridInc B e t N) N b) ∂B.law ≤
      Real.exp ((11 / 10) * t N * lam ^ 2 / 2) := by
    have hpN : ∀ b, psum (gridInc B e t N) N b = ∑ j, gridInc B e t N j b := by
      intro b
      unfold psum
      rw [Finset.filter_true_of_mem (fun j _ => j.2)]
    simp only [hpN]
    have hm' : ∫ b, Real.exp (lam * ∑ j, gridInc B e t N j b) ∂B.law =
        ∏ j : Fin N, mgf (gridInc B e t N j) B.law lam := by
      rw [← hindp.mgf_sum hD univ]
      simp only [mgf, Finset.sum_apply]
    rw [hm']
    simp only [gridInc_mgf B e t ht ht0.ge N lam]
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    have hstep : ∀ j : Fin N, |t (j.val + 1) - t j.val| * (B.rate e : ℝ) * lam ^ 2 / 2 ≤
        (t (j.val + 1) - t j.val) * (11 / 10) * lam ^ 2 / 2 := by
      intro j
      have hd : 0 ≤ t (j.val + 1) - t j.val := sub_nonneg.2 (ht (Nat.le_succ _))
      rw [abs_of_nonneg hd]
      have h3 := mul_le_mul_of_nonneg_left hrate hd
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg lam)
      linarith
    refine (Finset.sum_le_sum (fun j _ => hstep j)).trans (le_of_eq ?_)
    have := sum_steps t N
    rw [ht0, sub_zero] at this
    rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, this]
    ring
  have hset : ∫ b in E, Real.exp (lam * psum (gridInc B e t N) N b) ∂B.law ≤
      Real.exp ((11 / 10) * t N * lam ^ 2 / 2) :=
    (setIntegral_le_integral (hsub.integrable N) (Eventually.of_forall
      (fun b => (Real.exp_pos _).le))).trans hfN
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdoob
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae_restrict (Eventually.of_forall
    (fun b => (Real.exp_pos _).le))), ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (Real.exp_pos _).le] at h'
  have hA : B.law.real {b | ∃ j ≤ N, u ≤ ⟪e, B.path (t j) b⟫_ℝ} ≤ (B.law E).toReal :=
    measureReal_mono hsubset
  have hmain : Real.exp (lam * u) * B.law.real {b | ∃ j ≤ N, u ≤ ⟪e, B.path (t j) b⟫_ℝ} ≤
      Real.exp ((11 / 10) * t N * lam ^ 2 / 2) :=
    (mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le).trans (h'.trans hset)
  have h1 : lam * ((11 / 10) * t N) = u := by rw [hlam]; exact div_mul_cancel₀ _ (by positivity)
  have hexp : (11 / 10) * t N * lam ^ 2 / 2 - lam * u = -(u ^ 2 / ((11 / 5) * t N)) := by
    have h2 : u ^ 2 / ((11 / 5) * t N) = lam * u / 2 := by
      rw [div_eq_iff (by positivity)]
      linear_combination (-u) * h1
    rw [h2]
    linear_combination (lam / 2) * h1
  rw [← hexp, Real.exp_sub]
  rw [le_div_iff₀ (Real.exp_pos _)]
  linarith [hmain]

end Grid

/-! ### All coordinates, integer and continuous time -/

section Norm

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)

/-- The `2d` signed coordinate directions. -/
noncomputable def dirVec (p : Fin d × Bool) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single p.1 (if p.2 then (1 : ℝ) else -1)

theorem norm_dirVec (p : Fin d × Bool) : ‖dirVec p‖ = 1 := by
  unfold dirVec
  rw [EuclideanSpace.norm_single]
  split_ifs <;> simp

theorem exists_dir {x : EuclideanSpace ℝ (Fin d)} {u : ℝ} (hd : 1 ≤ d) (hx : u ≤ ‖x‖)
    (hu : 0 ≤ u) : ∃ p : Fin d × Bool, u / Real.sqrt d ≤ ⟪dirVec p, x⟫_ℝ := by
  by_contra hcon
  push_neg at hcon
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hr : ∀ i : Fin d, x i ^ 2 < (u / Real.sqrt d) ^ 2 := by
    intro i
    have h1 := hcon (i, true)
    have h2 := hcon (i, false)
    simp [dirVec, EuclideanSpace.inner_single_left] at h1 h2
    have : |x i| < u / Real.sqrt d := abs_lt.2 ⟨by linarith, h1⟩
    calc x i ^ 2 = |x i| ^ 2 := (sq_abs _).symm
      _ < (u / Real.sqrt d) ^ 2 := pow_lt_pow_left₀ this (abs_nonneg _) (by norm_num)
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsum : ‖x‖ ^ 2 < u ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have : ∑ i : Fin d, ‖x i‖ ^ 2 < ∑ _i : Fin d, (u / Real.sqrt d) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty univ_nonempty (fun i _ => by simpa using hr i)
    refine this.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hd0.le]
    field_simp
  nlinarith [sq_nonneg (‖x‖ - u), norm_nonneg x]

/-- All signed coordinates: the tail of the maximal norm on a grid. -/
theorem grid_norm_tail (hd : 1 ≤ d) (t : ℕ → ℝ) (ht : Monotone t) (ht0 : t 0 = 0) (N : ℕ)
    (u : ℝ) (hu : 0 ≤ u) :
    B.law.real {b | ∃ j ≤ N, u ≤ ‖B.path (t j) b‖} ≤
      (2 * d) * Real.exp (-((u ^ 2 / d) / ((11 / 5) * t N))) := by
  haveI := B.probability
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsub : {b | ∃ j ≤ N, u ≤ ‖B.path (t j) b‖} ⊆
      ⋃ p ∈ (univ : Finset (Fin d × Bool)),
        {b | ∃ j ≤ N, u / Real.sqrt d ≤ ⟪dirVec p, B.path (t j) b⟫_ℝ} := by
    rintro b ⟨j, hj, hjb⟩
    obtain ⟨p, hp⟩ := exists_dir hd hjb hu
    exact mem_biUnion (mem_univ p) ⟨j, hj, hp⟩
  refine (measureReal_mono hsub).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hu' : 0 ≤ u / Real.sqrt d := div_nonneg hu (Real.sqrt_nonneg _)
  have hterm : ∀ p ∈ (univ : Finset (Fin d × Bool)),
      B.law.real {b | ∃ j ≤ N, u / Real.sqrt d ≤ ⟪dirVec p, B.path (t j) b⟫_ℝ} ≤
        Real.exp (-((u ^ 2 / d) / ((11 / 5) * t N))) := by
    intro p _
    have := grid_tail B (dirVec p) (norm_dirVec p) t ht ht0 N _ hu'
    rwa [div_pow, Real.sq_sqrt hd0.le] at this
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  ring

/-- **Integer-time maximal tail** (export; the form of `maxTail` in `OccupationHoleHit`), with
`C₁ = 2d`, `c₁ = 5/(11 d)`. -/
theorem integer_maximal_tail (hd : 1 ≤ d) (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    B.law.real (⋃ j ∈ Finset.range (n + 1), {w | u ≤ ‖B.path j w‖}) ≤
      (2 * d) * Real.exp (-((5 / (11 * d)) * (u ^ 2 / n))) := by
  have h := grid_norm_tail B hd (fun j : ℕ => (j : ℝ)) (fun _ _ hab => Nat.cast_le.mpr hab)
    (by simp) n u hu
  have e : (⋃ j ∈ Finset.range (n + 1), {w | u ≤ ‖B.path j w‖}) =
      {b | ∃ j ≤ n, u ≤ ‖B.path ((j : ℕ) : ℝ) b‖} := by
    ext w
    simp [Nat.lt_succ_iff]
  rw [e]
  refine h.trans (le_of_eq ?_)
  congr 2
  ring

/-- The complement of the good event `{∀ j ≤ m, ‖B_j‖ ≤ s}` (`hε` of `LogRadiusBlockDrift`). -/
theorem good_event_compl_le (hd : 1 ≤ d) (m : ℕ) (s : ℝ) (hs : 0 < s) :
    B.law.real {w | ∀ j ≤ m, ‖B.path j w‖ ≤ s}ᶜ ≤
      (2 * d) * Real.exp (-((5 / (11 * d)) * (s ^ 2 / m))) := by
  haveI := B.probability
  refine le_trans (measureReal_mono ?_) (integer_maximal_tail B hd m s hs.le)
  intro w hw
  simp only [mem_compl_iff, mem_setOf_eq, not_forall, not_le] at hw
  obtain ⟨j, hj, hjs⟩ := hw
  simp only [mem_iUnion, mem_setOf_eq]
  exact ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), hjs.le⟩

/-! ### Continuous time -/

theorem exists_dyadic {f : ℝ → ℝ} (hf : Continuous f) {t u' : ℝ} (n : ℕ) (ht0 : 0 ≤ t)
    (htn : t ≤ n) (hu : u' < f t) :
    ∃ (m j : ℕ), j ≤ n * 2 ^ m ∧ u' < f ((j : ℝ) / 2 ^ m) := by
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hf.continuousAt (f t - u') (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, ⌈t * 2 ^ m⌉₊, ?_, ?_⟩
  · rw [Nat.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_right htn (by positivity)
  · have hp : (0 : ℝ) < 2 ^ m := by positivity
    have h1 : t ≤ (⌈t * 2 ^ m⌉₊ : ℝ) / 2 ^ m := by
      rw [le_div_iff₀ hp]
      exact Nat.le_ceil _
    have h2 : (⌈t * 2 ^ m⌉₊ : ℝ) / 2 ^ m < t + (1 / 2) ^ m := by
      rw [div_lt_iff₀ hp]
      have := Nat.ceil_lt_add_one (mul_nonneg ht0 hp.le)
      rw [one_div, inv_pow, add_mul, inv_mul_cancel₀ hp.ne']
      linarith
    have hd : dist ((⌈t * 2 ^ m⌉₊ : ℝ) / 2 ^ m) t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have := hδf hd
    rw [Real.dist_eq] at this
    have := (abs_lt.1 this).1
    linarith

/-- **Continuous-time maximal tail** (export; non-strict threshold).  For paths continuous in time,
`P(∃ t ∈ [0,n], u ≤ ‖B_t‖) ≤ 2d exp(-(5/(11d)) u²/n)`. -/
theorem continuous_maximal_tail (hd : 1 ≤ d) (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : 0 ≤ u) :
    B.law.real {w | ∃ t ∈ Icc (0 : ℝ) n, u ≤ ‖B.path t w‖} ≤
      (2 * d) * Real.exp (-((5 / (11 * d)) * (u ^ 2 / n))) := by
  haveI := B.probability
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set g : ℝ → ℝ := fun v => (2 * d) * Real.exp (-((5 / (11 * d)) * (v ^ 2 / n))) with hg
  have hgcont : Continuous g := by
    rw [hg]; fun_prop
  have hg0 : ∀ v, 0 ≤ g v := fun v => by rw [hg]; positivity
  -- dyadic grids
  have hgrid : ∀ (m : ℕ) (v : ℝ), 0 ≤ v →
      B.law.real {w | ∃ j ≤ n * 2 ^ m, v ≤ ‖B.path ((j : ℝ) / 2 ^ m) w‖} ≤ g v := by
    intro m v hv
    have hmono : Monotone (fun j : ℕ => (j : ℝ) / 2 ^ m) := fun a b hab => by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      exact div_le_div_of_nonneg_right this (by positivity)
    have h := grid_norm_tail B hd (fun j : ℕ => (j : ℝ) / 2 ^ m) hmono (by simp) (n * 2 ^ m) v hv
    have hT : ((n * 2 ^ m : ℕ) : ℝ) / 2 ^ m = n := by
      push_cast
      field_simp
    simp only [hT] at h
    refine h.trans (le_of_eq ?_)
    rw [hg]
    congr 2
    ring
  have hlt : ∀ v : ℝ, 0 ≤ v → v < u →
      B.law.real {w | ∃ t ∈ Icc (0 : ℝ) n, u ≤ ‖B.path t w‖} ≤ g v := by
    intro v hv hvu
    let G : ℕ → Set Ξ := fun m => {w | ∃ j ≤ n * 2 ^ m, v ≤ ‖B.path ((j : ℝ) / 2 ^ m) w‖}
    have hGmono : Monotone G := by
      refine monotone_nat_of_le_succ (fun m w hw => ?_)
      obtain ⟨j, hj, hjw⟩ := hw
      refine ⟨2 * j, by rw [pow_succ, ← mul_assoc]; omega, ?_⟩
      have : ((2 * j : ℕ) : ℝ) / 2 ^ (m + 1) = (j : ℝ) / 2 ^ m := by
        push_cast; rw [pow_succ]; field_simp; ring
      rw [this]; exact hjw
    have hsub : {w | ∃ t ∈ Icc (0 : ℝ) n, u ≤ ‖B.path t w‖} ⊆ ⋃ m, G m := by
      rintro w ⟨t, ⟨ht0, htn⟩, hut⟩
      obtain ⟨m, j, hj, hjw⟩ := exists_dyadic (f := fun s => ‖B.path s w‖)
        (continuous_norm.comp (B.continuousPath w)) n ht0 htn (lt_of_lt_of_le hvu hut)
      exact mem_iUnion.2 ⟨m, j, hj, hjw.le⟩
    have hU : B.law (⋃ m, G m) ≤ ENNReal.ofReal (g v) := by
      rw [hGmono.measure_iUnion]
      refine iSup_le (fun m => ?_)
      rw [← ENNReal.ofReal_toReal (measure_ne_top B.law (G m))]
      exact ENNReal.ofReal_le_ofReal (hgrid m v hv)
    exact (measureReal_mono hsub).trans (ENNReal.toReal_le_of_le_ofReal (hg0 v) hU)
  rcases hu.eq_or_lt with rfl | hupos
  · have : g 0 = 2 * d := by rw [hg]; simp
    rw [show (2 * (d : ℝ)) * Real.exp (-((5 / (11 * d)) * ((0 : ℝ) ^ 2 / n))) = g 0 from rfl, this]
    have h1 : (1 : ℝ) ≤ 2 * d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact measureReal_le_one.trans h1
  · -- let the threshold increase to `u`
    have hseq : Tendsto (fun k : ℕ => u - u * (1 / ((k : ℝ) + 1))) atTop (𝓝 u) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul u)
    have hlim := (hgcont.tendsto u).comp hseq
    refine ge_of_tendsto' hlim (fun k => ?_)
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact hlt _ (by nlinarith) (by nlinarith)

/-- Strict threshold: contained in the non-strict one. -/
theorem continuous_maximal_tail_strict (hd : 1 ≤ d) (n : ℕ) (hn : 0 < n) (u : ℝ) (hu : 0 ≤ u) :
    B.law.real {w | ∃ t ∈ Icc (0 : ℝ) n, u < ‖B.path t w‖} ≤
      (2 * d) * Real.exp (-((5 / (11 * d)) * (u ^ 2 / n))) := by
  haveI := B.probability
  refine le_trans (measureReal_mono ?_) (continuous_maximal_tail B hd n hn u hu)
  rintro w ⟨t, ht, h⟩
  exact ⟨t, ht, h.le⟩

end Norm

#print axioms ORRW.Theorem11.Occupation.exp_submartingale
#print axioms ORRW.Theorem11.Occupation.grid_tail
#print axioms ORRW.Theorem11.Occupation.integer_maximal_tail
#print axioms ORRW.Theorem11.Occupation.continuous_maximal_tail
#print axioms ORRW.Theorem11.Occupation.good_event_compl_le

end ORRW.Theorem11.Occupation
