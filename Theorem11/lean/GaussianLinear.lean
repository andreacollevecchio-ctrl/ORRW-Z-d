import GaussianComparison

/-!
# Gaussian linear images with orthogonal rows

Main result `gaussian_linear_law`: if `x` has the standard Gaussian product law on a finite index type
`ι` and the rows `A i j : ι → ℝ` are orthogonal with `‖A i j‖² = v i`, then
`(∑ l, A i j l * x l)_{i,j}` has the law `⊗_i ⊗_j N(0, v i)`.  The proof uses the uniqueness theorem
for characteristic functions (`ext_of_integral_char_eq`) and a product formula for integrals of
bounded complex functions of independent coordinates.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped BigOperators Classical NNReal BoundedContinuousFunction

namespace ORRW.Theorem11.Coupling.Levy

/-! ## Product measures -/

theorem pi_map_pi' {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, α i → β i) (hf : ∀ i, Measurable (f i)) :
    (Measure.pi μ).map (fun x i => f i (x i)) = Measure.pi (fun i => (μ i).map (f i)) := by
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  have hm : Measurable (fun (x : ∀ i, α i) i => f i (x i)) :=
    measurable_pi_lambda _ (fun i => (hf i).comp (measurable_pi_apply i))
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : (fun (x : ∀ i, α i) i => f i (x i)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => f i ⁻¹' s i) := by
    ext x
    simp
  rw [h, Measure.pi_pi]
  exact Finset.prod_congr rfl (fun i _ => (Measure.map_apply (hf i) (hs i)).symm)

theorem pi_marginal {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    (Measure.pi μ).map (fun x => x i) = μ i := by
  ext T hT
  rw [Measure.map_apply (measurable_pi_apply i) hT]
  have h : (fun x : ∀ i, α i => x i) ⁻¹' T =
      Set.pi Set.univ (Function.update (fun j => (Set.univ : Set (α j))) i T) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hx j
      by_cases hj : j = i
      · subst hj
        simpa using hx
      · simp [Function.update_of_ne hj]
    · intro hx
      simpa using hx i
  rw [h, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-! ## Independent complex products -/

lemma bdd_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {W : Ω → ℂ} (hW : Measurable W) (hb : ∀ ω, ‖W ω‖ ≤ 1) : Integrable W μ :=
  Integrable.mono' (integrable_const (1 : ℝ)) hW.aestronglyMeasurable (ae_of_all _ hb)

lemma bdd_integrable_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ 1) : Integrable f μ :=
  Integrable.mono' (integrable_const (1 : ℝ)) hf.aestronglyMeasurable
    (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hb ω))

lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg b), abs_nonneg a]

lemma integral_mul_indep_complex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℂ} (hX : Measurable X) (hY : Measurable Y)
    (hXb : ∀ ω, ‖X ω‖ ≤ 1) (hYb : ∀ ω, ‖Y ω‖ ≤ 1) (h : IndepFun X Y μ) :
    ∫ ω, X ω * Y ω ∂μ = (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ := by
  have hXi : Integrable X μ := bdd_integrable hX hXb
  have hYi : Integrable Y μ := bdd_integrable hY hYb
  have hXYb : ∀ ω, ‖X ω * Y ω‖ ≤ 1 := fun ω => by
    rw [norm_mul]
    nlinarith [norm_nonneg (X ω), norm_nonneg (Y ω), hXb ω, hYb ω,
      mul_le_mul_of_nonneg_right (hXb ω) (norm_nonneg (Y ω))]
  have hXYi : Integrable (fun ω => X ω * Y ω) μ := bdd_integrable (hX.mul hY) hXYb
  have hre : ∀ {W : Ω → ℂ}, Integrable W μ → ∫ ω, (W ω).re ∂μ = (∫ ω, W ω ∂μ).re := by
    intro W hW
    simpa using integral_re hW
  have him : ∀ {W : Ω → ℂ}, Integrable W μ → ∫ ω, (W ω).im ∂μ = (∫ ω, W ω ∂μ).im := by
    intro W hW
    simpa using integral_im hW
  have mre : Measurable (fun ω => (X ω).re) := Complex.measurable_re.comp hX
  have mim : Measurable (fun ω => (X ω).im) := Complex.measurable_im.comp hX
  have nre : Measurable (fun ω => (Y ω).re) := Complex.measurable_re.comp hY
  have nim : Measurable (fun ω => (Y ω).im) := Complex.measurable_im.comp hY
  have bXre : ∀ ω, |(X ω).re| ≤ 1 := fun ω => (Complex.abs_re_le_norm _).trans (hXb ω)
  have bXim : ∀ ω, |(X ω).im| ≤ 1 := fun ω => (Complex.abs_im_le_norm _).trans (hXb ω)
  have bYre : ∀ ω, |(Y ω).re| ≤ 1 := fun ω => (Complex.abs_re_le_norm _).trans (hYb ω)
  have bYim : ∀ ω, |(Y ω).im| ≤ 1 := fun ω => (Complex.abs_im_le_norm _).trans (hYb ω)
  have i_rr : IndepFun (fun ω => (X ω).re) (fun ω => (Y ω).re) μ :=
    h.comp Complex.measurable_re Complex.measurable_re
  have i_ii : IndepFun (fun ω => (X ω).im) (fun ω => (Y ω).im) μ :=
    h.comp Complex.measurable_im Complex.measurable_im
  have i_ri : IndepFun (fun ω => (X ω).re) (fun ω => (Y ω).im) μ :=
    h.comp Complex.measurable_re Complex.measurable_im
  have i_ir : IndepFun (fun ω => (X ω).im) (fun ω => (Y ω).re) μ :=
    h.comp Complex.measurable_im Complex.measurable_re
  have k_rr := i_rr.integral_mul' mre.aestronglyMeasurable nre.aestronglyMeasurable
  have k_ii := i_ii.integral_mul' mim.aestronglyMeasurable nim.aestronglyMeasurable
  have k_ri := i_ri.integral_mul' mre.aestronglyMeasurable nim.aestronglyMeasurable
  have k_ir := i_ir.integral_mul' mim.aestronglyMeasurable nre.aestronglyMeasurable
  have j_rr : Integrable (fun ω => (X ω).re * (Y ω).re) μ :=
    bdd_integrable_real (mre.mul nre) (fun ω => abs_mul_le_one (bXre ω) (bYre ω))
  have j_ii : Integrable (fun ω => (X ω).im * (Y ω).im) μ :=
    bdd_integrable_real (mim.mul nim) (fun ω => abs_mul_le_one (bXim ω) (bYim ω))
  have j_ri : Integrable (fun ω => (X ω).re * (Y ω).im) μ :=
    bdd_integrable_real (mre.mul nim) (fun ω => abs_mul_le_one (bXre ω) (bYim ω))
  have j_ir : Integrable (fun ω => (X ω).im * (Y ω).re) μ :=
    bdd_integrable_real (mim.mul nre) (fun ω => abs_mul_le_one (bXim ω) (bYre ω))
  apply Complex.ext
  · rw [Complex.mul_re, ← hre hXi, ← hre hYi, ← him hXi, ← him hYi, ← hre hXYi]
    simp only [Complex.mul_re]
    rw [integral_sub j_rr j_ii, k_rr, k_ii]
  · rw [Complex.mul_im, ← hre hXi, ← hre hYi, ← him hXi, ← him hYi, ← him hXYi]
    simp only [Complex.mul_im]
    rw [integral_add j_ri j_ir, k_ri, k_ir]

theorem integral_pi_prod_complex {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, E i → ℂ) (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, ‖f i x‖ ≤ 1) :
    ∫ x, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫ x, f i x ∂(μ i) := by
  have hind : iIndepFun (fun i (x : ∀ i, E i) => x i) (Measure.pi μ) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)]
    have e1 : (Measure.pi μ).map (fun (ω : ∀ i, E i) (i : ι) => ω i) = Measure.pi μ :=
      Measure.map_id
    rw [e1]
    simp only [pi_marginal μ]
  have key : ∀ s : Finset ι, ∫ x, ∏ i ∈ s, f i (x i) ∂(Measure.pi μ) =
      ∏ i ∈ s, ∫ x, f i x ∂(μ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      rw [← ih]
      have hA : ∫ x, f a (x a) ∂(Measure.pi μ) = ∫ x, f a x ∂(μ a) := by
        rw [← pi_marginal μ a]
        exact (integral_map (measurable_pi_apply a).aemeasurable
          (hf a).aestronglyMeasurable).symm
      rw [← hA]
      have mA : Measurable (fun x : ∀ i, E i => f a (x a)) := (hf a).comp (measurable_pi_apply a)
      have mB : Measurable (fun x : ∀ i, E i => ∏ i ∈ s, f i (x i)) :=
        Finset.measurable_prod s (fun i _ => (hf i).comp (measurable_pi_apply i))
      have bB : ∀ x : ∀ i, E i, ‖∏ i ∈ s, f i (x i)‖ ≤ 1 := fun x =>
        (Finset.norm_prod_le _ _).trans
          (Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hb i _))
      have hg : iIndepFun (fun i (x : ∀ i, E i) => f i (x i)) (Measure.pi μ) :=
        hind.comp f hf
      have hI : IndepFun (fun x : ∀ i, E i => f a (x a)) (fun x => ∏ i ∈ s, f i (x i))
          (Measure.pi μ) := by
        have h0 := (hg.indepFun_finset_prod_of_not_mem
          (fun i => (hf i).comp (measurable_pi_apply i)) ha).symm
        refine h0.congr ?_ ?_
        · exact Filter.EventuallyEq.rfl
        · refine Filter.Eventually.of_forall (fun x => ?_)
          simp [Finset.prod_apply]
      rw [integral_mul_indep_complex mA mB (fun x => hb a _) bB hI]
  exact key Finset.univ

/-! ## Gaussian characteristic integrals -/

theorem exp_prod_neg {κ : Type*} [Fintype κ] (a : κ → ℝ) :
    ∏ i, Complex.exp (-((a i : ℝ) : ℂ) / 2) = Complex.exp (-((∑ i, a i : ℝ) : ℂ) / 2) := by
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, Finset.sum_div, Finset.sum_neg_distrib, neg_div]

theorem charint_pi {ι : Type*} [Fintype ι] (u : ι → ℝ≥0) (w : ι → ℝ) :
    ∫ y, Complex.exp (((∑ l, w l * y l : ℝ) : ℂ) * Complex.I)
      ∂(Measure.pi (fun l => gaussianReal 0 (u l))) =
      Complex.exp (-((∑ l, (u l : ℝ) * w l ^ 2 : ℝ) : ℂ) / 2) := by
  have h1 : ∀ y : ι → ℝ, Complex.exp (((∑ l, w l * y l : ℝ) : ℂ) * Complex.I) =
      ∏ l, Complex.exp (((w l * y l : ℝ) : ℂ) * Complex.I) := by
    intro y
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [h1]
  have hmeas : ∀ l, Measurable (fun y : ℝ => Complex.exp (((w l * y : ℝ) : ℂ) * Complex.I)) := by
    intro l
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)).measurable
  have hb : ∀ l (y : ℝ), ‖Complex.exp (((w l * y : ℝ) : ℂ) * Complex.I)‖ ≤ 1 :=
    fun l y => (Complex.norm_exp_ofReal_mul_I _).le
  refine (integral_pi_prod_complex (fun l => gaussianReal 0 (u l))
    (fun l y => Complex.exp (((w l * y : ℝ) : ℂ) * Complex.I)) hmeas hb).trans ?_
  have h2 : ∀ l, ∫ y, Complex.exp (((w l * y : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 (u l)) =
      Complex.exp (-(((u l : ℝ) * w l ^ 2 : ℝ) : ℂ) / 2) := by
    intro l
    have h := charFun_gaussianReal (μ := 0) (v := u l) (w l)
    rw [charFun_apply_real] at h
    simp only [Complex.ofReal_mul]
    rw [h]
    congr 1
    push_cast
    ring
  rw [Finset.prod_congr rfl (fun l _ => h2 l)]
  exact exp_prod_neg (fun l => (u l : ℝ) * w l ^ 2)

theorem gaussian_scale (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun x => Real.sqrt (v : ℝ) * x) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]

/-! ## The pairing used for characteristic functions -/

noncomputable def pairing (κ Jv : Type*) [Fintype κ] [Fintype Jv] :
    (κ → Jv → ℝ) →ₗ[ℝ] (κ → Jv → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => ∑ i, ∑ j, a i j * b i j)
    (by
      intro m1 m2 n
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro c m n
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring)))
    (by
      intro m n1 n2
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c m n
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring)))

theorem pairing_apply (κ Jv : Type*) [Fintype κ] [Fintype Jv] (a b : κ → Jv → ℝ) :
    pairing κ Jv a b = ∑ i, ∑ j, a i j * b i j := rfl

theorem pairing_ne (κ Jv : Type*) [Fintype κ] [Fintype Jv] :
    ∀ a : κ → Jv → ℝ, a ≠ 0 → pairing κ Jv a ≠ 0 := by
  intro a ha h
  apply ha
  have h0 : ∑ i, ∑ j, a i j * a i j = 0 := by
    have := LinearMap.congr_fun h a
    rw [pairing_apply] at this
    simpa using this
  funext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (a i j)))).1 h0 i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (a i j))).1 h1 j (Finset.mem_univ j)
  exact mul_self_eq_zero.1 h2

theorem pairing_cont (κ Jv : Type*) [Fintype κ] [Fintype Jv] :
    Continuous fun p : (κ → Jv → ℝ) × (κ → Jv → ℝ) => pairing κ Jv p.1 p.2 := by
  simp only [pairing_apply]
  refine continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ => ?_))
  exact (((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))).mul
    (((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)))

noncomputable def phi {κ Jv : Type*} [Fintype κ] [Fintype Jv] (w y : κ → Jv → ℝ) : ℂ :=
  Complex.exp (((∑ i, ∑ j, w i j * y i j : ℝ) : ℂ) * Complex.I)

theorem phi_cont {κ Jv : Type*} [Fintype κ] [Fintype Jv] (w : κ → Jv → ℝ) :
    Continuous (fun y : κ → Jv → ℝ => phi w y) := by
  unfold phi
  refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
  exact continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ =>
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))))

theorem sum_sq_eq {ι κ Jv : Type*} [Fintype ι] [Fintype κ] [Fintype Jv]
    (A : κ → Jv → ι → ℝ) (v : κ → ℝ≥0)
    (horth : ∀ i j i' j', ∑ l, A i j l * A i' j' l =
      if i = i' ∧ j = j' then (v i : ℝ) else 0) (w : κ → Jv → ℝ) :
    ∑ l, (∑ i, ∑ j, w i j * A i j l) ^ 2 = ∑ i, ∑ j, (v i : ℝ) * w i j ^ 2 := by
  have hc : ∀ l, ∑ i, ∑ j, w i j * A i j l =
      ∑ p : κ × Jv, w p.1 p.2 * A p.1 p.2 l :=
    fun l => (Fintype.sum_prod_type (fun p : κ × Jv => w p.1 p.2 * A p.1 p.2 l)).symm
  have hr : ∑ i, ∑ j, (v i : ℝ) * w i j ^ 2 = ∑ p : κ × Jv, (v p.1 : ℝ) * w p.1 p.2 ^ 2 :=
    (Fintype.sum_prod_type (fun p : κ × Jv => (v p.1 : ℝ) * w p.1 p.2 ^ 2)).symm
  simp_rw [hc]
  rw [hr]
  calc ∑ l, (∑ p : κ × Jv, w p.1 p.2 * A p.1 p.2 l) ^ 2
      = ∑ l, ∑ p : κ × Jv, ∑ q : κ × Jv,
          (w p.1 p.2 * w q.1 q.2) * (A p.1 p.2 l * A q.1 q.2 l) := by
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
    _ = ∑ p : κ × Jv, ∑ q : κ × Jv, ∑ l,
          (w p.1 p.2 * w q.1 q.2) * (A p.1 p.2 l * A q.1 q.2 l) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
    _ = ∑ p : κ × Jv, ∑ q : κ × Jv,
          (if p = q then (v p.1 : ℝ) * w p.1 p.2 ^ 2 else 0) := by
        refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
        rw [← Finset.mul_sum, horth p.1 p.2 q.1 q.2]
        by_cases h : p = q
        · subst h
          rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
          ring
        · have h' : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun hh => h (Prod.ext hh.1 hh.2)
          rw [if_neg h', if_neg h]
          ring
    _ = ∑ p : κ × Jv, (v p.1 : ℝ) * w p.1 p.2 ^ 2 := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        simp

/-! ## Lemma G: orthogonal Gaussian linear images -/

theorem gaussian_linear_law {ι κ Jv : Type*} [Fintype ι] [Fintype κ] [Fintype Jv]
    (A : κ → Jv → ι → ℝ) (v : κ → ℝ≥0)
    (horth : ∀ i j i' j', ∑ l, A i j l * A i' j' l =
      if i = i' ∧ j = j' then (v i : ℝ) else 0) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun x i j => ∑ l, A i j l * x l) =
      Measure.pi (fun i : κ => Measure.pi (fun _ : Jv => gaussianReal 0 (v i))) := by
  have hmeas : Measurable (fun (x : ι → ℝ) (i : κ) (j : Jv) => ∑ l, A i j l * x l) := by
    refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_))
    exact Finset.measurable_sum _ (fun l _ => measurable_const.mul (measurable_pi_apply l))
  haveI : IsProbabilityMeasure ((Measure.pi (fun _ : ι => gaussianReal 0 1)).map
      (fun (x : ι → ℝ) (i : κ) (j : Jv) => ∑ l, A i j l * x l)) :=
    isProbabilityMeasure_map hmeas.aemeasurable
  have hL := pairing_cont κ Jv
  have hchar : ∀ (w y : κ → Jv → ℝ),
      BoundedContinuousFunction.char (L := pairing κ Jv) Real.continuous_probChar hL w y =
        phi w y := by
    intro w y
    have hs : (∑ i, ∑ j, y i j * w i j) = ∑ i, ∑ j, w i j * y i j :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))
    rw [BoundedContinuousFunction.char_apply, Real.probChar_apply, pairing_apply, hs]
    rfl
  letI (i : κ) : IsProbabilityMeasure (Measure.pi (fun _ : Jv => gaussianReal 0 (v i))) := inferInstance
  refine ext_of_integral_char_eq (L := pairing κ Jv) Real.continuous_probChar
    Real.probChar_ne_one (pairing_ne κ Jv) hL (fun w => ?_)
  simp_rw [hchar]
  rw [integral_map hmeas.aemeasurable (phi_cont w).aestronglyMeasurable]
  -- left side
  set c : ι → ℝ := fun l => ∑ i, ∑ j, w i j * A i j l with hc
  have hlin : ∀ x : ι → ℝ, phi w (fun i j => ∑ l, A i j l * x l) =
      Complex.exp (((∑ l, c l * x l : ℝ) : ℂ) * Complex.I) := by
    intro x
    have e1 : ∀ i j, w i j * (∑ l, A i j l * x l) = ∑ l, (w i j * A i j l) * x l := by
      intro i j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    have e2 : ∀ l, c l * x l = ∑ i, ∑ j, (w i j * A i j l) * x l := by
      intro l
      simp only [hc, Finset.sum_mul]
    have hs : ∑ i, ∑ j, w i j * (∑ l, A i j l * x l) = ∑ l, c l * x l := by
      simp_rw [e1, e2]
      calc ∑ i, ∑ j, ∑ l, (w i j * A i j l) * x l
          = ∑ i, ∑ l, ∑ j, (w i j * A i j l) * x l :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ l, ∑ i, ∑ j, (w i j * A i j l) * x l := Finset.sum_comm
    unfold phi
    rw [hs]
  simp_rw [hlin]
  have hL1 := charint_pi (fun _ : ι => (1 : ℝ≥0)) c
  simp only [NNReal.coe_one, one_mul] at hL1
  rw [hL1]
  -- right side
  have hprod : ∀ y : κ → Jv → ℝ, phi w y =
      ∏ i, Complex.exp (((∑ j, w i j * y i j : ℝ) : ℂ) * Complex.I) := by
    intro y
    unfold phi
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hprod]
  have hmeasf : ∀ i, Measurable (fun z : Jv → ℝ =>
      Complex.exp (((∑ j, w i j * z j : ℝ) : ℂ) * Complex.I)) := by
    intro i
    refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul
      continuous_const)).measurable
    exact continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))
  have hbf : ∀ i (z : Jv → ℝ),
      ‖Complex.exp (((∑ j, w i j * z j : ℝ) : ℂ) * Complex.I)‖ ≤ 1 :=
    fun i z => (Complex.norm_exp_ofReal_mul_I _).le
  refine Eq.trans ?_ (integral_pi_prod_complex
    (fun i : κ => Measure.pi (fun _ : Jv => gaussianReal 0 (v i)))
    (fun i z => Complex.exp (((∑ j, w i j * z j : ℝ) : ℂ) * Complex.I)) hmeasf hbf).symm
  have hin : ∀ i, ∫ z, Complex.exp (((∑ j, w i j * z j : ℝ) : ℂ) * Complex.I)
      ∂(Measure.pi (fun _ : Jv => gaussianReal 0 (v i))) =
      Complex.exp (-((∑ j, (v i : ℝ) * w i j ^ 2 : ℝ) : ℂ) / 2) :=
    fun i => charint_pi (fun _ : Jv => v i) (w i)
  rw [Finset.prod_congr rfl (fun i _ => hin i),
    exp_prod_neg (fun i => ∑ j, (v i : ℝ) * w i j ^ 2)]
  congr 3
  exact congrArg Complex.ofReal (sum_sq_eq A v horth w)

/-! ## Passing to limits of laws -/

theorem map_eq_of_tendsto {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace E] [TopologicalSpace E] [HasOuterApproxClosed E]
    [BorelSpace E] (X : ℕ → Ω → E) (Y : Ω → E) (ν : ℕ → Measure E) (ν' : Measure E)
    [IsProbabilityMeasure ν']
    (hXm : ∀ m, Measurable (X m)) (hYm : Measurable Y)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun m => X m ω) atTop (𝓝 (Y ω)))
    (hX : ∀ m, P.map (X m) = ν m)
    (hν : ∀ f : E →ᵇ ℝ, Tendsto (fun m => ∫ x, f x ∂(ν m)) atTop (𝓝 (∫ x, f x ∂ν'))) :
    P.map Y = ν' := by
  haveI : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map hYm.aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hYm.aemeasurable f.continuous.aestronglyMeasurable]
  have h1 : Tendsto (fun m => ∫ ω, f (X m ω) ∂P) atTop (𝓝 (∫ ω, f (Y ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun m => (f.continuous.measurable.comp (hXm m)).aestronglyMeasurable)
      (integrable_const _) (fun m => Filter.Eventually.of_forall (fun ω => f.norm_coe_le_norm _))
      ?_
    filter_upwards [hlim] with ω hω
    exact (f.continuous.tendsto _).comp hω
  have h2 : ∀ m, ∫ ω, f (X m ω) ∂P = ∫ x, f x ∂(ν m) := by
    intro m
    rw [← hX m, integral_map (hXm m).aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [h2] at h1
  exact tendsto_nhds_unique h1 (hν f)

#print axioms gaussian_linear_law
#print axioms map_eq_of_tendsto
end ORRW.Theorem11.Coupling.Levy
