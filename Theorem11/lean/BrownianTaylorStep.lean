import GaussianComparison
import HarmonicCutoff
import BrownianDyadicIndependence

/-!
# Task 51, one Taylor step

For `0 ≤ u ≤ w` and `f ∈ C^∞` with `Δ f = 0` on the open annulus `{a < ‖y‖ < b}` and derivatives
`f, Df, D²f, D³f` bounded by `K`:

  `|E[ 1_{survive u} (f(x + B_w) - f(x + B_u)) ]| ≤ (K/6) · vectorNormalMoment d 3 · (√(w-u))^3`.

Proof.  Write `Y = x + B_u`, `v = B_w - B_u`, `G = 1_{survive u}` and expand
`f(Y+v) = f(Y) + Σ_i v_i ∂_i f(Y) + ½ Σ_{ij} v_i v_j ∂_ij f(Y) + R` (coordinates in the standard
basis).  `G ∂_i f(Y)` and `G ∂_ij f(Y)` are `pathAlg B u`-measurable and bounded, hence independent of
`v` (`indep_pathAlg`), so
`E[G ∂_i f(Y) v_i] = E[G ∂_i f(Y)] E[v_i] = 0` and
`E[G ∂_ij f(Y) v_i v_j] = E[G ∂_ij f(Y)] (w-u) δ_ij`.  The latter sums to
`(w-u) E[G Δf(Y)] = 0`, because `G ≠ 0` forces `a < ‖Y‖ < b` (`survive_inside`).
The remainder is bounded by the Taylor step `taylor_step` and the Gaussian cubic moment
`gaussianVectorMoment`.


-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical BigOperators NNReal InnerProductSpace ContDiff


set_option maxHeartbeats 1200000
namespace ORRW.Theorem11.Coupling
attribute [local instance] thirdDerivativeNorm
open PathMaximum

/-! ## 1. Coordinate expansions of linear and bilinear forms -/

theorem lin_expand {d : ℕ} (L : Cell d →L[ℝ] ℝ) (v : Cell d) :
    L v = ∑ i, ⟪stdBasis d i, v⟫_ℝ * L (stdBasis d i) := by
  have h := (stdBasis d).sum_repr' v
  calc L v = L (∑ i, ⟪stdBasis d i, v⟫_ℝ • stdBasis d i) := by rw [h]
    _ = ∑ i, ⟪stdBasis d i, v⟫_ℝ * L (stdBasis d i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])

theorem bilin_expand {d : ℕ} (T : Cell d →L[ℝ] Cell d →L[ℝ] ℝ) (v : Cell d) :
    T v v = ∑ i, ∑ j, ⟪stdBasis d i, v⟫_ℝ * ⟪stdBasis d j, v⟫_ℝ * T (stdBasis d i) (stdBasis d j) := by
  calc T v v = ∑ i, ⟪stdBasis d i, v⟫_ℝ * T (stdBasis d i) v := by
        simpa only [ContinuousLinearMap.flip_apply] using lin_expand (T.flip v) v
    _ = ∑ i, ∑ j, ⟪stdBasis d i, v⟫_ℝ * ⟪stdBasis d j, v⟫_ℝ * T (stdBasis d i) (stdBasis d j) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [lin_expand (T (stdBasis d i)) v, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)

theorem measurable_inner_right {d : ℕ} (e : Cell d) : Measurable (fun y : Cell d => ⟪e, y⟫_ℝ) :=
  (continuous_const.inner continuous_id).measurable

theorem integrable_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → ℝ} (hFm : AEStronglyMeasurable F P) {C : ℝ} (h : ∀ sample, ‖F sample‖ ≤ C) : Integrable F P :=
  Integrable.mono' (integrable_const C) hFm (ae_of_all _ h)

/-! ## 2. Gaussian moments of the increment -/

/-- The variance of `⟪e, B_w - B_u⟫`, as in `IsBM.inc`. -/
noncomputable def coordVar {d : ℕ} (u w : ℝ) (e : Cell d) : ℝ≥0 :=
  ⟨|w - u|, abs_nonneg _⟩ * ⟨‖e‖ ^ 2, sq_nonneg _⟩

theorem coordVar_coe {d : ℕ} {u w : ℝ} (huw : u ≤ w) (e : Cell d) :
    ((coordVar u w e : ℝ≥0) : ℝ) = (w - u) * ‖e‖ ^ 2 := by
  unfold coordVar
  rw [NNReal.coe_mul]
  show |w - u| * ‖e‖ ^ 2 = (w - u) * ‖e‖ ^ 2
  rw [abs_of_nonneg (sub_nonneg.2 huw)]

theorem coord_law {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} {B : ℝ → Ω → Cell d}
    (hB : IsBM P B) {u w : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) (e : Cell d) :
    P.map (fun sample => ⟪e, B w sample - B u sample⟫_ℝ) = gaussianReal 0 (coordVar u w e) :=
  hB.inc e u w hu (hu.trans huw)

theorem coord_moments {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ → Ω → Cell d} (hB : IsBM P B) {u w : ℝ} (hu : 0 ≤ u)
    (huw : u ≤ w) (e : Cell d) :
    Integrable (fun sample => ⟪e, B w sample - B u sample⟫_ℝ) P ∧
      Integrable (fun sample => ⟪e, B w sample - B u sample⟫_ℝ ^ 2) P ∧
      (∫ sample, ⟪e, B w sample - B u sample⟫_ℝ ∂P) = 0 ∧
      (∫ sample, ⟪e, B w sample - B u sample⟫_ℝ ^ 2 ∂P) = (w - u) * ‖e‖ ^ 2 := by
  have law := coord_law hB hu huw e
  have hm : Measurable (fun sample => ⟪e, B w sample - B u sample⟫_ℝ) :=
    (measurable_inner_right e).comp ((hB.meas w).sub (hB.meas u))
  obtain ⟨m1, m2⟩ := gaussianMoments P _ law
  have hI1 : Integrable (fun sample => |⟪e, B w sample - B u sample⟫_ℝ| ^ 1) P := (gaussianAbsMoment P _ law 1).1
  have hI2 : Integrable (fun sample => |⟪e, B w sample - B u sample⟫_ℝ| ^ 2) P := (gaussianAbsMoment P _ law 2).1
  refine ⟨?_, ?_, m1, ?_⟩
  · have h1 : Integrable (fun sample => ‖⟪e, B w sample - B u sample⟫_ℝ‖) P := by
      simpa [Real.norm_eq_abs] using hI1
    exact (integrable_norm_iff hm.aestronglyMeasurable).1 h1
  · simpa only [sq_abs] using hI2
  · rw [m2]
    exact coordVar_coe huw e

theorem coord_cross {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ → Ω → Cell d} (hB : IsBM P B) {u w : ℝ} (hu : 0 ≤ u)
    (huw : u ≤ w) (e e' : Cell d) :
    Integrable (fun sample => ⟪e, B w sample - B u sample⟫_ℝ * ⟪e', B w sample - B u sample⟫_ℝ) P ∧
      (∫ sample, ⟪e, B w sample - B u sample⟫_ℝ * ⟪e', B w sample - B u sample⟫_ℝ ∂P) = (w - u) * ⟪e, e'⟫_ℝ := by
  obtain ⟨_, i1, _, s1⟩ := coord_moments hB hu huw (e + e')
  obtain ⟨_, i2, _, s2⟩ := coord_moments hB hu huw (e - e')
  have pw : (fun sample => ⟪e, B w sample - B u sample⟫_ℝ * ⟪e', B w sample - B u sample⟫_ℝ) =
      fun sample => (⟪e + e', B w sample - B u sample⟫_ℝ ^ 2 - ⟪e - e', B w sample - B u sample⟫_ℝ ^ 2) / 4 := by
    funext sample
    rw [inner_add_left, inner_sub_left]
    ring
  rw [pw]
  refine ⟨(i1.sub i2).div_const 4, ?_⟩
  rw [integral_div, integral_sub i1 i2, s1, s2, norm_add_sq_real, norm_sub_sq_real]
  ring

theorem cube_moment {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ → Ω → Cell d} (hB : IsBM P B) {u w : ℝ} (hu : 0 ≤ u)
    (huw : u ≤ w) :
    Integrable (fun sample => ‖B w sample - B u sample‖ ^ 3) P ∧
      (∫ sample, ‖B w sample - B u sample‖ ^ 3 ∂P) ≤ vectorNormalMoment d 3 * Real.sqrt (w - u) ^ 3 := by
  have h := gaussianVectorMoment P (fun sample => B w sample - B u sample) ((hB.meas w).sub (hB.meas u))
    (stdBasis d) 3 (by norm_num) (fun i => coordVar u w (stdBasis d i)) (w - u)
    (fun i => coord_law hB hu huw (stdBasis d i))
    (fun i => (coordVar_coe huw (stdBasis d i)).trans_le
      (by rw [(stdBasis d).norm_eq_one i]; norm_num))
  rw [Fintype.card_fin] at h
  exact h

/-! ## 3. Independence of the past from the increment -/

theorem integral_mul_indep {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] {B : ℝ → Ω → Cell d} (hB : IsBM P B) {u w : ℝ} (hu : 0 ≤ u)
    (huw : u ≤ w) {Z W : Ω → ℝ} (hZ : Measurable[pathAlg B u] Z)
    (hW : Measurable[MeasurableSpace.comap (fun sample => B w sample - B u sample) inferInstance] W) :
    ∫ sample, Z sample * W sample ∂P = (∫ sample, Z sample ∂P) * ∫ sample, W sample ∂P := by
  have hind : IndepFun Z W P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (indep_pathAlg P hB hu huw) (measurable_iff_comap_le.1 hZ))
      (measurable_iff_comap_le.1 hW)
  have hZ' : Measurable Z := hZ.mono (pathAlg_le_ambient hB.meas u) le_rfl
  have hW' : Measurable W :=
    hW.mono (measurable_iff_comap_le.1 ((hB.meas w).sub (hB.meas u))) le_rfl
  exact hind.integral_mul hZ'.aestronglyMeasurable hW'.aestronglyMeasurable

/-! ## 4. The expansion -/

/-- `⟪e_i, B_w - B_u⟫`. -/
noncomputable def cI {Ω : Type*} {d : ℕ} (B : ℝ → Ω → Cell d) (u w : ℝ) (i : Fin d) (sample : Ω) : ℝ :=
  ⟪stdBasis d i, B w sample - B u sample⟫_ℝ

/-- `∂_i f (y)`. -/
noncomputable def aF {d : ℕ} (f : Cell d → ℝ) (i : Fin d) (y : Cell d) : ℝ :=
  fderiv ℝ f y (stdBasis d i)

/-- `∂_ij f (y)`. -/
noncomputable def hessF {d : ℕ} (f : Cell d → ℝ) (i j : Fin d) (y : Cell d) : ℝ :=
  fderiv ℝ (fderiv ℝ f) y (stdBasis d i) (stdBasis d j)

/-- The linear Taylor term, in coordinates. -/
noncomputable def L1 {Ω : Type*} {d : ℕ} (B : ℝ → Ω → Cell d) (f : Cell d → ℝ) (x : Cell d)
    (u w : ℝ) (sample : Ω) : ℝ :=
  ∑ i, cI B u w i sample * aF f i (x + B u sample)

/-- The quadratic Taylor term (twice the quadratic form), in coordinates. -/
noncomputable def L2 {Ω : Type*} {d : ℕ} (B : ℝ → Ω → Cell d) (f : Cell d → ℝ) (x : Cell d)
    (u w : ℝ) (sample : Ω) : ℝ :=
  ∑ i, ∑ j, cI B u w i sample * cI B u w j sample * hessF f i j (x + B u sample)

/-- The Taylor remainder. -/
noncomputable def Rm {Ω : Type*} {d : ℕ} (B : ℝ → Ω → Cell d) (f : Cell d → ℝ) (x : Cell d)
    (u w : ℝ) (sample : Ω) : ℝ :=
  f (x + B w sample) - (f (x + B u sample) + L1 B f x u w sample + L2 B f x u w sample / 2)

theorem norm_Rm_le {Ω : Type*} {d : ℕ} {f : Cell d → ℝ} (hf : ContDiff ℝ ∞ f) {K : ℝ}
    (hK3 : ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ K) (B : ℝ → Ω → Cell d) (x : Cell d)
    (u w : ℝ) (sample : Ω) : ‖Rm B f x u w sample‖ ≤ K * ‖B w sample - B u sample‖ ^ 3 / 6 := by
  have h := taylor_step hf hK3 (x + B u sample) (B w sample - B u sample)
  have e1 : x + B u sample + (B w sample - B u sample) = x + B w sample := by abel
  rw [e1] at h
  have e2 : L1 B f x u w sample = fderiv ℝ f (x + B u sample) (B w sample - B u sample) :=
    (lin_expand (fderiv ℝ f (x + B u sample)) (B w sample - B u sample)).symm
  have e3 : L2 B f x u w sample =
      fderiv ℝ (fderiv ℝ f) (x + B u sample) (B w sample - B u sample) (B w sample - B u sample) :=
    (bilin_expand (fderiv ℝ (fderiv ℝ f) (x + B u sample)) (B w sample - B u sample)).symm
  unfold Rm
  rw [e2, e3, Real.norm_eq_abs]
  exact h

theorem indS_mul_le {Ω : Type*} {d : ℕ} (B : ℝ → Ω → Cell d) (x : Cell d) (a b u : ℝ) (sample : Ω)
    {c K : ℝ} (hc : ‖c‖ ≤ K) : ‖indS B x a b u sample * c‖ ≤ K := by
  rw [norm_mul]
  have h1 : ‖indS B x a b u sample‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (indS_nonneg B x a b u sample)]
    exact indS_le_one B x a b u sample
  calc ‖indS B x a b u sample‖ * ‖c‖ ≤ 1 * K := mul_le_mul h1 hc (norm_nonneg _) zero_le_one
    _ = K := one_mul K

/-! ## 5. The step bound -/

theorem step_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] {B : ℝ → Ω → Cell d} (hB : IsBM P B) {f : Cell d → ℝ}
    (hf : ContDiff ℝ ∞ f) {K : ℝ} (hK0 : ∀ z, ‖f z‖ ≤ K) (hK1 : ∀ z, ‖fderiv ℝ f z‖ ≤ K)
    (hK2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K)
    (hK3 : ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ K) {x : Cell d} {a b : ℝ}
    (hlap : ∀ y : Cell d, a < ‖y‖ → ‖y‖ < b → lapl f y = 0) {u w : ℝ} (hu : 0 ≤ u)
    (huw : u ≤ w) :
    |∫ sample, indS B x a b u sample * (f (x + B w sample) - f (x + B u sample)) ∂P| ≤
      K / 6 * (vectorNormalMoment d 3 * Real.sqrt (w - u) ^ 3) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hK0 0)
  obtain ⟨_, c1⟩ := contDiff_infty_iff_fderiv.1 hf
  obtain ⟨_, c2⟩ := contDiff_infty_iff_fderiv.1 c1
  have cf : Continuous f := hf.continuous
  have ca : ∀ i, Continuous (aF f i) := fun i => c1.continuous.clm_apply continuous_const
  have ch : ∀ i j, Continuous (hessF f i j) := fun i j =>
    (c2.continuous.clm_apply continuous_const).clm_apply continuous_const
  -- bounds on the coefficients
  have ha_bound : ∀ i y, ‖aF f i y‖ ≤ K := fun i y => by
    unfold aF
    calc ‖fderiv ℝ f y (stdBasis d i)‖ ≤ ‖fderiv ℝ f y‖ * ‖stdBasis d i‖ :=
          (fderiv ℝ f y).le_opNorm _
      _ = ‖fderiv ℝ f y‖ := by rw [(stdBasis d).norm_eq_one i, mul_one]
      _ ≤ K := hK1 y
  have hh_bound : ∀ i j y, ‖hessF f i j y‖ ≤ K := fun i j y => by
    unfold hessF
    calc ‖fderiv ℝ (fderiv ℝ f) y (stdBasis d i) (stdBasis d j)‖
        ≤ ‖fderiv ℝ (fderiv ℝ f) y (stdBasis d i)‖ * ‖stdBasis d j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) y‖ * ‖stdBasis d i‖) * ‖stdBasis d j‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ f) y‖ := by
          rw [(stdBasis d).norm_eq_one i, (stdBasis d).norm_eq_one j, mul_one, mul_one]
      _ ≤ K := hK2 y
  have hii : ∀ i : Fin d, ⟪stdBasis d i, stdBasis d i⟫_ℝ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, (stdBasis d).norm_eq_one i]
    norm_num
  have hij : ∀ i j : Fin d, i ≠ j → ⟪stdBasis d i, stdBasis d j⟫_ℝ = 0 := fun i j h =>
    (stdBasis d).orthonormal.inner_eq_zero h
  -- measurability
  have hYm : Measurable[pathAlg B u] (fun sample => x + B u sample) :=
    measurable_const.add (measurable_pathAlg_self B u)
  have hGm : Measurable[pathAlg B u] (indS B x a b u) :=
    measurable_indS (measurableSet_survive B x a b hB.cts hu)
  have hZm : ∀ i, Measurable[pathAlg B u] (fun sample => indS B x a b u sample * aF f i (x + B u sample)) :=
    fun i => hGm.mul ((ca i).measurable.comp hYm)
  have hZZm : ∀ i j, Measurable[pathAlg B u]
      (fun sample => indS B x a b u sample * hessF f i j (x + B u sample)) :=
    fun i j => hGm.mul ((ch i j).measurable.comp hYm)
  have hcm : ∀ i, Measurable[MeasurableSpace.comap (fun sample => B w sample - B u sample) inferInstance]
      (cI B u w i) :=
    fun i => (measurable_inner_right (stdBasis d i)).comp (comap_measurable _)
  have hcc : ∀ i j, Measurable[MeasurableSpace.comap (fun sample => B w sample - B u sample) inferInstance]
      (fun sample => cI B u w i sample * cI B u w j sample) :=
    fun i j => (hcm i).mul (hcm j)
  have hZm' : ∀ i, Measurable (fun sample => indS B x a b u sample * aF f i (x + B u sample)) :=
    fun i => (hZm i).mono (pathAlg_le_ambient hB.meas u) le_rfl
  have hZZm' : ∀ i j, Measurable (fun sample => indS B x a b u sample * hessF f i j (x + B u sample)) :=
    fun i j => (hZZm i j).mono (pathAlg_le_ambient hB.meas u) le_rfl
  have hGm' : Measurable (indS B x a b u) := hGm.mono (pathAlg_le_ambient hB.meas u) le_rfl
  -- Gaussian moment facts in `cI` form
  have ic : ∀ i, Integrable (cI B u w i) P := fun i =>
    (coord_moments hB hu huw (stdBasis d i)).1
  have m1 : ∀ i, ∫ sample, cI B u w i sample ∂P = 0 := fun i =>
    (coord_moments hB hu huw (stdBasis d i)).2.2.1
  have icc : ∀ i j, Integrable (fun sample => cI B u w i sample * cI B u w j sample) P := fun i j =>
    (coord_cross hB hu huw (stdBasis d i) (stdBasis d j)).1
  have mc : ∀ i j, ∫ sample, cI B u w i sample * cI B u w j sample ∂P = (w - u) * ⟪stdBasis d i, stdBasis d j⟫_ℝ :=
    fun i j => (coord_cross hB hu huw (stdBasis d i) (stdBasis d j)).2
  obtain ⟨icube, mcube⟩ := cube_moment hB hu huw
  -- integrability of the products
  have hint1 : ∀ i, Integrable
      (fun sample => indS B x a b u sample * aF f i (x + B u sample) * cI B u w i sample) P := fun i =>
    Integrable.bdd_mul (ic i) (hZm' i).aestronglyMeasurable
      ⟨K, fun sample => indS_mul_le B x a b u sample (ha_bound i _)⟩
  have hint2 : ∀ i j, Integrable
      (fun sample => indS B x a b u sample * hessF f i j (x + B u sample) * (cI B u w i sample * cI B u w j sample)) P :=
    fun i j => Integrable.bdd_mul (icc i j) (hZZm' i j).aestronglyMeasurable
      ⟨K, fun sample => indS_mul_le B x a b u sample (hh_bound i j _)⟩
  have hZZint : ∀ i, Integrable (fun sample => indS B x a b u sample * hessF f i i (x + B u sample)) P := fun i =>
    integrable_of_bdd (hZZm' i i).aestronglyMeasurable
      (fun sample => indS_mul_le B x a b u sample (hh_bound i i _))
  -- first order term
  have pw1 : (fun sample => indS B x a b u sample * L1 B f x u w sample) =
      fun sample => ∑ i, indS B x a b u sample * aF f i (x + B u sample) * cI B u w i sample := by
    funext sample
    unfold L1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have iGL1 : Integrable (fun sample => indS B x a b u sample * L1 B f x u w sample) P := by
    rw [pw1]
    exact integrable_finset_sum _ (fun i _ => hint1 i)
  have E1 : ∫ sample, indS B x a b u sample * L1 B f x u w sample ∂P = 0 := by
    rw [pw1, integral_finset_sum _ (fun i _ => hint1 i)]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [integral_mul_indep P hB hu huw (hZm i) (hcm i), m1 i, mul_zero]
  -- second order term
  have pw2 : (fun sample => indS B x a b u sample * L2 B f x u w sample) =
      fun sample => ∑ i, ∑ j,
        indS B x a b u sample * hessF f i j (x + B u sample) * (cI B u w i sample * cI B u w j sample) := by
    funext sample
    unfold L2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hinner_int : ∀ i, Integrable (fun sample => ∑ j,
      indS B x a b u sample * hessF f i j (x + B u sample) * (cI B u w i sample * cI B u w j sample)) P :=
    fun i => integrable_finset_sum _ (fun j _ => hint2 i j)
  have iGL2 : Integrable (fun sample => indS B x a b u sample * L2 B f x u w sample) P := by
    rw [pw2]
    exact integrable_finset_sum _ (fun i _ => hinner_int i)
  have step : ∀ i, ∫ sample, ∑ j,
      indS B x a b u sample * hessF f i j (x + B u sample) * (cI B u w i sample * cI B u w j sample) ∂P =
        (w - u) * ∫ sample, indS B x a b u sample * hessF f i i (x + B u sample) ∂P := by
    intro i
    rw [integral_finset_sum _ (fun j _ => hint2 i j)]
    refine (Finset.sum_eq_single i (fun j _ hji => ?_)
      (fun h => absurd (Finset.mem_univ i) h)).trans ?_
    · rw [integral_mul_indep P hB hu huw (hZZm i j) (hcc i j), mc i j, hij i j hji.symm]
      ring
    · rw [integral_mul_indep P hB hu huw (hZZm i i) (hcc i i), mc i i, hii i]
      ring
  have hz : (fun sample => ∑ i, indS B x a b u sample * hessF f i i (x + B u sample)) = fun _ => (0 : ℝ) := by
    funext sample
    have e : ∑ i, indS B x a b u sample * hessF f i i (x + B u sample) =
        indS B x a b u sample * lapl f (x + B u sample) := by
      simp only [hessF, lapl, Finset.mul_sum]
    rw [e]
    by_cases h : sample ∈ survive B x a b u
    · have hin := survive_inside h hu
      rw [hlap _ hin.1 hin.2, mul_zero]
    · rw [indS_of_not_mem h, zero_mul]
  have E2 : ∫ sample, indS B x a b u sample * L2 B f x u w sample ∂P = 0 := by
    rw [pw2, integral_finset_sum _ (fun i _ => hinner_int i),
      Finset.sum_congr rfl (fun i _ => step i), ← Finset.mul_sum,
      ← integral_finset_sum _ (fun i _ => hZZint i), hz]
    simp
  -- the identity and the remainder
  have D_meas : Measurable (fun sample => indS B x a b u sample * (f (x + B w sample) - f (x + B u sample))) :=
    hGm'.mul ((cf.measurable.comp (measurable_const.add (hB.meas w))).sub
      (cf.measurable.comp (measurable_const.add (hB.meas u))))
  have iD : Integrable (fun sample => indS B x a b u sample * (f (x + B w sample) - f (x + B u sample))) P :=
    integrable_of_bdd D_meas.aestronglyMeasurable (C := K + K) (fun sample =>
      indS_mul_le B x a b u sample ((norm_sub_le _ _).trans (add_le_add (hK0 _) (hK0 _))))
  have iQ : Integrable (fun sample => indS B x a b u sample * L1 B f x u w sample +
      1 / 2 * (indS B x a b u sample * L2 B f x u w sample)) P := iGL1.add (iGL2.const_mul _)
  have iGR : Integrable (fun sample => indS B x a b u sample * Rm B f x u w sample) P := by
    have e : (fun sample => indS B x a b u sample * Rm B f x u w sample) = fun sample =>
        indS B x a b u sample * (f (x + B w sample) - f (x + B u sample)) -
          (indS B x a b u sample * L1 B f x u w sample + 1 / 2 * (indS B x a b u sample * L2 B f x u w sample)) := by
      funext sample
      unfold Rm
      ring
    rw [e]
    exact iD.sub iQ
  have hQ : ∫ sample, (indS B x a b u sample * L1 B f x u w sample +
      1 / 2 * (indS B x a b u sample * L2 B f x u w sample)) ∂P = 0 := by
    rw [integral_add iGL1 (iGL2.const_mul _), integral_const_mul, E1, E2]
    ring
  have hmain : ∫ sample, indS B x a b u sample * (f (x + B w sample) - f (x + B u sample)) ∂P =
      ∫ sample, indS B x a b u sample * Rm B f x u w sample ∂P := by
    have e : (fun sample => indS B x a b u sample * (f (x + B w sample) - f (x + B u sample))) = fun sample =>
        (indS B x a b u sample * L1 B f x u w sample +
          1 / 2 * (indS B x a b u sample * L2 B f x u w sample)) + indS B x a b u sample * Rm B f x u w sample := by
      funext sample
      unfold Rm
      ring
    rw [e, integral_add iQ iGR, hQ, zero_add]
  have hbound : ∀ sample, ‖indS B x a b u sample * Rm B f x u w sample‖ ≤ K / 6 * ‖B w sample - B u sample‖ ^ 3 := by
    intro sample
    have h1 := indS_mul_le B x a b u sample (norm_Rm_le hf hK3 B x u w sample)
    calc ‖indS B x a b u sample * Rm B f x u w sample‖ ≤ K * ‖B w sample - B u sample‖ ^ 3 / 6 := h1
      _ = K / 6 * ‖B w sample - B u sample‖ ^ 3 := by ring
  rw [hmain]
  calc |∫ sample, indS B x a b u sample * Rm B f x u w sample ∂P|
      = ‖∫ sample, indS B x a b u sample * Rm B f x u w sample ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ sample, ‖indS B x a b u sample * Rm B f x u w sample‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ sample, K / 6 * ‖B w sample - B u sample‖ ^ 3 ∂P :=
        integral_mono iGR.norm (icube.const_mul _) hbound
    _ = K / 6 * ∫ sample, ‖B w sample - B u sample‖ ^ 3 ∂P := integral_const_mul _ _
    _ ≤ K / 6 * (vectorNormalMoment d 3 * Real.sqrt (w - u) ^ 3) :=
        mul_le_mul_of_nonneg_left mcube (by positivity)

#print axioms lin_expand
#print axioms bilin_expand
#print axioms coord_cross
#print axioms cube_moment
#print axioms integral_mul_indep
#print axioms norm_Rm_le
#print axioms step_bound

end ORRW.Theorem11.Coupling
