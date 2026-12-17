import VaryingPathCouplings
import SpliceCovarianceLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal Topology Matrix InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ORRW.BrownianPathLaw ORRW.BrownianCovarianceContinuity ORRW.ClippedJumpClock
open ORRW.FreshLatticeSymmetry.NN Levy
variable {d : ℕ}
local instance (H : ℝ) : MeasurableSpace C(Interval H, Eu d) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Eu d) := ⟨rfl⟩
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

def coordsPath (H : ℝ) (p : C(Interval H, Eu d)) : C(Interval H, Fin d → ℝ) :=
  (⟨WithLp.equiv 2 _,PiLp.continuous_equiv 2 _⟩ : C(Eu d, Fin d → ℝ)).comp p

theorem continuous_coordsPath (H : ℝ) : Continuous (coordsPath (d := d) H) :=
  ContinuousMap.continuous_postcomp _

noncomputable def restrictProcess {Ω : Type*} (H : ℝ) (X : ℝ → Ω → Eu d)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) : C(Interval H, Eu d) :=
  ⟨_,(hc ω).comp continuous_subtype_val⟩

theorem measurable_restrictProcess {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} (hH : 0<H)
    (X : ℝ → Ω → Eu d) (hc : ∀ ω, Continuous (fun t => X t ω)) (hm : ∀ t, Measurable (X t)) :
    Measurable (restrictProcess H X hc) := by
  apply Eq.mp (congrArg (fun m => @Measurable _ _ _ m (restrictProcess H X hc)) (borel_eq_Cyl (d := d) hH).symm)
  apply measurable_generateFrom
  rintro _ ⟨n,S,hS,rfl⟩
  exact (measurable_pi_iff.2 fun k : Fin (2^n+1) => hm (clampT hH (↑k.val*H/(2^n:ℕ)))) hS

private noncomputable def act (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) : Eu d :=
  (WithLp.equiv 2 _).symm (A *ᵥ z)

private theorem act_cont (A : Matrix (Fin d) (Fin d) ℝ) : Continuous (act A) :=
  (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun i =>
    continuous_finset_sum Finset.univ fun k _ => (continuous_const (y := A i k)).mul (continuous_apply k))

private noncomputable def levyVector (t : ℝ) (ω : Om d) (j : Fin d) := bm (row ω j) t

private theorem act_sub (A : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    act A (x-y) = act A x-act A y := congrArg (WithLp.equiv 2 _).symm (Matrix.mulVec_sub A x y)

private theorem act_indep (A : Matrix (Fin d) (Fin d) ℝ) :
    IndependentIncrements (Pm d) (fun t ω => act A (levyVector t ω)) := by
  intro N t ho hz
  simpa only [Function.comp_apply,← act_sub] using
    (indep_incr_vec (K := d) id Function.injective_id N t ho hz).comp (fun _ => act A) (fun _ => (act_cont A).measurable)

private theorem act_gauss (A : Matrix (Fin d) (Fin d) ℝ) (u : Eu d) {s t : ℝ} (hs : 0≤s) (hst : s≤t) :
    (Pm d).map (fun ω => ⟪act A (levyVector t ω)-act A (levyVector s ω),u⟫_ℝ) =
    gaussianReal 0 (Real.toNNReal ((t-s)*matrixForm (A*Aᵀ) u)) := by
  let c := (fun i => u i) ᵥ* A
  let f := fun z : Fin d → ℝ => c ⬝ᵥ z
  have mf : Measurable f := Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
  have inner_eq (z : Fin d → ℝ) : ⟪act A z,u⟫_ℝ = f z := by
    change (∑ j, u j * (A *ᵥ z) j) = _
    exact Matrix.dotProduct_mulVec _ _ _
  have hinc : Measurable (fun ω : Om d => levyVector t ω - levyVector s ω) :=
    measurable_pi_iff.2 fun j => (measurable_bm_row j t).sub (measurable_bm_row j s)
  have hv : ∑ j, (c j)^2 = matrixForm (A*Aᵀ) u := by
    unfold matrixForm
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.vecMul_transpose]
    simp only [Matrix.transpose_transpose,dotProduct,pow_two,c]
  simp_rw [← act_sub,inner_eq]
  rw [show (fun ω : Om d => f (levyVector t ω-levyVector s ω)) = f ∘ (fun ω => levyVector t ω-levyVector s ω) from rfl,
    ← Measure.map_map mf hinc,show (Pm d).map (fun ω => levyVector t ω - levyVector s ω) = _ from
      law_two_time (K := d) id Function.injective_id hs (hs.trans hst),
    Measure.map_map (f := fun w : Fin d → ℝ => Real.sqrt |t-s| • w) mf ((measurable_const (a := Real.sqrt |t-s|)).smul (measurable_id (α := Fin d → ℝ)))]
  have he : f ∘ (fun z : Fin d → ℝ => Real.sqrt |t-s| • z) = (fun y : ℝ => Real.sqrt |t-s| * y) ∘ f := by
    funext z
    exact dotProduct_smul _ _ _
  rw [he,← Measure.map_map (g := fun y : ℝ => Real.sqrt |t-s| * y) (measurable_const.mul measurable_id) mf]
  rw [show (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map f = _ from gaussianLinearForm c,
    gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.eq
  have nn := Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (c j))
  rw [← hv,Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr hst) nn)]
  simp [abs_of_nonneg (sub_nonneg.mpr hst), Real.sq_sqrt (sub_nonneg.mpr hst)]

private theorem grid_process {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : ℝ} (hH : 0<H) (X : ℝ → Ω → Eu d) (hc : ∀ ω, Continuous (fun t => X t ω))
    (hm : ∀ t, Measurable (X t)) (hz : ∀ ω, X 0 ω = 0) (hi : IndependentIncrements P X) (N : ℕ) :
    (P.map (restrictProcess H X hc)).map (gridVec hH N) =
      (Measure.pi (fun j : Fin N => P.map (fun ω => X (unifT H N (j.val+1)) ω-X (unifT H N j.val) ω))).map (partialSums N) := by
  let t := unifT H N
  let v := fun (j : Fin N) ω => X (t (j.val+1)) ω - X (t j.val) ω
  have mv (j : Fin N) : Measurable (v j) := (hm _).sub (hm _)
  have ind := hi N t (unifT_mono hH N) (by simp [t,unifT_zero])
  have joint := (iIndepFun_iff_map_fun_eq_pi_map (fun j => (mv j).aemeasurable)).1 ind
  rw [Measure.map_map (measurable_gridVec hH _) (measurable_restrictProcess hH X hc hm), ← joint,
    Measure.map_map (measurable_partialSums N) (measurable_pi_iff.2 mv)]
  congr 1
  funext ω k
  have tk : (k.val:ℝ)*H/N = t k.val := by simp [t,unifT,Nat.min_eq_left (Nat.le_of_lt_succ k.isLt)]
  change X (clampT hH (↑k.val*H/N)) ω = ∑ j ∈ Finset.range k.val, _
  rw [tk,coe_clampT hH (by simpa [t,unifT_zero] using (unifT_mono hH N) (Nat.zero_le k.val)) (unifT_le hH N _)]
  have tel := Finset.sum_range_sub (fun j => X (t j) ω) k.val
  rw [show t 0=0 from unifT_zero N,hz,sub_zero] at tel
  refine tel.symm.trans (Finset.sum_congr rfl fun j hj => ?_)
  simp only [dif_pos (show j<N by have := Finset.mem_range.mp hj; omega)]

/-- Independent increments and their one-dimensional Gaussian projections
identify the full continuous-path marginal on a compact interval. -/
theorem processLaw_eq_jumpBrownianLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H : ℝ} (hH : 0<H) (X : ℝ → Ω → Eu d)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (hm : ∀ t, Measurable (X t))
    (hz : ∀ ω, X 0 ω=0) (hi : IndependentIncrements P X)
    (Q : Matrix (Fin d) (Fin d) ℝ) (psd : Q.PosSemidef)
    (hg : ∀ u (s t : ℝ), 0≤s → s≤t → P.map (fun ω => ⟪X t ω-X s ω,u⟫_ℝ) =
      gaussianReal 0 (Real.toNNReal ((t-s)*matrixForm Q u))) :
    P.map (coordsPath H ∘ restrictProcess H X hc) = (jumpBrownianLaw H hH Q : Measure _) := by
  let A := rt Q
  let Y := fun t (ω : Om d) => act A (levyVector t ω)
  have yc (ω) : Continuous (fun t => Y t ω) :=
    (act_cont A).comp (continuous_pi fun j => bm_cont (row ω j))
  have ym t : Measurable (Y t) :=
    (act_cont A).measurable.comp (measurable_pi_iff.2 fun j => measurable_bm_row j _)
  have yz (ω) : Y 0 ω=0 := by ext j; simp [Y,act,levyVector,Matrix.mulVec,dotProduct,bm_zero]
  have sq : A*Aᵀ=Q := by
    have sym : Aᵀ=A := by simpa [A,rt_of_psd psd,Matrix.conjTranspose] using psd.posSemidef_sqrt.isHermitian.eq
    rw [sym,show A=psd.sqrt from rt_of_psd psd,psd.sqrt_mul_self]
  have law : P.map (restrictProcess H X hc) = (Pm d).map (restrictProcess H Y yc) := by
    haveI := isProbabilityMeasure_map (measurable_restrictProcess hH X hc hm).aemeasurable (μ := P)
    haveI := isProbabilityMeasure_map (measurable_restrictProcess hH Y yc ym).aemeasurable (μ := Pm d)
    apply ext_of_gridLaws hH
    intro n
    rw [grid_process P hH X hc hm hz hi, grid_process (Pm d) hH Y yc ym yz (act_indep A)]
    congr 2
    funext j
    let t := unifT H (2^n)
    let s := t j.val
    let e := t (j.val+1)
    have hs : 0≤s := by simpa [s,t,unifT_zero] using (unifT_mono hH (2^n)) (Nat.zero_le j.val)
    have he : s≤e := unifT_mono hH _ (Nat.le_succ j.val)
    have mx := (hm e).sub (hm s)
    have my := (ym e).sub (ym s)
    haveI := isProbabilityMeasure_map mx.aemeasurable (μ := P)
    haveI := isProbabilityMeasure_map my.aemeasurable (μ := Pm d)
    apply measure_ext_of_inner_marginals
    intro u
    have mf : Measurable (fun z : Eu d => ⟪z,u⟫_ℝ) := (continuous_id.inner continuous_const).measurable
    rw [Measure.map_map mf mx,Measure.map_map mf my]
    exact (hg u s e hs he).trans (sq ▸ act_gauss A u hs he).symm
  rw [← Measure.map_map (continuous_coordsPath H).measurable (measurable_restrictProcess hH X hc hm),law,
    Measure.map_map (continuous_coordsPath H).measurable (measurable_restrictProcess hH Y yc ym)]
  rfl

/-- Brownian scaling on the actual coupling, on a compact interval. -/
theorem scaledProcessLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {H : ℝ} (hH : 0<H) (n : ℕ) (hn : 0<n) (B : ℝ → Ω → Eu d)
    (hc : ∀ ω, Continuous (fun t => B t ω)) (hm : ∀ t, Measurable (B t))
    (hz : ∀ ω, B 0 ω=0) (hi : IndependentIncrements P B) (v : Eu d → ℝ≥0)
    (hg : ∀ u (s t : ℝ), 0≤s → 0≤t → P.map (fun ω => ⟪u,B t ω-B s ω⟫_ℝ) =
      gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*v u)) (Q : Matrix (Fin d) (Fin d) ℝ)
    (psd : Q.PosSemidef) (hv : ∀ u, matrixForm Q u = (v u : ℝ)) :
    let X := fun t ω => scale n • B ((n:ℝ)*t) ω
    let xc := fun ω => continuous_const.smul ((hc ω).comp (continuous_const.mul continuous_id))
    P.map (coordsPath H ∘ restrictProcess H X xc) = (jumpBrownianLaw H hH Q : Measure _) := by
  intro X xc
  have np : (0:ℝ)<n := Nat.cast_pos.2 hn
  apply processLaw_eq_jumpBrownianLaw P hH X xc (fun t => measurable_const.smul (hm _))
    (fun ω => by simp [X,hz]) _ Q psd
  · intro u s t hs ht
    have mf : Continuous (fun y : ℝ => scale n*y) := continuous_const.mul continuous_id
    have mproj : Continuous (fun x : Eu d => ⟪u,x⟫_ℝ) := (continuous_const (y := u)).inner continuous_id
    have hid : (fun ω => ⟪X t ω-X s ω,u⟫_ℝ) = (fun y : ℝ => scale n*y) ∘
        (fun ω => ⟪u,B ((n:ℝ)*t) ω-B ((n:ℝ)*s) ω⟫_ℝ) := by
      funext ω
      simp only [X,← smul_sub,real_inner_smul_left,Function.comp_apply,real_inner_comm u, real_inner_smul_right]
    have mg : Measurable (fun ω => ⟪u,B ((n:ℝ)*t) ω-B ((n:ℝ)*s) ω⟫_ℝ) := mproj.measurable.comp ((hm _).sub (hm _))
    rw [hid,← Measure.map_map mf.measurable mg,
      hg _ _ _ (mul_nonneg np.le hs) (mul_nonneg np.le (hs.trans ht)),gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.eq
    rw [hv,Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr ht) (v u).coe_nonneg)]
    simp only [NNReal.coe_mul, NNReal.coe_mk, ← mul_sub,abs_of_nonneg (mul_nonneg np.le (sub_nonneg.mpr ht)),scale]
    rw [inv_pow,Real.sq_sqrt np.le]
    field_simp; ring
  · intro k t mono h0
    have h := (hi k (fun j => (n:ℝ)*t j) (fun _ _ h => mul_le_mul_of_nonneg_left (mono h) np.le)
      (mul_nonneg np.le h0)).comp (fun _ x => scale n • x)
        (fun _ => measurable_const.smul measurable_id)
    simpa only [X,← smul_sub,Function.comp_apply] using h

end ORRW.Theorem11.Coupling
