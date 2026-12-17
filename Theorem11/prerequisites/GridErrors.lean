import PathCoupling

/-! # Splice, centering and partial-sum errors on the actual grid -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

/-- Truncate and recenter before applying Bernstein. The polynomial term
pays for every truncation and the deterministic allowance pays for its bias. -/
theorem independentPrefixTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ) (X : Fin k → Ω → ℝ) (ind : iIndepFun X P) (mx : ∀ i, Measurable (X i))
    (integr : ∀ i, Integrable (X i) P) (mean : ∀ i, (∫ z, X i z ∂P)=0)
    (T H V u : ℝ) (tp : 0<T) (vp : 0<V) (up : 0<u)
    (second : ∀ i, Integrable (fun z => (X i z)^2) P)
    (secondBound : ∀ i, (∫ z, (X i z)^2 ∂P) ≤ V)
    (high : ∀ i, Integrable (fun z => |X i z|^300) P)
    (highBound : ∀ i, (∫ z, |X i z|^300 ∂P) ≤ H) (hk : 0<k)
    (cuts : Fin (k+1) → Finset (Fin k)) :
    P.real (⋃ j, {z | u+(k:ℝ)*(H/T^299) < |∑ i ∈ cuts j, X i z|}) ≤
      k*(H/T^300)+((k+1:ℕ):ℝ)*(2*Real.exp (-u^2/(4*((k:ℝ)*V+2*T*u)))) := by
  classical
  let clip (x : ℝ) := if |x| ≤ T then x else 0
  have mc : Measurable clip := Measurable.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id measurable_const
  have cb (x : ℝ) : |clip x| ≤ T := by dsimp [clip];split <;> simp_all [tp.le]
  have sq (x : ℝ) : (clip x)^2 ≤ x^2 := by dsimp [clip];split <;> simp [sq_nonneg]
  let Y i z := clip (X i z)
  let μ i := ∫ z, Y i z ∂P
  let Z i z := Y i z-μ i
  have my i : Measurable (Y i) := mc.comp (mx i)
  have mz i : Measurable (Z i) := (my i).sub_const _
  have iy i : Integrable (Y i) P := (integrable_const T).mono' (my i).aestronglyMeasurable (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using cb (X i z)))
  have i2 i : Integrable (fun z => (Y i z)^2) P := (second i).mono' ((my i).pow_const 2).aestronglyMeasurable
    (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Y i z))] using sq (X i z)))
  have meanBound i : |μ i| ≤ T := by
    have v := (norm_integral_le_integral_norm (μ:=P) (Y i)).trans (integral_mono (iy i).norm (integrable_const T)
      (fun z => by simpa only [Real.norm_eq_abs] using cb (X i z)))
    simpa only [μ,Real.norm_eq_abs,integral_const,measureReal_univ_eq_one,one_smul] using v
  have bias i : |μ i| ≤ H/T^299 := by
    let S := {z | |X i z| ≤ T}
    have ms : MeasurableSet S := measurableSet_le (mx i).abs measurable_const
    have id : Y i=S.indicator (X i) := by funext z; by_cases h : |X i z| ≤ T <;> simp [Y,clip,S,h]
    have v := truncationBias (X i) T tp (mx i) (integr i) (high i) (mean i)
    change |∫ z, Y i z ∂P| ≤ _
    rw [id,integral_indicator ms]
    exact v.trans (div_le_div_of_nonneg_right (highBound i) (pow_pos tp _).le)
  have iz : iIndepFun Z P := ind.comp (fun i x => clip x-μ i) (fun i => mc.sub_const _)
  have cent i : (∫ z, Z i z ∂P)=0 := by simp [Z,μ,integral_sub (iy i) (integrable_const _)]
  have vz i : (∫ z, (Z i z)^2 ∂P) ≤ V := by
    have eqv : (∫ z, (Z i z)^2 ∂P)=(∫ z, (Y i z)^2 ∂P)-(μ i)^2 := by
      have v := variance_def' ((memLp_two_iff_integrable_sq (my i).aestronglyMeasurable).2 (i2 i))
      rw [variance_eq_integral (my i).aemeasurable] at v
      exact v
    rw [eqv]
    exact (sub_le_self _ (sq_nonneg _)).trans ((integral_mono (i2 i) (second i) (fun z => sq (X i z))).trans (secondBound i))
  have cbZ i z : |Z i z| ≤ 2*T := (abs_sub ..).trans (by linarith only [cb (X i z),meanBound i])
  have cbound (j : Fin (k+1)) : ((cuts j).card:ℝ) ≤ k := by exact_mod_cast (Finset.card_le_univ (cuts j)).trans_eq (Fintype.card_fin k)
  have vb (j : Fin (k+1)) : (∑ i ∈ cuts j, ∫ z, (Z i z)^2 ∂P) ≤ (k:ℝ)*V :=
    (Finset.sum_le_sum (s:=cuts j) (fun i _ => vz i)).trans (by simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (cbound j) vp.le)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  let t := u/(2*((k:ℝ)*V+2*T*u))
  have pars := bernsteinParameter u (2*T) ((k:ℝ)*V) up (by positivity) (mul_pos kp vp)
  have bern := bernsteinGridMaximum Z iz mz cuts (2*T) ((k:ℝ)*V) u t pars.1 pars.2.1 cbZ cent vb
  have poly := groupOscillationTail P X mx T H tp high highBound
  have inc : (⋃ j, {z | u+(k:ℝ)*(H/T^299) < |∑ i ∈ cuts j, X i z|}) ⊆
      (⋃ i, {z | T ≤ |X i z|}) ∪ (⋃ j, {z | u ≤ |∑ i ∈ cuts j, Z i z|}) := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨j,hj⟩
    by_cases big : z ∈ ⋃ i, {z | T ≤ |X i z|}
    · exact Or.inl big
    apply Or.inr
    apply Set.mem_iUnion_of_mem j
    have id (i) : X i z=Z i z+μ i := by
      have low : |X i z| < T := lt_of_not_ge (fun h => big (Set.mem_iUnion_of_mem i h))
      simp [Z,Y,clip,low.le]
    have hpos : 0 ≤ H/T^299 := (abs_nonneg _).trans (bias (⟨0,hk⟩ : Fin k))
    have d : |∑ i ∈ cuts j, μ i| ≤ (k:ℝ)*(H/T^299) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (s:=cuts j) (fun i _ => bias i)).trans ?_)
      simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (cbound j) hpos
    change u+(k:ℝ)*(H/T^299) < |∑ i ∈ cuts j, X i z| at hj
    simp_rw [id,Finset.sum_add_distrib] at hj
    exact (show u ≤ |∑ i ∈ cuts j, Z i z| by linarith only [hj,d,abs_add_le (∑ i ∈ cuts j,Z i z) (∑ i ∈ cuts j,μ i)])
  refine (measureReal_mono (μ:=P) inc).trans ((measureReal_union_le ..).trans (add_le_add (by simpa only [Fintype.card_fin] using poly) ?_))
  simp only [Fintype.card_fin] at bern
  exact bern.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr pars.2.2) (by norm_num)) (Nat.cast_nonneg _))

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

theorem testLaw {A B E U : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace U]
    {P : Measure A} {Q : Measure B} {f : A → E} {g : B → E} (mf : Measurable f) (mg : Measurable g)
    (eqn : P.map f=Q.map g) (h : E → U) (mh : Measurable h) : IdentDistrib (fun z => h (f z)) (fun z => h (g z)) P Q :=
  (show IdentDistrib f g P Q from ⟨mf.aemeasurable,mg.aemeasurable,eqn⟩).comp mh

theorem groupMean {d : ℕ} {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure A) [IsProbabilityMeasure P] (X : A → Cell d) (k : ℕ) (u : Cell d)
    (mean : (∫ w, ⟪u,X w⟫_ℝ ∂P)=0) : (∫ w, ⟪u,groupValue X k w⟫_ℝ ∂iid P k)=0 := by
  simp only [groupValue,real_inner_smul_right,total,inner_sum,integral_const_mul,integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have e (i : Fin k) : (∫ w : Fin k → A, ⟪u,X (w i)⟫_ℝ ∂iid P k)=0 := by
    let mp := coordinateLaw P i
    have v := integral_map (μ:=iid P k) mp.measurable.aemeasurable (f:=fun z => ⟪u,X z⟫_ℝ) (measurable_of_countable _).aestronglyMeasurable
    rw [mp.map_eq,mean] at v;exact v.symm
  simp only [e,Finset.sum_const_zero,mul_zero]

noncomputable def errorIn {d : ℕ} (u : Cell d) (z : Cell d × Cell d) := ⟪u,z.1-z.2⟫_ℝ

theorem smallPower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ) (mf : Measurable f) (j : ℕ) (hj : j ≤ 300) (hi : Integrable (fun z => |f z|^300) P) :
    Integrable (fun z => (f z)^j) P := by
  apply ((integrable_const (1:ℝ)).add hi).mono' (mf.pow_const j).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_pow]
  change |f z| ^ j ≤ 1+|f z|^300
  rcases le_total |f z| 1 with a|a
  · have := pow_le_pow_left₀ (abs_nonneg _) a j
    simp only [one_pow] at this
    linarith [pow_nonneg (abs_nonneg (f z)) 300]
  · exact (pow_le_pow_right₀ a hj).trans (le_add_of_nonneg_left zero_le_one)

/-- Bounds on the actual coordinate error of an unsmoothed endpoint pair,
uniform in the horizon, piece length, projection and coupling. -/
theorem actualPairBounds {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ a ha, 2⁻¹ ≤ a → ∀ N, Splices T (tickLaw I L a ha) N →
    ∀ k l, 1 ≤ k → 1 ≤ l → l ≤ N →
    let ν := tickLaw I L a ha
    let P := words ν l
    let X := centeredWord T ν G.root l
    ∀ (η : Measure (Cell d × Cell d)) [IsProbabilityMeasure η],
      η.fst=(iid P k).map (groupValue X k) →
      (∀ u, η.snd.map (fun x => ⟪u,x⟫_ℝ)=gaussianReal 0 (horizonForm T ν G.root N u)) →
      ∀ u : Cell d, ‖u‖=1 →
      Integrable (errorIn u) η ∧ (∫ z, errorIn u z ∂η)=0 ∧
      Integrable (fun z => (errorIn u z)^2) η ∧ (∫ z, (errorIn u z)^2 ∂η) ≤ ∫ z, dist z.1 z.2^2 ∂η ∧
      Integrable (fun z => |errorIn u z|^300) η ∧ (∫ z, |errorIn u z|^300 ∂η) ≤ H := by
  obtain ⟨J,jp,peak⟩ := maximumOnWords G
  obtain ⟨K,kp,group⟩ := finiteGroupMoment d (2^300*(J+(1+J)^300)) (by positivity)
  obtain ⟨A,D,ap,_,cov⟩ := wordAndHorizonGaussian G
  have non : 0 ≤ normalMoment 300 := integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
  let W := vectorNormalMoment d 300*(Real.sqrt A)^300
  have wp : 0 ≤ W := by dsimp [W,vectorNormalMoment];positivity
  refine ⟨2^300*(K+W),by positivity,?_⟩
  intro a ha weak N splice k l hk hl lN ν P X η _ left right u unit
  have mp : Measurable (fun x : Cell d => ⟪u,x⟫_ℝ) := (continuous_const.inner continuous_id).measurable
  have mb : Measurable (fun z : Cell d × Cell d => ⟪u,z.2⟫_ℝ) := mp.comp measurable_snd
  have me : Measurable (errorIn u) := mp.comp (measurable_fst.sub measurable_snd)
  let R := iid P k
  let f := groupValue X k
  have mf : Measurable f := measurable_of_countable _
  have ea := testLaw measurable_fst mf left (fun x : Cell d => ⟪u,x⟫_ℝ) mp
  have ez := groupMean P X k u (wordMean T ν G.root l u)
  have eb (v : Cell d) : η.map (fun z => ⟪v,z.2⟫_ℝ)=gaussianReal 0 (horizonForm T ν G.root N v) := by
    rw [←right v]
    exact (Measure.map_map (continuous_const.inner continuous_id).measurable measurable_snd).symm
  have io := ea.integrable_iff.mpr Integrable.of_finite
  have ig := (gaussianAbsMoment η _ (eb u) 1).1
  have ig' : Integrable (fun z : Cell d × Cell d => ⟪u,z.2⟫_ℝ) η := by
    apply (integrable_norm_iff mb.aestronglyMeasurable).1;simpa only [Real.norm_eq_abs,pow_one] using ig
  have eqp (z : Cell d × Cell d) : errorIn u z=⟪u,z.1⟫_ℝ-⟪u,z.2⟫_ℝ := inner_sub_right ..
  have ix : Integrable (errorIn u) η := by simpa only [funext eqp] using io.sub ig'
  have ezero : (∫ z, errorIn u z ∂η)=0 := by
    simp_rw [eqp]
    rw [integral_sub io ig',ea.integral_eq,ez,(gaussianMoments η _ (eb u)).1,sub_zero]
  have coord := group (Fin l → Rows I L) P X (wordMean T ν G.root l) (centeredWordMoment T ν G.root l hl J (peak a ha weak N splice l lN G.root)) k hk
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have cap := (cov a ha weak N splice l hl lN).2.2
  have bound (i : Fin d) : (horizonForm T ν G.root N (b i):ℝ) ≤ A := by
    refine (gaussianMoments _ _ (projectionOfCopy (words ν N) (centeredWord T ν G.root N) (b i))).2.symm.le.trans ?_
    simpa only [b.norm_eq_one,one_pow,mul_one] using cap (b i)
  have gs := gaussianVectorMoment η Prod.snd measurable_snd b 300 (by decide) _ A (fun i => eb (b i)) bound
  have law := testLaw measurable_fst mf left (fun z : Cell d => ‖z‖^300) (measurable_id.norm.pow_const 300)
  have ih₁ := law.integrable_iff.mpr Integrable.of_finite
  have ih₂ := gs.1
  have h₂ : (∫ z : Cell d × Cell d, ‖z.2‖^300 ∂η) ≤ W := by simpa only [Fintype.card_fin,W] using gs.2
  let t (z : Cell d × Cell d) := 2^300*(‖z.1‖^300+‖z.2‖^300)
  have it : Integrable t η := (ih₁.add ih₂).const_mul _
  have dt (z : Cell d × Cell d) : dist z.1 z.2^300 ≤ t z := by
    simpa only [dist_eq_norm,sub_eq_add_neg,norm_neg,t] using addPowBound z.1 (-z.2) 300
  have dd (z : Cell d × Cell d) : |errorIn u z| ≤ dist z.1 z.2 := by simpa only [errorIn,unit,one_mul,dist_eq_norm] using abs_real_inner_le_norm u (z.1-z.2)
  have md : Measurable (fun z : Cell d × Cell d => dist z.1 z.2) := measurable_fst.dist measurable_snd
  have d300 := it.mono' (md.pow_const 300).aestronglyMeasurable (ae_of_all _ (fun z => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (dist_nonneg : 0 ≤ dist z.1 z.2) 300)] using dt z))
  have d2 := smallPower η (fun z : Cell d × Cell d => dist z.1 z.2) md 2 (by decide) (by simpa only [abs_of_nonneg dist_nonneg] using d300)
  have eqle (z : Cell d × Cell d) := pow_le_pow_left₀ (abs_nonneg _) (dd z) 300
  have hi := d300.mono' (me.abs.pow_const 300).aestronglyMeasurable (ae_of_all _ (fun z => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg (errorIn u z)) 300)] using eqle z))
  have e2 := smallPower η (errorIn u) me 2 (by decide) hi
  refine ⟨ix,ezero,e2,integral_mono e2 d2 (fun z => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (dd z) 2),hi,?_⟩
  refine (integral_mono hi it (fun z => (eqle z).trans (dt z))).trans ?_
  change (∫ z : Cell d × Cell d, (2:ℝ)^300*(‖z.1‖^300+‖z.2‖^300) ∂η) ≤ _
  rw [integral_const_mul,integral_add ih₁ ih₂,law.integral_eq]
  exact mul_le_mul_of_nonneg_left (add_le_add coord h₂) (by positivity)

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace Topology
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

/-- The polynomial loss in the truncation estimate leaves room for the
union over coordinates and for the floor in k=floor(m^0.2). -/
theorem normalizedRates (H C : ℝ) (cp : 0<C) :
    ∀ᶠ x : ℝ in atTop,
      let T := x^(0.35:ℝ)
      let u := x^(0.44:ℝ)
      let V := C*x^(-0.19:ℝ)
      x*(H/T^299) ≤ u ∧
      x*(H/T^300)+(x+1)*(2*Real.exp (-u^2/(4*(x*V+2*T*u)))) ≤ 2*x^(-85:ℝ) := by
  let c := 1/(4*(C+2))
  have cc : 0<c := by dsimp [c];positivity
  have ex := (bernsteinTail 86 0.07 c (by norm_num) cc).const_mul 4
  simp only [mul_zero] at ex
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (by norm_num : (0:ℝ)<19)).eventually_ge_atTop H,
    ex.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with x xo large tiny
  intro T u V
  have xp : 0<x := by linarith
  have rp (e : ℝ) (n : ℕ) : (x^e)^n=x^(e*n) := by rw [Real.rpow_mul xp.le,Real.rpow_natCast]
  have p (e : ℝ) (n : ℕ) : x*(H/(x^e)^n)=H*x^(1-e*n) := by
    rw [rp,Real.rpow_sub xp,Real.rpow_one];ring
  have xl : H ≤ x^(19:ℝ) := large
  have mono (e : ℝ) : H*x^e ≤ x^(19+e) := by rw [Real.rpow_add xp];gcongr
  constructor
  · change x*(H/(x^(0.35:ℝ))^299) ≤ x^(0.44:ℝ)
    rw [p]
    exact (mono _).trans (Real.rpow_le_rpow_of_exponent_le xo (by norm_num))
  have poly : x*(H/T^300) ≤ x^(-85:ℝ) := by dsimp only [T];rw [p];convert mono (1-(0.35:ℝ)*300) using 1;norm_num
  have den : x*V+2*T*u ≤ (C+2)*x^(0.81:ℝ) := by
    have a : x*V=C*x^(0.81:ℝ) := by
      dsimp [V];nth_rw 1 [← Real.rpow_one x];rw [mul_left_comm,← Real.rpow_add xp];norm_num
    have b : 2*T*u=2*x^(0.79:ℝ) := by dsimp [T,u];rw [mul_assoc,← Real.rpow_add xp];norm_num
    rw [a,b,add_mul]
    linarith only [Real.rpow_le_rpow_of_exponent_le xo (by norm_num : (0.79:ℝ)≤0.81)]
  have dp : 0<x*V+2*T*u := by dsimp [T,u,V];positivity
  have expb : -u^2/(4*(x*V+2*T*u)) ≤ -c*x^(0.07:ℝ) := by
    rw [neg_div,neg_mul,neg_le_neg_iff]
    have low := div_le_div_of_nonneg_left (sq_nonneg u) (mul_pos (by norm_num : (0:ℝ)<4) dp) (mul_le_mul_of_nonneg_left den (by norm_num : (0:ℝ)≤4))
    refine le_trans ?_ low
    apply le_of_eq
    dsimp only [c,u];rw [rp]
    have id : x^((0.44:ℝ)*2)/x^(0.81:ℝ)=x^(0.07:ℝ) := by rw [← Real.rpow_sub xp];norm_num
    simp only [Nat.cast_ofNat]
    rw [←id];simp only [div_eq_mul_inv,mul_inv_rev];ring
  have z : (x+1)*(2*Real.exp (-u^2/(4*(x*V+2*T*u)))) ≤ x^(-85:ℝ) := by
    calc
      _ ≤ (2*x)*(2*Real.exp (-c*x^(0.07:ℝ))) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr expb) (by norm_num)) (by positivity) (by positivity)
      _ ≤ _ := by
        apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos xp (85:ℝ))
        rw [←Real.rpow_add xp,show (-85:ℝ)+85=0 by norm_num,Real.rpow_zero]
        change 4*(x^(86:ℝ)*Real.exp (-c*x^(0.07:ℝ))) < 1 at tiny
        have ab : x*x^(85:ℝ)=x^(86:ℝ) := by nth_rw 1 [←Real.rpow_one x];rw [←Real.rpow_add xp];norm_num
        rw [←ab] at tiny
        nlinarith only [tiny.le]
  linarith only [poly,z]

private theorem probProduct {A : Type*} [MeasurableSpace A] (η : Measure A) [IsProbabilityMeasure η] (k : ℕ) : IsProbabilityMeasure (iid η k) := inferInstance

def prefixSet (k j : ℕ) : Finset (Fin k) := Finset.univ.filter (fun i => i.val<j)

noncomputable def gridDeviation {d : ℕ} {k : ℕ} (z : Fin k → Cell d × Cell d) (j : ℕ) :=
  ∑ i ∈ prefixSet k j, ((z i).1-(z i).2)

/-- A Bernstein estimate for all partial sums of the actual independent
endpoint errors. The threshold is in units of sqrt(k*l). -/
theorem actualGridTail {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T) (C : ℝ) (cp : 0≤C) :
    ∀ᶠ k : ℕ in atTop, ∀ a ha, 2⁻¹ ≤ a → ∀ N, Splices T (tickLaw I L a ha) N →
    ∀ l, 1 ≤ l → l ≤ N →
    let ν := tickLaw I L a ha
    let X := centeredWord T ν G.root l
    ∀ (η : Measure (Cell d × Cell d)) [IsProbabilityMeasure η],
      η.fst=(iid (words ν l) k).map (groupValue X k) →
      (∀ u, η.snd.map (fun x => ⟪u,x⟫_ℝ)=gaussianReal 0 (horizonForm T ν G.root N u)) →
      (∫ z, dist z.1 z.2^2 ∂η) ≤ C*(k:ℝ)^(-0.19:ℝ) →
      (iid η k).real (⋃ j : Fin (k+1), {z | (d:ℝ)*(2*(k:ℝ)^(0.44:ℝ)) < ‖gridDeviation z j‖}) ≤
        (d:ℝ)*(2*(k:ℝ)^(-85:ℝ)) := by
  classical
  obtain ⟨H,_,stats⟩ := actualPairBounds G
  have e := tendsto_natCast_atTop_atTop.eventually (normalizedRates H (C+1) (by linarith))
  filter_upwards [e,eventually_ge_atTop 1] with k rate hk
  intro a ha weak N splice l hl lN ν X η _ left right cost
  let μ := iid η k
  haveI : IsProbabilityMeasure μ := probProduct η k
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let g (i : Fin d) (j : Fin k) (z : Fin k → Cell d × Cell d) := errorIn (b i) (z j)
  let D (i : Fin d) := ⋃ j : Fin (k+1), {z | 2*(k:ℝ)^(0.44:ℝ) < |∑ h ∈ prefixSet k j,g i h z|}
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have ev (i : Fin d) : μ.real (D i) ≤ 2*(k:ℝ)^(-85:ℝ) := by
    obtain ⟨ix,mean,i2,second,i300,high⟩ := stats a ha weak N splice k l hk hl lN η left right (b i) (b.norm_eq_one i)
    have me : Measurable (errorIn (b i)) := (continuous_const.inner continuous_id).measurable.comp (measurable_fst.sub measurable_snd)
    have law (j : Fin k) : IdentDistrib (g i j) (errorIn (b i)) μ η := by
      let p := coordinateLaw η j
      exact ⟨(me.comp p.measurable).aemeasurable,me.aemeasurable,(projectionLawOnCoupling p _ me).trans rfl⟩
    have two (j : Fin k) := (law j).comp (measurable_id.pow_const 2)
    have big (j : Fin k) := (law j).comp (measurable_id.abs.pow_const 300)
    let T₁ := (k:ℝ)^(0.35:ℝ)
    let u := (k:ℝ)^(0.44:ℝ)
    let V := (C+1)*(k:ℝ)^(-0.19:ℝ)
    have Vp : 0<V := mul_pos (by linarith) (Real.rpow_pos_of_pos kp _)
    have sb : (∫ z, (errorIn (b i) z)^2 ∂η) ≤ V :=
      second.trans (cost.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg kp.le _)))
    have out := independentPrefixTail μ k (g i) ((coordinateIndependence (J:=Fin k) η).comp (fun _ => errorIn (b i)) (fun _ => me))
      (fun j => me.comp (measurable_pi_apply j)) (fun j => (law j).integrable_iff.mpr ix) (fun j => (law j).integral_eq.trans mean)
      T₁ H V u (Real.rpow_pos_of_pos kp _) Vp (Real.rpow_pos_of_pos kp _) (fun j => (two j).integrable_iff.mpr i2)
      (fun j => (two j).integral_eq.le.trans sb) (fun j => (big j).integrable_iff.mpr i300)
      (fun j => (big j).integral_eq.le.trans high) hk (fun j => prefixSet k j.val)
    have inc : D i ⊆ ⋃ j : Fin (k+1), {z | u+k*(H/T₁^299) < |∑ h ∈ prefixSet k j,g i h z|} := by
      intro z hz;obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion_of_mem j (show u+k*(H/T₁^299)<_ from (show u+k*(H/T₁^299) ≤ 2*u by rw [two_mul];exact add_le_add_left rate.1 _).trans_lt hj)
    exact (measureReal_mono inc).trans (out.trans (by simpa only [Nat.cast_add,Nat.cast_one] using rate.2))
  have inc : (⋃ j : Fin (k+1), {z | (d:ℝ)*(2*(k:ℝ)^(0.44:ℝ)) < ‖gridDeviation z j‖}) ⊆ ⋃ i, D i := by
    intro z hz
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    by_contra avoid
    have h (i : Fin d) : |⟪b i,gridDeviation z j⟫_ℝ| ≤ 2*(k:ℝ)^(0.44:ℝ) := by
      apply le_of_not_gt
      intro v
      apply avoid (Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem j ?_))
      simpa only [gridDeviation,inner_sum,g,errorIn] using v
    have norm : ‖gridDeviation z j‖ ≤ ∑ i, |⟪b i,gridDeviation z j⟫_ℝ| := by
      calc
        _ = ‖∑ i, ⟪b i,gridDeviation z j⟫_ℝ • b i‖ := by rw [b.sum_repr']
        _ ≤ _ := (norm_sum_le ..).trans_eq (by simp only [norm_smul,Real.norm_eq_abs,b.norm_eq_one,mul_one])
    exact (not_lt_of_ge (norm.trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)))) hj
  exact (measureReal_mono inc).trans ((measureReal_iUnion_fintype_le D).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ev i)))

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling
section Failure
variable {G I L : Type*} [NormedAddCommGroup G] [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Type synchronization as a probability bound at the scale used along the
grid. The splice failure at each potential cut is paid before choosing a cut. -/
theorem trialFailure (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (B : Set (Rows I L)) (o : I) (h : ℕ)
    (force : ∀ (s : G × I × Marks G I) (b : List (Rows I L)),
      b.length=h → (∀ r ∈ b, r ∈ B) → (run T s b).2.1=o)
    (q J : ℝ) (qp : 0 ≤ q) (jp : 0 ≤ J)
    (miss : (words ν h).real {w | ¬∀ x ∈ List.ofFn w, x ∈ B} ≤ q)
    (edge : ∀ i l x t, T i l=some (x,t) → ‖x‖ ≤ J)
    (m k : ℕ) (fit : k*h ≤ m) (i j : I)
    (splice : ∀ s n, n ≤ m → (words ν m).real (FullBad T s n m) ≤ 1/(m:ℝ)^200) :
    (words ν m).real {w | 2*J*((k*h:ℕ):ℝ)+2*(m:ℝ)^(0.06:ℝ) < pairPeak T i j (List.ofFn w)} ≤
      q^k+(m+1:ℕ)*(2*(1/(m:ℝ)^200)) := by
  classical
  let μ := words ν m
  let D := (m:ℝ)^(0.06:ℝ)
  let F := fun n : Fin (m+1) => FullBad T i n.val m ∪ FullBad T j n.val m
  let A := {w : Fin m → Rows I L | Avoid B h k (List.ofFn w)}
  let bad := A ∪ ⋃ n, F n
  let Z := fun w : Fin m → Rows I L => pairPeak T i j (List.ofFn w)
  have dp : 0 ≤ D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have good (w) (ok : w ∉ bad) : Z w ≤ 2*J*((k*h:ℕ):ℝ)+2*D := by
    refine forcingGivesCut T o B h force J jp edge i j _ k (by simpa only [List.length_ofFn] using fit) (fun ha => ok (Or.inl ha)) D dp ?_
    intro n hn
    have idx : n < m+1 := by omega
    have clear : w ∉ F ⟨n,idx⟩ := fun hh => ok (Or.inr (Set.mem_iUnion.mpr ⟨⟨n,idx⟩,hh⟩))
    exact ⟨Classical.not_not.mp (fun hf => clear (Or.inl hf)),Classical.not_not.mp (fun hf => clear (Or.inr hf))⟩
  have one (n : Fin (m+1)) : μ.real (F n) ≤ 2*(1/(m:ℝ)^200) := by
    have a := splice i n.val (by omega)
    have b := splice j n.val (by omega)
    exact (measureReal_union_le _ _).trans (by dsimp [μ];linarith)
  have union := (measureReal_iUnion_fintype_le (μ := μ) F).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun n _ => one n))
  have pb : μ.real bad ≤ q^k+(m+1:ℕ)*(2*(1/(m:ℝ)^200)) := by
    refine (measureReal_union_le _ _).trans (add_le_add (avoidProbability ν B h q qp miss k m fit) ?_)
    simpa using union
  exact (measureReal_mono (μ:=μ) (show {w | 2*J*((k*h:ℕ):ℝ)+2*D < Z w} ⊆ bad from
    fun w hw => Classical.byContradiction (fun hb => (not_lt_of_ge (good w hb)) hw))).trans pb

end Failure

theorem synchronizedWordTail {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ha, 2⁻¹ ≤ a → ∀ N, Splices T (tickLaw I L a ha) N →
      ∀ m, 2 ≤ m → m ≤ N → ∀ i j : I,
      (words (tickLaw I L a ha) m).real {w | C*(m:ℝ)^(0.06:ℝ)<pairPeak T i j (List.ofFn w)} ≤ 5/(m:ℝ)^199 := by
  classical
  let B := forcingRows G.label
  let c := (((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^G.height
  let E := Set.pi Set.univ (fun _ : Fin G.height => B)
  have force (s : Cell d × I × Marks (Cell d) I) (b : List (Rows I L)) (len : b.length=G.height) (good : ∀ r ∈ b, r ∈ B) :
      (run T s b).2.1=G.root := by
    rw [forcedBlockType T G.root G.parent G.fixes s b (fun r hr =>
      forcingRowsWork T G.root G.parent G.label G.hold G.parentEdge r (good r hr)),len,G.reaches]
  have lb := forcingUniformLower G.label 1 le_rfl (by norm_num) G.height
  have c₁ : c ≤ 1 := lb.2.trans (prob_le_one)
  have cp : 0 < c.toReal := ENNReal.toReal_pos (ne_of_gt lb.1) ((lt_of_le_of_lt c₁ ENNReal.one_lt_top).ne)
  have cl : c.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top c₁
  let q := 1-c.toReal
  have qp : 0 ≤ q := sub_nonneg.mpr cl
  have ql : q < 1 := by dsimp [q];linarith
  obtain ⟨n,window⟩ := eventually_atTop.1 (trialWindow G.height q qp ql)
  let C := 2*G.step*n+2*G.step*G.height+2
  have jp := G.step_nonneg
  have cap : 2*G.step*n ≤ C := by dsimp [C];linarith only [show 0 ≤ 2*G.step*G.height by positivity]
  refine ⟨C,(by dsimp [C];positivity),?_⟩
  intro a ha weak N S m hm mN i j
  let ν := tickLaw I L a ha
  let x := (m:ℝ)^(0.06:ℝ)
  let k := ⌊x⌋₊
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have mo : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1≤m by omega)
  have xo : 1 ≤ x := Real.one_le_rpow mo (by norm_num)
  have xp := zero_le_one.trans xo
  by_cases small : m<n
  · have bound (w : Fin m → Rows I L) : pairPeak T i j (List.ofFn w) ≤ C*x := by
      have h := pairRange T G.step jp G.edge i j (List.ofFn w)
      simp only [List.length_ofFn] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ n by exact_mod_cast small.le) (by positivity)).trans
        (cap.trans (le_mul_of_one_le_right ((by positivity : 0≤2*G.step*n).trans cap) xo)))
    have eqn : {w : Fin m → Rows I L | C*x < pairPeak T i j (List.ofFn w)}=∅ :=
      Set.eq_empty_iff_forall_not_mem.mpr (fun w => not_lt_of_ge (bound w))
    change (words ν m).real {w | C*x<pairPeak T i j (List.ofFn w)} ≤ _
    rw [eqn,measureReal_empty];positivity
  obtain ⟨fit,tiny⟩ := window m (by omega)
  have miss : (words ν G.height).real {w | ¬∀ r ∈ List.ofFn w,r∈B} ≤ q := by
    have eqn : {w : Fin G.height → Rows I L | ¬∀ r ∈ List.ofFn w,r∈B}=Eᶜ := by ext w;simp [E,Set.mem_pi,List.mem_ofFn]
    have low : c ≤ (words ν G.height) E := (forcingUniformLower G.label a ha weak G.height).2
    rw [eqn,measureReal_compl (Set.to_countable E).measurableSet]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one]
    exact sub_le_sub_left (ENNReal.toReal_mono (measure_ne_top _ _) low) 1
  have p := trialFailure T ν B G.root G.height force q G.step qp jp miss G.edge m k fit i j (fun s r hr => S s m r hr hm mN)
  have bound : 2*G.step*((k*G.height:ℕ):ℝ)+2*x ≤ C*x := by
    have h : (k:ℝ) ≤ x := Nat.floor_le xp
    push_cast;dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0≤2*G.step*G.height by positivity),
      mul_nonneg (show 0≤2*G.step*n by positivity) xp]
  refine (measureReal_mono (μ:=words ν m) (show {w | C*x<pairPeak T i j (List.ofFn w)} ⊆
    {w | 2*G.step*((k*G.height:ℕ):ℝ)+2*x<pairPeak T i j (List.ofFn w)} from fun _ hz => bound.trans_lt hz)).trans (p.trans ?_)
  have geom : q^k ≤ 1/(m:ℝ)^199 := (le_div_iff₀ (pow_pos mp _)).mpr
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ mo (by decide : 199 ≤ 205)) (pow_nonneg qp k)).trans tiny)
  have comb : ((m+1:ℕ):ℝ)*(2*(1/(m:ℝ)^200)) ≤ 4/(m:ℝ)^199 := by
    push_cast
    calc
      _ ≤ (2*(m:ℝ))*(2*(1/(m:ℝ)^200)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [pow_succ (m:ℝ) 199];field_simp;ring
  exact (add_le_add geom comb).trans_eq (by ring)

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

theorem pieceFits (m k l : ℕ) (fit : k*k*l ≤ m) (j i : Fin k) :
    (j.val*k+i.val)*l+l ≤ m := by
  have one : j.val*k+i.val+1 ≤ k*k := by
    calc
      _ ≤ j.val*k+k := Nat.add_le_add_left (show i.val+1 ≤ k from i.isLt) _ |> fun t => by simpa only [←Nat.add_assoc] using t
      _ = (j.val+1)*k := by ring
      _ ≤ k*k := Nat.mul_le_mul_right k j.isLt
  simpa only [Nat.add_mul,Nat.one_mul] using (Nat.mul_le_mul_right l one).trans fit

theorem ofPiece {A : Type*} (m k l : ℕ) (fit : k*k*l ≤ m) (w : Fin m → A) (j i : Fin k) :
    List.ofFn (pieceRows m k l fit w j i)=((List.ofFn w).drop ((j.val*k+i.val)*l)).take l := by
  let c := (j.val*k+i.val)*l
  have fl : c+l ≤ m := pieceFits m k l fit j i
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_take,List.length_drop];omega
  · intro r hl hr
    simp only [List.getElem_ofFn,List.getElem_take,List.getElem_drop]
    apply congrArg w
    apply Fin.ext
    exact tickNumber m k l fit j i _

noncomputable def markedIncrement {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (s : I)
    (w : List (Rows I L)) (c l : ℕ) := pos T s w (c+l)-pos T s w c

theorem compareCut {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (s o : I) (w : List (Rows I L))
    (c l : ℕ) (fit : c+l ≤ w.length) (δ r : ℝ) (good : SpliceOK T s (w.take c) (w.drop c) δ)
    (sync : ∀ i, pairPeak T i o ((w.drop c).take l) ≤ r) :
    ‖markedIncrement T s w c l-(run T (0,o,∅) ((w.drop c).take l)).1‖ ≤ δ+r := by
  let st := run T (0,s,∅) (w.take c)
  let v := (w.drop c).take l
  have len : v.length=l := by simp [v];omega
  have tt : w.take (c+l)=(w.take c)++v := by
    calc
      _ = (w.take c++w.drop c).take (c+l) := by rw [List.take_append_drop]
      _ = _ := by
        have a : (w.take c).length=c := by simp;omega
        rw [List.take_append_eq_append_take,List.take_of_length_le (by omega : (w.take c).length ≤ c+l),a,Nat.add_sub_cancel_left]
  have eqn : (run T st v).1=pos T s w (c+l) := by simp only [pos,tt,st,run,List.foldl_append]
  have g := good l (by rw [List.length_drop];omega)
  change ‖(run T st v).1-st.1-(run T (0,st.2.1,∅) v).1‖ ≤ δ at g
  rw [eqn] at g
  have p := (pairAt T st.2.1 o v l len.ge).trans (sync st.2.1)
  simp only [pos,←len,List.take_length] at p
  let a := markedIncrement T s w c l
  let b := (run T (0,st.2.1,∅) v).1
  let y := (run T (0,o,∅) v).1
  have z : a-y=(a-b)+(b-y) := by abel
  change ‖a-y‖ ≤ _
  rw [z];exact (norm_add_le ..).trans (add_le_add g p)

theorem centeredRescale {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (o : I) (l : ℕ) (hl : 0<l) (w : Fin l → Rows I L) :
    Real.sqrt (l:ℝ) • centeredWord T ν o l w=endpoint T o w-meanWord T ν o l := by
  have sp : Real.sqrt (l:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hl)).ne'
  simp only [centeredWord,rawWord,meanWord,integral_smul,smul_sub,smul_smul,mul_inv_cancel₀ sp,one_smul]

noncomputable def pieceFailure {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (s o : I) (m k l : ℕ) (fit : k*k*l≤m) (δ : ℝ) :
    Set (Fin m → Rows I L) :=
  ⋃ j : Fin k, ⋃ i : Fin k, {w | δ < ‖markedIncrement T s (List.ofFn w) ((j.val*k+i.val)*l) l-
    Real.sqrt (l:ℝ) • centeredWord T ν o l (pieceRows m k l fit w j i)‖}

/-- Each comparison is made against the marked original walk at the actual
deterministic cut. A union over the finite set of starting types avoids any
independence assumption about the type reached at that cut. -/
theorem originalPieceBudget {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ C : ℝ, 0≤C ∧ ∀ a ha, 2⁻¹ ≤ a → ∀ N, Splices T (tickLaw I L a ha) N →
      ∀ m k l, 2≤m → m≤N → 2≤l → l≤m → ∀ (fit : k*k*l≤m) (s : I),
      let ν := tickLaw I L a ha
      (words ν m).real (pieceFailure T ν s G.root m k l fit (C*(m:ℝ)^(0.06:ℝ))) ≤
        (k:ℝ)^2*(1/(m:ℝ)^200+(Fintype.card I:ℝ)*(5/(l:ℝ)^199)) := by
  obtain ⟨D,dp,sync⟩ := synchronizedWordTail G
  obtain ⟨H,hp,pair⟩ := proposalPairMaximum T G.root G.parent G.label G.height G.fixes G.reaches G.hold G.parentEdge G.step G.step_nonneg G.edge
  obtain ⟨A,ap,mean⟩ := meanFromSymmetries G.symmetry G.fixed H hp
  refine ⟨1+D+A,by positivity,?_⟩
  intro a ha weak N S m k l hm mN hl lm fit s ν
  let x := (m:ℝ)^(0.06:ℝ)
  let y := (l:ℝ)^(0.06:ℝ)
  have le : y ≤ x := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast lm) (by norm_num)
  have mb := mean a ha l (by omega) (pair a ha weak l (by omega) (fun t n hn h₂ => S t l n hn h₂ (lm.trans mN))) G.root
  let U (j i : Fin k) := {w : Fin m → Rows I L | (1+D+A)*x <
    ‖markedIncrement T s (List.ofFn w) ((j.val*k+i.val)*l) l-Real.sqrt (l:ℝ) • centeredWord T ν G.root l (pieceRows m k l fit w j i)‖}
  let b := 1/(m:ℝ)^200+(Fintype.card I:ℝ)*(5/(l:ℝ)^199)
  have each (j i : Fin k) : (words ν m).real (U j i) ≤ b := by
    let c := (j.val*k+i.val)*l
    have fl : c+l ≤ m := pieceFits m k l fit j i
    let exc (t : I) := {w : Fin m → Rows I L | D*y < pairPeak T t G.root (((List.ofFn w).drop c).take l)}
    have bde (t : I) : (words ν m).real (exc t) ≤ 5/(l:ℝ)^199 := by
      rw [show (words ν m).real (exc t)=(words ν l).real {w | D*y<pairPeak T t G.root (List.ofFn w)} from
        windowProbability ν m c l fl (fun v => D*y<pairPeak T t G.root v)]
      exact sync a ha weak N S l hl (lm.trans mN) t G.root
    have inc : U j i ⊆ FullBad T s c m ∪ ⋃ t, exc t := by
      intro w hw
      by_contra hh
      obtain ⟨h₁,h₂⟩ := not_or.mp hh
      have good : SpliceOK T s ((List.ofFn w).take c) ((List.ofFn w).drop c) x := Classical.not_not.mp h₁
      have comp := compareCut T s G.root (List.ofFn w) c l (by simpa only [List.length_ofFn] using fl) x (D*y) good
        (fun t => le_of_not_gt (fun e => h₂ (Set.mem_iUnion_of_mem t e)))
      let rows := pieceRows m k l fit w j i
      have equal : (run T (0,G.root,∅) (((List.ofFn w).drop c).take l)).1=endpoint T G.root rows := by
        unfold endpoint;rw [ofPiece]
      rw [equal] at comp
      change (1+D+A)*x < ‖markedIncrement T s (List.ofFn w) c l-Real.sqrt (l:ℝ) • centeredWord T ν G.root l rows‖ at hw
      rw [centeredRescale T ν G.root l (by omega),sub_sub_eq_add_sub,add_sub_right_comm] at hw
      have tri := norm_add_le (markedIncrement T s (List.ofFn w) c l-endpoint T G.root rows) (meanWord T ν G.root l)
      have cm : ‖meanWord T ν G.root l‖ ≤ A*y := mb
      nlinarith only [hw,tri,comp,cm,mul_le_mul_of_nonneg_left le dp,mul_le_mul_of_nonneg_left le ap]
    refine (measureReal_mono inc).trans ((measureReal_union_le ..).trans (add_le_add (S s m c (by omega) hm mN) ?_))
    exact (measureReal_iUnion_fintype_le exc).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun t _ => bde t))
  have row (j : Fin k) : (words ν m).real (⋃ i, U j i) ≤ k*b :=
    (measureReal_iUnion_fintype_le _).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each j i))
  exact (measureReal_iUnion_fintype_le (fun j => ⋃ i, U j i)).trans (by simpa [b,pow_two,mul_assoc] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => row j))

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms actualPairBounds
#print axioms actualGridTail
#print axioms synchronizedWordTail
#print axioms originalPieceBudget
end ORRW.Theorem11.Coupling
