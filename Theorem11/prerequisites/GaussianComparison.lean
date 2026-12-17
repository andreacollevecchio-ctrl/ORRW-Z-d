import Theorem11
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Variance
import Mathlib.Tactic

/-! # Gaussian smoothing, finite product laws and continuous oscillations -/

open MeasureTheory Filter Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace ORRW.Theorem11.Coupling

variable {A E : Type*} [MeasurableSpace A]

noncomputable abbrev iid (P : Measure A) (n : ℕ) := Measure.pi (fun _ : Fin n => P)

def total [AddCommMonoid E] (f : A → E) {n : ℕ} (w : Fin n → A) := ∑ i, f (w i)

private theorem prependLaw (P : Measure A) [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving (fun w : Fin (n+1) → A => (w 0,fun i : Fin n => w i.succ))
      (iid P (n+1)) (P.prod (iid P n)) := by
  convert measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) (0 : Fin (n+1)) using 1
/-- The expectation of a test of a sum of n+1 iid variables splits into
the single new observation and the independent previous n observations. -/
theorem totalSucc [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (P : Measure A) [IsProbabilityMeasure P] (n : ℕ) (f : A → E) (hf : Measurable f)
    (u : E → ℝ) (hu : Measurable u) :
    (∫ w, u (total f w) ∂iid P (n+1)) =
      ∫ z : A × (Fin n → A), u (f z.1+total f z.2) ∂P.prod (iid P n) := by
  have ht : Measurable (total f (n:=n)) := Finset.measurable_sum _ (fun j _ => hf.comp (measurable_pi_apply j))
  have mj := hu.comp ((hf.comp measurable_fst).add (ht.comp measurable_snd))
  have split := prependLaw P n
  have eqn := integral_map (μ:=iid P (n+1)) split.measurable.aemeasurable mj.aestronglyMeasurable
  rw [split.map_eq] at eqn
  refine Eq.trans ?_ eqn.symm
  apply integral_congr_ae
  exact ae_of_all _ (fun w => congrArg u (Fin.sum_univ_succ _))

theorem measurableTotal [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {f : A → E} (hf : Measurable f) (n : ℕ) : Measurable (total f (n:=n)) :=
  Finset.measurable_sum _ (fun j _ => hf.comp (measurable_pi_apply j))

private theorem average {W : Type*} [MeasurableSpace W] (R : Measure W) [IsProbabilityMeasure R]
    (p q : W → ℝ) (ip : Integrable p R) (iq : Integrable q R) (K : ℝ)
    (pt : ∀ x, |p x-q x| ≤ K) : |(∫ x, p x ∂R)-(∫ x, q x ∂R)| ≤ K := by
  rw [← integral_sub ip iq]
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (ip.sub iq).abs (integrable_const K) pt

section Tests
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
private theorem boundedTest {W : Type*} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    {f : W → ℝ} (mf : Measurable f) (C : ℝ) (bound : ∀ w, |f w| ≤ C) : Integrable f P :=
  (integrable_const C).mono' mf.aestronglyMeasurable (ae_of_all _ (fun w => by simpa [Real.norm_eq_abs] using bound w))

/-- Lindeberg replacement for actual independent sums. A common bound
on every translation of a one-increment test costs n times that bound. -/
theorem hybridSumTest {B : Type*} [MeasurableSpace B] (P : Measure A) (Q : Measure B)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : A → E) (g : B → E)
    (mf : Measurable f) (mg : Measurable g) (test : E → ℝ) (mt : Measurable test) (H δ : ℝ)
    (bounded : ∀ x, |test x| ≤ H)
    (step : ∀ b : E, |(∫ x, test (b+f x) ∂P)-(∫ y, test (b+g y) ∂Q)| ≤ δ)
    (n : ℕ) (b : E) :
    |(∫ x, test (b+total f x) ∂iid P n)-(∫ y, test (b+total g y) ∂iid Q n)| ≤ n*δ := by
  induction n generalizing b with
  | zero => simp [total]
  | succ n ih =>
    let u := fun x : E => test (b+x)
    have mu : Measurable u := mt.comp (measurable_const.add measurable_id)
    have first := totalSucc P n f mf u mu
    have last := totalSucc Q n g mg u mu
    let FX := fun z : A × (Fin n → A) => test ((b+f z.1)+total f z.2)
    let M := fun z : A × (Fin n → B) => test ((b+f z.1)+total g z.2)
    let GY := fun z : B × (Fin n → B) => test ((b+g z.1)+total g z.2)
    have iF : Integrable FX (P.prod (iid P n)) := boundedTest _ (mt.comp ((measurable_const.add
      (mf.comp measurable_fst)).add ((measurableTotal mf n).comp measurable_snd))) H (fun _ => bounded _)
    have iM : Integrable M (P.prod (iid Q n)) := boundedTest _ (mt.comp ((measurable_const.add
      (mf.comp measurable_fst)).add ((measurableTotal mg n).comp measurable_snd))) H (fun _ => bounded _)
    have iG : Integrable GY (Q.prod (iid Q n)) := boundedTest _ (mt.comp ((measurable_const.add
      (mg.comp measurable_fst)).add ((measurableTotal mg n).comp measurable_snd))) H (fun _ => bounded _)
    have a : |(∫ z, FX z ∂P.prod (iid P n))-(∫ z, M z ∂P.prod (iid Q n))| ≤ n*δ := by
      rw [integral_prod FX iF,integral_prod M iM]
      exact average P _ _ iF.integral_prod_left iM.integral_prod_left _ (fun x => ih (b+f x))
    have c : |(∫ z, M z ∂P.prod (iid Q n))-(∫ z, GY z ∂Q.prod (iid Q n))| ≤ δ := by
      rw [integral_prod_symm M iM,integral_prod_symm GY iG]
      apply average _ _ _ iM.integral_prod_right iG.integral_prod_right
      intro y
      simpa only [M,GY,add_right_comm] using step (b+total g y)
    change |(∫ w, u (total f w) ∂_)-(∫ w, u (total g w) ∂_)| ≤ _
    rw [first,last]
    simp only [u,← add_assoc]
    change |(∫ z, FX z ∂_)-(∫ z, GY z ∂_)| ≤ _
    have t := abs_sub_le (∫ z, FX z ∂P.prod (iid P n)) (∫ z, M z ∂P.prod (iid Q n))
      (∫ z, GY z ∂Q.prod (iid Q n))
    push_cast;linarith only [t,a,c]

end Tests
end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace

namespace ORRW.Theorem11.Coupling

private theorem gaussInterior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) {v : ℝ≥0}
    (law : P.map X = gaussianReal 0 v) : 0 ∈ interior (integrableExpSet X P) := by
  have univ : integrableExpSet X P = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    by_contra hn
    have z : mgf X P t = 0 := integral_undef hn
    rw [mgf_gaussianReal law] at z;exact (Real.exp_pos _).ne' z
  simp [univ]

/-- The centred scalar Gaussian has the stated second moment, also at zero variance. -/
theorem gaussianMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) {v : ℝ≥0}
    (law : P.map X = gaussianReal 0 v) :
    (∫ w, X w ∂P)=0 ∧ (∫ w, (X w)^2 ∂P)=(v:ℝ) := by
  have h := gaussInterior P X law
  let F := fun t : ℝ => Real.exp (v*t^2/2)
  have eqn : mgf X P = F := funext (fun t => by simpa [F] using mgf_gaussianReal law t)
  have one (t : ℝ) : HasDerivAt F (F t*(v*t)) t := by
    dsimp [F]
    convert (((hasDerivAt_id t).pow 2).const_mul (v:ℝ) |>.div_const 2).exp using 1;simp;ring
  have deq : deriv F = fun t : ℝ => F t*(v*t) := funext (fun t => (one t).deriv)
  have two := (one 0).mul ((hasDerivAt_id (0:ℝ)).const_mul (v:ℝ))
  constructor
  · rw [← deriv_mgf_zero h,eqn,deq];ring
  · change (∫ w, (X^2) w ∂P)=_
    rw [← iteratedDeriv_mgf_zero h,eqn,iteratedDeriv_succ,iteratedDeriv_one,deq]
    simpa [F] using two.deriv

noncomputable def normalMoment (p : ℕ) := ∫ x : ℝ, |x|^p ∂gaussianReal 0 1

theorem gaussianAbsMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) {v : ℝ≥0}
    (law : P.map X = gaussianReal 0 v) (p : ℕ) :
    Integrable (fun w => |X w|^p) P ∧
      (∫ w, |X w|^p ∂P)=(Real.sqrt (v:ℝ))^p*normalMoment p := by
  have am : AEMeasurable X P := aemeasurable_of_map_neZero (by rw [law];infer_instance)
  let s := Real.sqrt (v:ℝ)
  have sc : (gaussianReal 0 1).map (fun x : ℝ => s*x)=gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero,mul_one]
    congr 1;ext;exact Real.sq_sqrt v.2
  have mt : Measurable (fun x : ℝ => |x|^p) := measurable_id.abs.pow_const p
  refine ⟨integrable_pow_abs_of_mem_interior_integrableExpSet (gaussInterior P X law) p,?_⟩
  rw [← integral_map am mt.aestronglyMeasurable,law,← sc,
    integral_map (φ:=(fun x : ℝ => s*x)) (measurable_const.mul measurable_id).aemeasurable mt.aestronglyMeasurable]
  simp only [abs_mul,mul_pow,abs_of_nonneg (Real.sqrt_nonneg (v:ℝ)),integral_const_mul,s,normalMoment]

/-- A finite linear combination of independent standard normals. The
variance is computed from the coefficients, without any invertibility assumption. -/
theorem gaussianLinearForm {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun z => ∑ i, c i * z i) =
      gaussianReal 0 ⟨∑ i, (c i)^2,Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩ := by
  classical
  let P := gaussianReal 0 1
  let Pprod := Measure.pi (fun _ : ι => P)
  let f := fun w : ι → ℝ => ∑ i, c i*w i
  have mf : Measurable f := Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  change Pprod.map f=_
  letI : IsProbabilityMeasure (Pprod.map f) := isProbabilityMeasure_map mf.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  let K := fun (i : ι) (x : ℝ) => Complex.exp ((t*c i*x:ℝ)*Complex.I)
  have mexp : Measurable (fun x : ℝ => Complex.exp (t*x*Complex.I)) := by fun_prop
  rw [charFun_apply_real, integral_map mf.aemeasurable mexp.aestronglyMeasurable,charFun_gaussianReal]
  have fac (w : ι → ℝ) : Complex.exp (t*f w*Complex.I)=∏ i, K i (w i) := by
    rw [← Complex.exp_sum];congr 1
    simp only [f,K,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _;ring
  simp_rw [fac]
  have prodInt : (∫ w, ∏ i, K i (w i) ∂Pprod)=∏ i, ∫ x, K i x ∂P := by
    letI : MeasureSpace ℝ := ⟨P⟩
    letI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite P)
    exact integral_fintype_prod_eq_prod ι K
  rw [prodInt]
  have each (i : ι) : (∫ x, K i x ∂P) = Complex.exp (-((t:ℂ)*(c i:ℂ))^2/2) := by
    have eqn := charFun_gaussianReal (μ:=0) (v:=1) (t*c i)
    rw [charFun_apply_real] at eqn
    simpa [K,P,Complex.ofReal_mul,neg_div] using eqn
  simp_rw [each];rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [mul_zero,zero_mul,zero_sub,Finset.sum_mul,Finset.sum_div,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro i _;ring

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace

namespace ORRW.Theorem11.Coupling
variable {Ω E W ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype ι]

noncomputable abbrev standardNormals (W : Type*) [Fintype W] :=
  Measure.pi (fun _ : W => gaussianReal 0 1)

/-- A Gaussian vector with the second-moment form of the given finite
distribution. The columns are the vectors multiplied by the square roots
of their probabilities. The formula also applies to singular forms. -/
noncomputable def gaussianCopy (P : Measure W) (f : W → E) (z : W → ℝ) :=
  ∑ w, (Real.sqrt (P.real {w})*z w) • f w

omit [MeasurableSingletonClass W] in
theorem measurableCopy (P : Measure W) (f : W → E) : Measurable (gaussianCopy P f) :=
  Finset.measurable_sum _ (fun w _ => (measurable_const.mul (measurable_pi_apply w)).smul measurable_const)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem projectionOfCopy (P : Measure W) [IsProbabilityMeasure P] (f : W → E) (u : E) :
    (standardNormals W).map (fun z => ⟪u,gaussianCopy P f z⟫_ℝ) =
      gaussianReal 0 ⟨∫ w, ⟪u,f w⟫_ℝ^2 ∂P,integral_nonneg (fun _ => sq_nonneg _)⟩ := by
  let c := fun w => Real.sqrt (P.real {w})*⟪u,f w⟫_ℝ
  have eqn (z : W → ℝ) : ⟪u,gaussianCopy P f z⟫_ℝ = ∑ w, c w*z w := by
    simp only [gaussianCopy,inner_sum,real_inner_smul_right,c]
    apply Finset.sum_congr rfl;intro w _;ring
  simp_rw [eqn]
  rw [gaussianLinearForm c]
  congr 1;ext
  change ∑ i, c i^2=∫ w, ⟪u,f w⟫_ℝ^2 ∂P
  rw [integral_fintype _ Integrable.of_finite]
  simp only [c,mul_pow,Real.sq_sqrt (measureReal_nonneg),smul_eq_mul]

omit [SecondCountableTopology E] in
/-- A coordinate bound on moments gives a bound on the Euclidean norm. -/
theorem normMomentFromProjections (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (mx : Measurable X) (b : OrthonormalBasis ι ℝ E)
    (p : ℕ) (hp : 1 ≤ p) (K : ℝ)
    (coord : ∀ i, Integrable (fun w => |⟪b i,X w⟫_ℝ|^p) P ∧
      (∫ w, |⟪b i,X w⟫_ℝ|^p ∂P) ≤ K) :
    Integrable (fun w => ‖X w‖^p) P ∧
      (∫ w, ‖X w‖^p ∂P) ≤ (Fintype.card ι:ℝ)^((p:ℝ)-1)*Fintype.card ι*K := by
  classical
  let c := (Fintype.card ι:ℝ)^((p:ℝ)-1)
  have cp : 0 ≤ c := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let g := fun w => c*∑ i, |⟪b i,X w⟫_ℝ|^p
  have ig : Integrable g P := (integrable_finset_sum _ (fun i _ => (coord i).1)).const_mul c
  have pt (w : Ω) : ‖X w‖^p ≤ g w := by
    have h : ‖X w‖ ≤ ∑ i, |⟪b i,X w⟫_ℝ| := by
      calc
        _ = ‖∑ i, ⟪b i,X w⟫_ℝ • b i‖ := by rw [b.sum_repr']
        _ ≤ _ := (norm_sum_le _ _).trans_eq (by simp only [norm_smul,Real.norm_eq_abs,b.norm_eq_one,mul_one])
    have hsum := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i => ⟪b i,X w⟫_ℝ)
      (p:=(p:ℝ)) (by exact_mod_cast hp)
    exact (pow_le_pow_left₀ (norm_nonneg _) h p).trans (by simpa only [Real.rpow_natCast,Finset.card_univ,c,g] using hsum)
  have ix := ig.mono' (mx.norm.pow_const p).aestronglyMeasurable (ae_of_all _ (fun w => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using pt w))
  refine ⟨ix,(integral_mono ix ig pt).trans ?_⟩
  simp only [g,integral_const_mul,integral_finset_sum _ (fun i _ => (coord i).1)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ cp
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (coord i).2)

/-- The Gaussian moment constant depends only on dimension and order. -/
noncomputable def vectorNormalMoment (d p : ℕ) : ℝ :=
  (d:ℝ)^((p:ℝ)-1)*d*normalMoment p

omit [SecondCountableTopology E] in
theorem gaussianVectorMoment (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (mx : Measurable X) (b : OrthonormalBasis ι ℝ E)
    (p : ℕ) (hp : 1 ≤ p) (v : ι → ℝ≥0) (A : ℝ)
    (law : ∀ i, P.map (fun w => ⟪b i,X w⟫_ℝ) = gaussianReal 0 (v i))
    (cap : ∀ i, (v i:ℝ) ≤ A) :
    Integrable (fun w => ‖X w‖^p) P ∧
      (∫ w, ‖X w‖^p ∂P) ≤ vectorNormalMoment (Fintype.card ι) p*(Real.sqrt A)^p := by
  have npos : 0 ≤ normalMoment p := integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
  have h := normMomentFromProjections P X mx b p hp ((Real.sqrt A)^p*normalMoment p) (fun i => by
    obtain ⟨ig,hg⟩ := gaussianAbsMoment P _ (law i) p
    refine ⟨ig,hg.trans_le (mul_le_mul_of_nonneg_right ?_ npos)⟩
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (cap i)) p)
  exact ⟨h.1,h.2.trans_eq (by unfold vectorNormalMoment;ring)⟩

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open GridCoupling
open private ORRW.Theorem11.GridCoupling.shapeIntegrable ORRW.Theorem11.GridCoupling.envelopeIntegrable
  ORRW.Theorem11.GridCoupling.randomRemainder ORRW.Theorem11.GridCoupling.jetIntegral from Theorem11

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

noncomputable def setTest (S : Set E) (y : E) : ℝ := ∫ x in S, shape (x-y)
noncomputable def mixture (P : Measure Ω) (X : Ω → E) (x : E) := ∫ w, shape (x-X w) ∂P

theorem measurableSetTest (S : Set E) : Measurable (setTest S) := by
  have h : Measurable (fun z : E × E => shape (z.2-z.1)) := by dsimp [shape];fun_prop
  exact h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict S) |>.measurable

theorem setTestBound (S : Set E) (y : E) : |setTest S y| ≤ ∫ x : E, shape x := by
  have pos (x : E) : 0 ≤ shape x := (Real.exp_pos _).le
  rw [setTest,abs_of_nonneg (integral_nonneg (fun _ => pos _))]
  refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => pos _))
    (ORRW.Theorem11.GridCoupling.shapeIntegrable.comp_sub_right y)).trans_eq ?_
  exact integral_sub_right_eq_self ..

private theorem kernelFubini (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (mx : Measurable X)
    (S : Set E) (b : E) :
    (∫ w, setTest S (b+X w) ∂P)=∫ x in S, mixture P X (x-b) := by
  let f := fun z : Ω × E => shape (z.2-(b+X z.1))
  have mf : Measurable f := by dsimp [f,shape];fun_prop
  have i : Integrable f (P.prod (volume.restrict S)) := by
    apply (integrable_prod_iff mf.aestronglyMeasurable).2
    refine ⟨ae_of_all _ (fun w => (ORRW.Theorem11.GridCoupling.shapeIntegrable.comp_sub_right (b+X w)).restrict),?_⟩
    refine (integrable_const (∫ x : E, shape x)).mono' mf.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with w
    simpa only [f,Real.norm_eq_abs,shape,abs_of_pos (Real.exp_pos _),setTest] using setTestBound S (b+X w)
  have eqn := (integral_prod f i).symm.trans (integral_prod_symm f i)
  simpa only [f,setTest,mixture,sub_add_eq_sub_sub] using eqn

/-- The averaged absolute third-order Taylor remainder has the same L¹
bound for random increments on any probability space. -/
private theorem integratedRemainder (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E)
    (mx : Measurable X) (ix : Integrable (fun w => ‖X w‖^3) P) (C : ℝ)
    (taylor : ∀ h : E, Integrable (fun x => |shape (x-h)-secondJet x h|) ∧
      (∫ x, |shape (x-h)-secondJet x h|) ≤ C*‖h‖^3) :
    let D := fun x : E => |mixture P X x-∫ w, secondJet x (X w) ∂P|
    Integrable D ∧ (∫ x, D x) ≤ C*∫ w, ‖X w‖^3 ∂P := by
  intro D
  let R := fun z : Ω × E => |shape (z.2-X z.1)-secondJet z.2 (X z.1)|
  obtain ⟨ir, bound⟩ := ORRW.Theorem11.GridCoupling.randomRemainder C taylor X mx ix
  change Integrable R (P.prod volume) at ir
  have ms : Measurable (fun z : Ω × E => shape (z.2-X z.1)) := by dsimp [shape];fun_prop
  have mj : Measurable (fun z : Ω × E => secondJet z.2 (X z.1)) := by dsimp [secondJet,shape];fun_prop
  have md : Measurable D := (ms.stronglyMeasurable.integral_prod_left'.measurable.sub
    mj.stronglyMeasurable.integral_prod_left'.measurable).abs
  have pt : ∀ᵐ x : E, D x ≤ ∫ w, R (w,x) ∂P := by
    filter_upwards [ir.prod_left_ae] with x ok
    have is : Integrable (fun w => shape (x-X w)) P := by
      refine (integrable_const (1:ℝ)).mono' (ms.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards with w
      simp [shape,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      nlinarith [sq_nonneg ‖x-X w‖]
    have irem : Integrable (fun w => shape (x-X w)-secondJet x (X w)) P := ok.mono'
      ((ms.sub mj).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ (fun _ => le_rfl))
    have ij : Integrable (fun w => secondJet x (X w)) P := by
      convert is.sub irem using 1;ext;simp
    unfold D mixture
    rw [← integral_sub is ij];exact abs_integral_le_integral_abs
  have iD := ir.integral_prod_right.mono' md.aestronglyMeasurable (by
    filter_upwards [pt] with x hx
    simpa only [D,Real.norm_eq_abs,abs_abs] using hx)
  exact ⟨iD,(integral_mono_ae iD ir.integral_prod_right pt).trans ((integral_prod_symm R ir).symm.trans_le bound)⟩

noncomputable def secondEnvelope (d : ℕ) (x : E) := shape x*(‖x‖^2+d)/2

private theorem envelopeMoment (d : ℕ) : Integrable (secondEnvelope (E:=E) d) := by
  have m : Measurable (secondEnvelope (E:=E) d) := by unfold secondEnvelope shape;fun_prop
  apply (ORRW.Theorem11.GridCoupling.envelopeIntegrable.const_mul (Real.exp 4+d)).mono' m.aestronglyMeasurable
  filter_upwards with x
  let r := ‖x‖
  have rp : 0 ≤ r := norm_nonneg _
  have re : r^2 ≤ Real.exp (2*r) := by
    rw [two_mul,Real.exp_add,← sq]
    exact pow_le_pow_left₀ rp (by linarith [Real.add_one_le_exp r]) 2
  have p : Real.exp (-r^2/2)*r^2 ≤ Real.exp 4*Real.exp (-r^2/8) := by
    refine (mul_le_mul_of_nonneg_left re (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add];apply Real.exp_le_exp.mpr;nlinarith [sq_nonneg (r-3)]
  have q := Real.exp_le_exp.mpr (show -r^2/2 ≤ -r^2/8 by nlinarith [sq_nonneg r])
  change ‖Real.exp (-r^2/2)*(r^2+d)/2‖ ≤ (Real.exp 4+d)*Real.exp (-r^2/8)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg d),mul_nonneg (Real.exp_pos (-r^2/2)).le (sq_nonneg r),
    mul_nonneg (Real.exp_pos (-r^2/2)).le (Nat.cast_nonneg d)]

private theorem mMix {A : Type*} [MeasurableSpace A] (R : Measure A) [IsProbabilityMeasure R] (Z : A → E) (mz : Measurable Z) :
    Measurable (mixture R Z) := by
  have h : Measurable (fun z : A × E => shape (z.2-Z z.1)) := by dsimp [shape];fun_prop
  exact h.stronglyMeasurable.integral_prod_left'.measurable

private theorem iMix {A : Type*} [MeasurableSpace A] (R : Measure A) [IsProbabilityMeasure R] (Z : A → E) (mz : Measurable Z) :
    Integrable (mixture R Z) := by
  let f := fun z : A × E => shape (z.2-Z z.1)
  have mf : Measurable f := by dsimp [f,shape];fun_prop
  have h : Integrable f (R.prod volume) := by
    apply (integrable_prod_iff mf.aestronglyMeasurable).2
    refine ⟨ae_of_all _ (fun w => ORRW.Theorem11.GridCoupling.shapeIntegrable.comp_sub_right (Z w)),?_⟩
    have h' (w : A) : (∫ x, ‖f (w,x)‖)=∫ x : E, shape x := by
      simp only [f,Real.norm_eq_abs,shape,abs_of_pos (Real.exp_pos _)];exact integral_sub_right_eq_self shape (Z w)
    simp_rw [h'];exact integrable_const _
  exact h.integral_prod_right

/-- Gaussian smoothing for a whole independent sum. A directional
second-moment discrepancy is retained in the Taylor polynomial. This
allows comparison directly with the covariance at the common horizon. -/
theorem testedIndependentSums {B : Type*} [MeasurableSpace B] (P : Measure Ω) (Q : Measure B)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : Ω → E) (Y : B → E) (d : ℕ)
    (mx : Measurable X) (my : Measurable Y)
    (ix : Integrable (fun w => ‖X w‖^3) P) (iy : Integrable (fun w => ‖Y w‖^3) Q)
    (C : ℝ) (taylor : ∀ h : E, Integrable (fun x => |shape (x-h)-secondJet x h|) ∧
      (∫ x, |shape (x-h)-secondJet x h|) ≤ C*‖h‖^3) (v : ℝ)
    (mean : ∀ x, (∫ w, ⟪x,X w⟫_ℝ ∂P)=(∫ w, ⟪x,Y w⟫_ℝ ∂Q))
    (variance : ∀ x, |(∫ w, ⟪x,X w⟫_ℝ^2 ∂P)-(∫ w, ⟪x,Y w⟫_ℝ^2 ∂Q)| ≤ v*‖x‖^2)
    (trace : |(∫ w, ‖X w‖^2 ∂P)-(∫ w, ‖Y w‖^2 ∂Q)| ≤ v*d) :
    ∀ k (S : Set E), |(∫ w, setTest S (total X w) ∂iid P k)-(∫ w, setTest S (total Y w) ∂iid Q k)| ≤
      k*(C*((∫ w, ‖X w‖^3 ∂P)+(∫ w, ‖Y w‖^3 ∂Q))+v*∫ x : E, secondEnvelope d x) := by
  intro k S
  let J (R : Measure Ω) (Z : Ω → E) (x : E) := ∫ w, secondJet x (Z w) ∂R
  let j := fun x : E => ∫ w, secondJet x (Y w) ∂Q
  let U := fun x : E => |mixture P X x-J P X x|
  let V := fun x : E => |mixture Q Y x-j x|
  obtain ⟨iu,bu⟩ := integratedRemainder P X mx ix C taylor
  obtain ⟨iv,bv⟩ := integratedRemainder Q Y my iy C taylor
  change Integrable U at iu
  change Integrable V at iv
  let e := fun x : E => v*secondEnvelope d x
  have ie : Integrable e := (envelopeMoment d).const_mul v
  have cmp (x : E) : |J P X x-j x| ≤ e x := by
    dsimp only [J,j]
    rw [ORRW.Theorem11.GridCoupling.jetIntegral X mx ix,ORRW.Theorem11.GridCoupling.jetIntegral Y my iy,mean]
    let A := (∫ w, ⟪x,X w⟫_ℝ^2 ∂P)-(∫ w, ⟪x,Y w⟫_ℝ^2 ∂Q)
    let B := (∫ w, ‖X w‖^2 ∂P)-(∫ w, ‖Y w‖^2 ∂Q)
    have h : |A-B| ≤ v*‖x‖^2+v*d := (abs_sub _ _).trans (add_le_add (variance x) trace)
    have eqn : shape x*(1+(∫ w, ⟪x,Y w⟫_ℝ ∂Q)+((∫ w, ⟪x,X w⟫_ℝ^2 ∂P)-(∫ w, ‖X w‖^2 ∂P))/2)-
        shape x*(1+(∫ w, ⟪x,Y w⟫_ℝ ∂Q)+((∫ w, ⟪x,Y w⟫_ℝ^2 ∂Q)-(∫ w, ‖Y w‖^2 ∂Q))/2)=shape x*(A-B)/2 := by dsimp [A,B];ring
    rw [eqn,abs_div,abs_mul,abs_of_pos (show 0 < shape x from Real.exp_pos _),abs_of_pos (by norm_num : 0 < (2:ℝ))]
    change shape x*|A-B|/2 ≤ v*(shape x*(‖x‖^2+d)/2)
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ shape x from (Real.exp_pos _).le)]
  let diff := fun x : E => mixture P X x-mixture Q Y x
  let dom := fun x : E => U x+V x+e x
  have idom : Integrable dom := (iu.add iv).add ie
  have pt (x : E) : |diff x| ≤ dom x := by
    dsimp only [diff,dom,U,V]
    linarith only [abs_sub_le (mixture P X x) (J P X x) (mixture Q Y x),
      abs_sub_le (J P X x) (j x) (mixture Q Y x),cmp x,abs_sub_comm (j x) (mixture Q Y x)]
  have mdiff : Measurable diff := by unfold diff;exact (mMix P X mx).sub (mMix Q Y my)
  have iDiff : Integrable diff := idom.mono' mdiff.aestronglyMeasurable (ae_of_all _ pt)
  have step (b : E) : |(∫ w, setTest S (b+X w) ∂P)-(∫ w, setTest S (b+Y w) ∂Q)| ≤
      C*((∫ w, ‖X w‖^3 ∂P)+(∫ w, ‖Y w‖^3 ∂Q))+v*∫ x : E, secondEnvelope d x := by
    rw [kernelFubini P X mx,kernelFubini Q Y my,← integral_sub ((iMix P X mx).comp_sub_right b).restrict ((iMix Q Y my).comp_sub_right b).restrict]
    refine abs_integral_le_integral_abs.trans ?_
    change (∫ x in S, |diff (x-b)|) ≤ _
    refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => abs_nonneg _)) (iDiff.abs.comp_sub_right b)).trans ?_
    rw [integral_sub_right_eq_self (fun z : E => |diff z|) b]
    refine (integral_mono iDiff.abs idom pt).trans ?_
    change (∫ x, (U+V) x+e x) ≤ _
    rw [integral_add (iu.add iv) ie]
    simp only [Pi.add_apply]
    rw [integral_add iu iv,show (∫ x, e x)=v*∫ x : E, secondEnvelope d x from integral_const_mul ..]
    change (∫ x, U x) ≤ _ at bu
    change (∫ x, V x) ≤ _ at bv
    linarith only [bu,bv]
  simpa only [zero_add] using hybridSumTest P Q X Y mx my (setTest S) (measurableSetTest S)
    (∫ x : E, shape x) _ (setTestBound S) step k 0

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open GridCoupling

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

private theorem nextMoment (P : Measure A) [IsProbabilityMeasure P] (f : A → ℝ) (p n : ℕ) :
    (∫ w, (total f w)^p ∂iid P (n+1)) =
    ∑ j ∈ Finset.range (p+1), (∫ a, f a^j ∂P)*(∫ w, (total f w)^(p-j) ∂iid P n)*p.choose j := by
  rw [totalSucc P n f (measurable_of_countable _) (fun z => z^p) (measurable_id.pow_const p)]
  simp only [add_pow,integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl;intro j _
  rw [integral_mul_const,integral_prod_mul (fun a => f a^j) (fun w => (total f w)^(p-j))]

/-- A uniform even moment bound for sums of independent, centred, finite
increments. The first-order binomial term vanishes. Each remaining mixed
term uses at most the previous even order of the partial sum. -/
theorem finiteSumEvenMoment (H : ℝ) (hp : 0 ≤ H) (q : ℕ) :
    ∀ r : ℕ, 2*r ≤ q → ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Type*) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (P : Measure A) [IsProbabilityMeasure P] (f : A → ℝ),
      (∫ a, f a ∂P)=0 → (∫ a, |f a|^q ∂P) ≤ H → ∀ n,
      (∫ w, |total f w|^(2*r) ∂iid P n) ≤ C*(n:ℝ)^r := by
  intro r
  induction r with
  | zero => intro _;refine ⟨1,le_rfl,?_⟩;intros;simp
  | succ r ih =>
    intro rq
    obtain ⟨K,kp,prev⟩ := ih (by omega)
    let p := 2*(r+1)
    let D := (2:ℝ)^p*(1+H)*(1+K)
    have dp : 1 ≤ D := by
      have a : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a (by linarith)) (by linarith)
    refine ⟨D,dp,?_⟩
    intro A _ _ _ P _ f mean high n
    let u := fun j => ∫ x, f x^j ∂P
    let v := fun n j => ∫ w, (total f w)^j ∂iid P n
    have even (x : ℝ) (a : ℕ) : |x|^(2*a)=x^(2*a) := (even_two.mul_right a).pow_abs x
    have lowU (j : ℕ) (hj : j ≤ q) : |u j| ≤ 1+H :=
      (lowerMoment P f j q hj Integrable.of_finite Integrable.of_finite).trans (by linarith)
    have uz : u 0=1 := by simp [u]
    have uo : u 1=0 := by simpa [u] using mean
    have step (n : ℕ) : v (n+1) p ≤ v n p + D*(n+1:ℝ)^r := by
      have nk : 1 ≤ (n+1:ℝ)^r := one_le_pow₀ (by linarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg _])
      have pn := prev A P f mean high n
      have lowV (j : ℕ) (hj : j ≤ 2*r) : |v n j| ≤ (1+K)*(n+1:ℝ)^r := by
        have a := lowerMoment (iid P n) (total f) j (2*r) hj Integrable.of_finite Integrable.of_finite
        have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith : (n:ℝ)≤n+1) r) (by linarith : 0≤K)
        change |v n j| ≤ _ at a
        linarith only [a,pn,c,nk]
      have bud : 0 ≤ (1+H)*((1+K)*(n+1:ℝ)^r) := by positivity
      have term (j : ℕ) (hj : j ∈ Finset.range (p+1)) : u j*v n (p-j)*p.choose j ≤
          (if j=0 then v n p else 0)+((1+H)*((1+K)*(n+1:ℝ)^r))*p.choose j := by
        have jp : j ≤ p := by have := Finset.mem_range.mp hj;omega
        by_cases z : j=0
        · subst j;simp [uz,bud]
        rw [if_neg z,zero_add]
        by_cases o : j=1
        · rw [o,uo,zero_mul,zero_mul];positivity
        refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (Nat.cast_nonneg _)
        rw [abs_mul]
        exact mul_le_mul (lowU j (by dsimp [p] at jp;omega)) (lowV (p-j) (by dsimp [p];omega)) (abs_nonneg _) (by linarith)
      have sum := Finset.sum_le_sum term
      rw [Finset.sum_add_distrib,← Finset.mul_sum] at sum
      have choices : (∑ j ∈ Finset.range (p+1),(p.choose j:ℝ))=2^p := by exact_mod_cast Nat.sum_range_choose p
      rw [choices] at sum
      change (∫ w, (total f w)^p ∂iid P (n+1)) ≤ _
      rw [nextMoment]
      apply sum.trans
      simp only [Finset.sum_ite_eq',Finset.mem_range,Nat.zero_lt_succ,if_true,D]
      apply le_of_eq;ring
    have bound (n : ℕ) : v n p ≤ D*(n:ℝ)^(r+1) := by
      induction n with
      | zero => simp [v,total,p]
      | succ n ih =>
        have prod := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n)
          (by linarith : (n:ℝ) ≤ n+1) r) (Nat.cast_nonneg n)
        have h := mul_le_mul_of_nonneg_left prod (by linarith : 0≤D)
        specialize step n
        push_cast
        rw [pow_succ] at ih ⊢
        nlinarith only [step,ih,h]
    simpa only [even,p,v] using bound n

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open GridCoupling
open private ORRW.Theorem11.GridCoupling.shapeIntegrable ORRW.Theorem11.GridCoupling.envelopeIntegrable from Theorem11
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

noncomputable def kernelMass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] := ∫ x : E, shape x

theorem kernelMass_pos : 0 < kernelMass E := by
  have eqn : shape (E:=E) = fun x => Real.exp (-(1/2:ℝ)*‖x‖^2) := by funext x;unfold shape;congr 1;ring
  rw [kernelMass,eqn,GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  exact Real.rpow_pos_of_pos (by positivity) _

noncomputable def noise (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Measure E :=
  volume.withDensity (fun x => ENNReal.ofReal ((kernelMass E)⁻¹*shape x))

private theorem noiseApply {S : Set E} (ms : MeasurableSet S) :
    noise E S=ENNReal.ofReal ((kernelMass E)⁻¹*∫ x in S, shape x) := by
  have cp := (kernelMass_pos (E:=E)).le
  rw [noise,withDensity_apply _ ms,← ofReal_integral_eq_lintegral_ofReal
    ((ORRW.Theorem11.GridCoupling.shapeIntegrable.const_mul (kernelMass E)⁻¹).restrict)
    (ae_of_all _ (fun x => mul_nonneg (inv_nonneg.mpr cp) (show 0 ≤ shape x from (Real.exp_pos _).le))),integral_const_mul]

instance noiseProb : IsProbabilityMeasure (noise E) := by
  constructor
  rw [noiseApply MeasurableSet.univ,Measure.restrict_univ]
  change ENNReal.ofReal ((kernelMass E)⁻¹*kernelMass E)=1
  rw [inv_mul_cancel₀ kernelMass_pos.ne',ENNReal.ofReal_one]

theorem noiseMoment (p : ℕ) : Integrable (fun z : E => ‖z‖^p) (noise E) := by
  have cp := (kernelMass_pos (E:=E)).le
  let K := (kernelMass E)⁻¹*Real.exp ((p:ℝ)^2)
  have pt (x : E) : ‖x‖^p*((kernelMass E)⁻¹*shape x) ≤ K*envelope x := by
    have r := norm_nonneg x
    have a : ‖x‖^p ≤ Real.exp ((p:ℝ)*‖x‖) := by
      rw [Real.exp_nat_mul];exact pow_le_pow_left₀ r (by linarith [Real.add_one_le_exp ‖x‖]) p
    have b : Real.exp ((p:ℝ)*‖x‖)*shape x ≤ Real.exp ((p:ℝ)^2)*envelope x := by
      unfold shape envelope;rw [← Real.exp_add,← Real.exp_add];apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (‖x‖-2*(p:ℝ)),sq_nonneg ‖x‖]
    have c := (mul_le_mul_of_nonneg_right a (show 0≤shape x from (Real.exp_pos _).le)).trans b
    dsimp [K];nlinarith only [mul_le_mul_of_nonneg_left c (inv_nonneg.mpr cp)]
  unfold noise
  rw [integrable_withDensity_iff (by unfold shape;fun_prop) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have pos (x : E) : 0 ≤ (kernelMass E)⁻¹*shape x := mul_nonneg (inv_nonneg.mpr cp) (Real.exp_pos _).le
  simp only [ENNReal.toReal_ofReal (pos _)]
  apply (ORRW.Theorem11.GridCoupling.envelopeIntegrable.const_mul K).mono' (by apply Measurable.aestronglyMeasurable;unfold shape;fun_prop)
  filter_upwards with x
  simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (mul_nonneg
    (inv_nonneg.mpr cp) (show 0 ≤ shape x from (Real.exp_pos _).le)))] using pt x

/-- The smoothing experiment records the original physical endpoint and
its noisy value, given the endpoint in units of the smoothing scale. -/
noncomputable def experiment (P : Measure Ω) (f : Ω → E) (ε : ℝ) : Measure (E × E) :=
  (P.prod (noise E)).map (fun z => (ε • f z.1, ε • (f z.1+z.2)))

instance experimentProb (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → E) [h : Fact (Measurable f)] (ε : ℝ) :
    IsProbabilityMeasure (experiment P f ε) := isProbabilityMeasure_map (by
      have mf := h.out; exact ((measurable_const.smul (mf.comp measurable_fst)).prodMk
        (measurable_const.smul ((mf.comp measurable_fst).add measurable_snd))).aemeasurable)

theorem experimentalFirst (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → E) (mf : Measurable f) (ε : ℝ) :
    (experiment P f ε).fst=P.map (fun x => ε • f x) := by
  unfold experiment
  rw [Measure.fst_map_prodMk (X:=fun z : Ω × E => ε • f z.1) (Y:=fun z => ε • (f z.1+z.2)) (measurable_const.smul ((mf.comp measurable_fst).add measurable_snd))]
  have h : (P.prod (noise E)).map Prod.fst=P := Measure.fst_prod
  calc
    _ = ((P.prod (noise E)).map Prod.fst).map (fun x => ε • f x) := (Measure.map_map (measurable_const.smul mf) measurable_fst).symm
    _ = _ := by rw [h]

theorem experimentalMass (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → E) (mf : Measurable f) (ε : ℝ)
    (S : Set E) (ms : MeasurableSet S) :
    (experiment P f ε).snd S=ENNReal.ofReal ((kernelMass E)⁻¹*∫ w, setTest ((fun x : E => ε • x) ⁻¹' S) (f w) ∂P) := by
  let D := (fun x : E => ε • x) ⁻¹' S
  have md : MeasurableSet D := (measurable_const.smul measurable_id) ms
  let map := fun z : Ω × E => ε • (f z.1+z.2)
  have mm : Measurable map := measurable_const.smul ((mf.comp measurable_fst).add measurable_snd)
  have shift (w : Ω) : noise E ((fun y : E => f w+y) ⁻¹' D)=ENNReal.ofReal ((kernelMass E)⁻¹*setTest D (f w)) := by
    rw [noiseApply (S:=(fun y : E => f w+y) ⁻¹' D) ((measurable_const.add measurable_id) md)]
    congr 2
    have h := (measurePreserving_add_left volume (f w)).setIntegral_preimage_emb
      (Homeomorph.addLeft (f w)).measurableEmbedding (fun x : E => shape (x-f w)) D
    simpa [setTest] using h
  have kp := (kernelMass_pos (E:=E)).le
  have it : Integrable (fun w => setTest D (f w)) P := (integrable_const (kernelMass E)).mono'
    ((measurableSetTest D).comp mf).aestronglyMeasurable (ae_of_all _ (fun w => setTestBound D (f w)))
  have nn (w : Ω) : 0 ≤ setTest D (f w) := integral_nonneg (fun _ => (Real.exp_pos _).le)
  unfold experiment
  rw [Measure.snd_map_prodMk (X:=fun z : Ω × E => ε • f z.1) (Y:=map) (measurable_const.smul (mf.comp measurable_fst)),Measure.map_apply mm ms,Measure.prod_apply (mm ms)]
  change (∫⁻ w, noise E ((fun y : E => f w+y) ⁻¹' D) ∂P)=_
  simp_rw [shift]
  rw [← ofReal_integral_eq_lintegral_ofReal (it.const_mul _) (ae_of_all _ (fun w => mul_nonneg (inv_nonneg.mpr kp) (nn w))),integral_const_mul]

/-- Passing a setwise probability comparison to an explicit coupling,
using the sum of the two marginals as a dominating measure. -/
theorem coupleSetwise {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (diag : MeasurableSet {z : Z × Z | z.1=z.2}) (δ : ℝ≥0∞)
    (bnd : ∀ S, MeasurableSet S → P S ≤ Q S+δ) :
    ∃ η : Measure (Z × Z), η.fst=P ∧ η.snd=Q ∧ η {z | z.1≠z.2} ≤ δ := by
  let R := P+Q
  let f := P.rnDeriv R
  let g := Q.rnDeriv R
  have h₁ : R.withDensity f=P := Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (show P ≤ R from fun S => by simp [R,Measure.add_apply]))
  have h₂ : R.withDensity g=Q := Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (show Q ≤ R from fun S => by simp [R,Measure.add_apply]))
  haveI : IsProbabilityMeasure (R.withDensity f) := h₁ ▸ inferInstance
  haveI : IsProbabilityMeasure (R.withDensity g) := h₂ ▸ inferInstance
  have mf := Measure.measurable_rnDeriv P R
  have mg := Measure.measurable_rnDeriv Q R
  have test := bnd {x | g x < f x} (measurableSet_lt mg mf)
  have h := coupleDensities R f g mf mg δ diag (by simpa only [h₁,h₂] using test)
  simpa only [h₁,h₂] using h

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology

namespace ORRW.Theorem11.Coupling

private noncomputable def node (n j : ℕ) : ℝ := j/(16:ℝ)^n

private theorem node_step (n j : ℕ) :
    |node (n+1) j - node n (j/16)| ≤ 1/(16:ℝ)^n := by
  have decomp : (j:ℝ)=16*(j/16:ℕ)+(j%16:ℕ) := by exact_mod_cast (Nat.div_add_mod j 16).symm
  have rem : (j%16:ℕ) ≤ (16:ℝ) := by exact_mod_cast (Nat.mod_lt j (by decide : 0<16)).le
  have eqn : node (n+1) j-node n (j/16)=(j%16:ℕ)/(16*(16:ℝ)^n) := by
    unfold node
    rw [pow_succ]
    rw [decomp]
    field_simp;ring
  rw [eqn,abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_right rem (by positivity : 0 ≤ (16:ℝ)^n)]

private noncomputable def index (n : ℕ) (t : ℝ) : Fin (16^n) :=
  ⟨min ⌊t*(16:ℝ)^n⌋₊ (16^n-1),lt_of_le_of_lt (min_le_right ..) (by have := (pow_pos (by decide : 0<16) n);omega)⟩

private theorem node_limit (t : ℝ) (ht : t ∈ Icc 0 1) :
    Tendsto (fun n => node n (index n t)) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/16:ℝ)) (by norm_num))
  intro n
  let b := (16:ℝ)^n
  have bp : 0 < b := by dsimp [b];positivity
  have den : ((16^n:ℕ):ℝ)=b := by simp [b]
  have jb : ((index n t:ℕ):ℝ) ≤ t*b := by
    exact (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le (mul_nonneg ht.1 bp.le))
  have bj : t*b ≤ (index n t:ℕ)+1 := by
    by_cases h : ⌊t*b⌋₊ ≤ 16^n-1
    · change t*b ≤ ((min ⌊t*b⌋₊ (16^n-1):ℕ):ℝ)+1
      rw [min_eq_left h];exact (Nat.lt_floor_add_one _).le
    · change t*b ≤ ((min ⌊t*b⌋₊ (16^n-1):ℕ):ℝ)+1
      rw [min_eq_right (le_of_not_ge h),Nat.cast_sub (by exact pow_pos (by decide : 0<16) n : 1 ≤ (16:ℕ)^n),den]
      norm_num;linarith [mul_le_mul_of_nonneg_right ht.2 bp.le]
  rw [Real.dist_eq]
  change |↑(index n t:ℕ)/b-t| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ bp).mpr jb)),div_pow,one_pow]
  change -(↑(index n t:ℕ)/b-t) ≤ 1/b
  apply (le_div_iff₀ bp).mpr
  rw [neg_sub,sub_mul,div_mul_cancel₀ _ bp.ne']
  linarith

private def parent {n : ℕ} (j : Fin (16^(n+1))) : Fin (16^n) :=
  ⟨j.val/16,(Nat.div_lt_iff_lt_mul (by decide : 0<16)).mpr (by simpa only [pow_succ] using j.isLt)⟩

/-- A continuous path is controlled on the closed interval, including 1,
by parent-to-child increments on the sixteen-adic grids. -/
theorem pathFromSubdivisions {E : Type*} [PseudoMetricSpace E] (f : ℝ → E)
    (hf : Continuous f) (u : ℝ) (hu : 0 ≤ u)
    (small : ∀ n (j : Fin (16^(n+1))), dist (f (node (n+1) j)) (f (node n (parent j))) ≤ u/(2:ℝ)^(n+1)) :
    ∀ t ∈ Icc (0:ℝ) 1, dist (f t) (f 0) ≤ u := by
  have allNodes (n : ℕ) (j : Fin (16^n)) : dist (f (node n j)) (f 0) ≤ u-u/(2:ℝ)^n := by
    induction n with
    | zero => have h : j.val=0 := by have := j.isLt;simp at this;omega
              simp [node,h]
    | succ n ih =>
      refine (dist_triangle _ (f (node n (parent j))) _).trans ((add_le_add (small n j) (ih (parent j))).trans ?_)
      apply le_of_eq
      rw [pow_succ,div_mul_eq_div_div];ring
  intro t ht
  have lim := (hf.continuousAt.tendsto.comp (node_limit t ht)).dist (tendsto_const_nhds (x:=f 0))
  exact le_of_tendsto' lim (fun n => (allNodes n (index n t)).trans (sub_le_self _ (div_nonneg hu (by positivity))))

/-- Countable union bound stated for real probabilities and summable costs. -/
private theorem countableCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℕ → Set Ω) (b : ℕ → ℝ) (pos : ∀ n, 0 ≤ b n) (sum : Summable b)
    (bound : ∀ n, P.real (S n) ≤ b n) : P.real (⋃ n, S n) ≤ ∑' n, b n := by
  rw [← ENNReal.toReal_ofReal (tsum_nonneg pos)]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
  exact (measure_iUnion_le S).trans (calc
      (∑' n, P (S n)) ≤ ∑' n, ENNReal.ofReal (b n) := ENNReal.tsum_le_tsum (fun n => by
        simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (bound n))
      _ = ENNReal.ofReal (∑' n, b n) := (ENNReal.ofReal_tsum_of_nonneg pos sum).symm)

/-- A moment estimate for single increments suffices to control a whole
continuous interval under any coupling. Neither independence nor a
maximal moment bound for the coupled path is assumed. -/
theorem continuousOscillation {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Ω → E)
    (paths : ∀ w, Continuous (fun s => X s w))
    (H u : ℝ) (hp : 0 ≤ H) (up : 0 < u)
    (inc : ∀ s t v : ℝ, 0 ≤ s → 0 ≤ t → 0 < v →
      P.real {w | v < dist (X t w) (X s w)} ≤ H*|t-s|^150/v^300) :
    P.real {w | ∃ t ∈ Icc (0:ℝ) 1, u < dist (X t w) (X 0 w)} ≤
      (2*16*2^300)*H/u^300 := by
  let D := 16*2^300*H/u^300
  have dp : 0 ≤ D := by dsimp [D];positivity
  let bad (n : ℕ) (j : Fin (16^(n+1))) := {w | u/(2:ℝ)^(n+1) <
    dist (X (node (n+1) j) w) (X (node n (parent j)) w)}
  have cover : {w | ∃ t ∈ Icc (0:ℝ) 1, u < dist (X t w) (X 0 w)} ⊆ ⋃ n, ⋃ j, bad n j := by
    intro w hw
    by_contra h
    simp only [Set.mem_iUnion,not_exists] at h
    obtain ⟨t,ht,far⟩ := hw
    exact (not_lt_of_ge (pathFromSubdivisions _ (paths w) u up.le
      (fun n j => le_of_not_gt (h n j)) t ht)) far
  have rate (n : ℕ) : P.real (⋃ j, bad n j) ≤ D*(1/2:ℝ)^n := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have each (j : Fin (16^(n+1))) : P.real (bad n j) ≤ H*(1/(16:ℝ)^n)^150/(u/(2:ℝ)^(n+1))^300 := by
      refine (inc _ _ _ (by unfold node;positivity) (by unfold node;positivity) (by positivity)).trans ?_
      gcongr
      exact node_step n j.val
    refine (Finset.sum_le_sum (fun j _ => each j)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    have rr : (16:ℝ)*2^300/16^150 ≤ 1/2 := by norm_num
    calc
      (16:ℝ)^(n+1)*(H*(1/16^n)^150/(u/2^(n+1))^300) =
          D*((16:ℝ)*2^300/16^150)^n := by
            dsimp [D];rw [pow_succ,pow_succ (2:ℝ) n]
            have swap (x : ℝ) (a b : ℕ) : (x^a)^b=(x^b)^a := by rw [← pow_mul,Nat.mul_comm, pow_mul]
            simp only [mul_pow,div_pow,one_pow]
            rw [swap 16 150 n,swap 2 300 n]
            simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_pow]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) rr n) dp
  have s := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  refine (measureReal_mono cover).trans ((countableCost P _ _ (fun _ => by positivity) (s.mul_left D) rate).trans ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  apply le_of_eq;dsimp [D];ring

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms gaussianLinearForm
#print axioms finiteSumEvenMoment
#print axioms testedIndependentSums
#print axioms continuousOscillation
end ORRW.Theorem11.Coupling
