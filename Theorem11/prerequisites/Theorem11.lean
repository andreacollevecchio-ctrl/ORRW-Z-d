import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Sym.Sym2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Probability.Variance
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Max

/-! Auxiliary deductions in the proof of Theorem 1.1 of ORRW.tex, at a5357f9.
The walk and the finite-horizon occupation estimate in Section 3 are inputs.
The estimates for the reinforced walk and the invariance principle are open
formalization tasks. The deductions here are valid for general processes. -/

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace ORRW.Theorem11

/-- A uniform bound on the finite-horizon Green sums yields simultaneous
almost-sure finiteness of visits to every cell. Independence is unnecessary. -/
theorem finiteVisitsOfGreenBound
    {Ω Cell : Type*} [MeasurableSpace Ω] [Countable Cell]
    (μ : Measure Ω) (Y : ℕ → Ω → Cell) (B : Cell → ℝ≥0∞)
    (hfinite : ∀ x, B x < ⊤)
    (hgreen : ∀ x (N : ℕ),
      ∑ j ∈ Finset.range N, μ {ω | Y j ω = x} ≤ B x) :
    ∀ᵐ ω ∂μ, ∀ x, {j : ℕ | Y j ω = x}.Finite := by
  apply ae_all_iff.mpr
  intro x
  have hsum : (∑' j : ℕ, μ {ω | Y j ω = x}) ≤ B x := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le (hgreen x)
  exact ae_finite_setOf_mem (μ := μ) (s := fun j => {ω | Y j ω = x})
    (lt_of_le_of_lt hsum (hfinite x)).ne

/-- Section 3.10: sampling the proposal chain at its strictly increasing
jump ticks preserves finite visits. A visit to a vertex visits its cell. -/
theorem jumpTransienceOfCellTransience
    {Ω Vertex Cell : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → Vertex) (π : Vertex → Cell) (τ : Ω → ℕ → ℕ)
    (hτ : ∀ᵐ ω ∂μ, StrictMono (τ ω))
    (hcell : ∀ᵐ ω ∂μ, ∀ x, {j : ℕ | π (X j ω) = x}.Finite) :
    ∀ᵐ ω ∂μ, ∀ v, {n : ℕ | X (τ ω n) ω = v}.Finite := by
  filter_upwards [hτ, hcell] with ω ht hc
  intro v
  have hpre := (hc (π v)).preimage ht.injective.injOn
  apply hpre.subset
  intro n hn
  exact congrArg π hn

/-- Section 2: the numerator bound used when conditioning on all initially
marked edges being open. In that application μ H = a ^ card H_edges > 0. -/
theorem conditioningBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A H : Set Ω) :
    μ (A ∩ H) / μ H ≤ μ A / μ H := by
  simp only [div_eq_mul_inv]
  exact mul_le_mul_right' (measure_mono (Set.inter_subset_left : A ∩ H ⊆ A)) _

/-- Section 3.4: the splice at N calls the smaller controller at a stage
at most N/4. k and b can be floor(sqrt N) and floor(k/20). -/
theorem spliceChildStage (b k N : ℕ) (hb : 20*b ≤ k) (hk : k*k ≤ N) :
    4 * (100*b^2) ≤ N := by
  calc
    4 * (100*b^2) = (20*b)*(20*b) := by ring
    _ ≤ k*k := Nat.mul_le_mul hb hb
    _ ≤ N := hk

/-- Section 3.10: trial horizons 4R² are strictly below the stage 100R². -/
theorem trialEarlier (R : ℕ) (hR : 0 < R) : 4*R^2 < 100*R^2 := by
  have h : 0 < R^2 := by positivity
  omega

/-- Section 4: deterministic interpolation between two observations of the
nondecreasing jump count. Taking u=k² and v=(k+1)² makes (v-u)/u → 0. -/
theorem clockSandwich (u t v cU cT cV θ ε : ℝ)
    (hut : u ≤ t) (htv : t ≤ v) (hc₁ : cU ≤ cT) (hc₂ : cT ≤ cV)
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (hU : |cU - θ*u| ≤ ε*u) (hV : |cV - θ*v| ≤ ε*v) :
    |cT - θ*t| ≤ ε*v + θ*(v-u) := by
  have hθu := mul_le_mul_of_nonneg_left hut hθ
  have hθv := mul_le_mul_of_nonneg_left htv hθ
  have hεv := mul_le_mul_of_nonneg_left (hut.trans htv) hε
  rw [abs_le] at hU hV ⊢
  constructor <;> linarith

/-- The annulus probability without radius errors has (1 + b)p = 1
with b = 2^(d-2). Its upper bound in dimensions d ≥ 4 is 1/5. -/
theorem annulusOneFifth (b p : ℝ) (hb : 4 ≤ b)
    (hp : 0 ≤ p) (heq : (1 + b) * p = 1) : p ≤ 1/5 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) hp]

/-- Section 3.3: the corrected inverse-square potential is superharmonic
for a radial step. After multiplying by r², put t = r^(-α), q = 2^α
and v = 1/q. The inequality on K is the margin chosen after the inward-crossing estimate.
The smallness condition follows by taking the starting radius large. -/
theorem radialBarrier (p t C K q v : ℝ) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hv : 0 ≤ v) (hvq : v ≤ q) (hsmall : K*q*t ≤ 1/2)
    (hp : p ≤ 1/5 + C*t)
    (hcredit : (15/4)*C ≤ K*((4/5)*q + (1/5)*v - 1)) :
    p*(4*(1 - K*q*t)) + (1-p)*((1 - K*v*t)/4) ≤ 1-K*t := by
  let A := 4*(1 - K*q*t)
  let B := (1 - K*v*t)/4
  have hz := mul_nonneg (mul_nonneg hK hv) ht
  have horder := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvq hK) ht
  have hgap₁ : 0 ≤ A-B := by dsimp [A, B]; linarith
  have hgap₂ : A-B ≤ 15/4 := by dsimp [A, B]; linarith
  have hprob : p-1/5 ≤ C*t := by linarith
  have hstep := mul_le_mul hprob hgap₂ hgap₁ (mul_nonneg hC ht)
  have hmargin := mul_le_mul_of_nonneg_right hcredit ht
  dsimp [A, B] at hstep
  nlinarith only [hstep, hmargin]

/-- How the two measure-theoretic deductions compose for the ORRW proof:
the sole occupation input is a uniform upper bound, finite for every cell.
The choice of jump times is allowed to depend on the entire sample. -/
theorem transienceFromTickGreen
    {Ω Vertex Cell : Type*} [MeasurableSpace Ω] [Countable Cell] (μ : Measure Ω)
    (X : ℕ → Ω → Vertex) (π : Vertex → Cell) (τ : Ω → ℕ → ℕ)
    (hτ : ∀ᵐ ω ∂μ, StrictMono (τ ω))
    (B : Cell → ℝ≥0∞) (hfinite : ∀ x, B x < ⊤)
    (hgreen : ∀ x (N : ℕ),
      ∑ j ∈ Finset.range N, μ {ω | π (X j ω) = x} ≤ B x) :
    ∀ᵐ ω ∂μ, ∀ v, {n : ℕ | X (τ ω n) ω = v}.Finite :=
  jumpTransienceOfCellTransience μ X π τ hτ
    (finiteVisitsOfGreenBound μ (fun j ω => π (X j ω)) B hfinite hgreen)

#print axioms annulusOneFifth
#print axioms radialBarrier
#print axioms transienceFromTickGreen

#print axioms finiteVisitsOfGreenBound
#print axioms jumpTransienceOfCellTransience
#print axioms conditioningBound
#print axioms spliceChildStage
#print axioms trialEarlier
#print axioms clockSandwich
/-! ## The stopped annulus comparison (proof of Lemma 3.2)
Time is elapsed time after the stopping start. Radii are in units of the annulus
radius r; the permitted radial error is z = r^(-0.01). Paths may be coupled
on an enlarged space. No conditioning on success of that coupling is used. -/

section Annulus
open ProbabilityTheory

/-- Independence of future proposals at a discrete stopping start, tested against
a stopped-history event H. The only independence input concerns deterministic
times and past-measurable tests. The event tested in the future can vary with n
as long as its probability p is common. -/
theorem freshAtStoppingHistory {Ω : Type*} [space : MeasurableSpace Ω]
    (μ : Measure Ω) (past : ℕ → MeasurableSpace Ω) (hle : ∀ n, past n ≤ space)
    (τ : Ω → ℕ) (H : Set Ω) (E : ℕ → Set Ω) (p : ℝ≥0∞)
    (hH : ∀ n, MeasurableSet[past n] (H ∩ {ω | τ ω = n}))
    (hE : ∀ n, MeasurableSet (E n))
    (hind : ∀ n A, MeasurableSet[past n] A → μ (A ∩ E n) = μ A * p) :
    μ (H ∩ {ω | ω ∈ E (τ ω)}) = μ H * p := by
  classical
  let S := fun n : ℕ => H ∩ {ω | τ ω = n}
  have hs : ∀ n, MeasurableSet (S n) := fun n => hle n _ (hH n)
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij (hi.2.symm.trans hj.2)
  have hall : H = ⋃ n, S n := by
    ext ω
    simp [S]
  have hstop : H ∩ {ω | ω ∈ E (τ ω)} = ⋃ n, S n ∩ E n := by
    ext ω
    simp [S]
  rw [hstop, measure_iUnion (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left)
    (fun n => (hs n).inter (hE n))]
  calc
    _ = ∑' n, μ (S n) * p := tsum_congr fun n => hind n (S n) (hH n)
    _ = (∑' n, μ (S n)) * p := ENNReal.tsum_mul_right
    _ = μ H * p := by conv_rhs => rw [hall, measure_iUnion hd hs]

/-- For d ≥ 4, optional stopping of the Brownian inverse-square potential
gives the input inequality hpot after denominators are cleared. S is the
starting radius. The enlarged radii are 1/2+z and 2+z. This calculation
bounds the overshoot error explicitly for all 0 ≤ z ≤ 1/10. -/
theorem brownianAnnulusPerturbation (z S b : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/10)
    (hS : 1-z ≤ S) (hb : 0 ≤ b)
    (hpot : b*S^2*((2+z)^2-(1/2+z)^2) ≤
      (1/2+z)^2*((2+z)^2-S^2)) : b ≤ 1/5+3*z := by
  have hspos : 0 ≤ S := by linarith
  have hs : (1-z)^2 ≤ S^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hS) (show 0 ≤ S+(1-z) by linarith)]
  have hzsq : z*z ≤ z/10 := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz')]
  have hA : (1/2+z)^2 ≤ 1/4+(11/10)*z := by nlinarith
  have hD : (2+z)^2-S^2 ≤ 3+6*z := by nlinarith
  have hR := mul_le_mul_of_nonneg_left hD (sq_nonneg (1/2+z))
  have hR' := mul_le_mul_of_nonneg_right hA (show 0 ≤ 3+6*z by linarith)
  have hL := mul_le_mul_of_nonneg_left (show 1-2*z ≤ S^2 by nlinarith [sq_nonneg z]) hb
  have hM := mul_nonneg (mul_nonneg hb (sq_nonneg S)) hz
  by_contra! h
  have hneg := mul_pos (sub_pos.mpr h) (show 0 < 1-2*z by linarith)
  nlinarith only [hpot,hR,hR',hL,hM,hneg,hzsq,hz]

/-- Successful inward crossing, with strict avoidance of the outer radius
through the hitting time and with the hit strictly before killing. -/
def inward (X : ℝ → ℝ) (stop horizon inner outer : ℝ) : Prop :=
  ∃ t, 0 ≤ t ∧ t ≤ horizon ∧ t < stop ∧ X t ≤ inner ∧
    ∀ s, 0 ≤ s → s ≤ t → X s < outer

/-- Brownian entrance before outer exit, up to m, with enlarged radii. -/
def brownianEntry (B : ℝ → ℝ) (m z : ℝ) : Prop :=
  ∃ t, 0 ≤ t ∧ t ≤ m ∧ B t ≤ 1/2+z ∧ ∀ s, 0 ≤ s → s ≤ t → B s < 2+z

/-- At an early successful hit use path comparison up to the hit. At a late
one the comparison is needed only at time m, still strictly before killing. -/
theorem earlyOrLate (X B : ℝ → ℝ) (stop T m z : ℝ) (hm : 0 ≤ m)
    (hclose : ∀ s, 0 ≤ s → s ≤ m → s < stop → B s ≤ X s + z)
    (hit : inward X stop T (1/2) 2) :
    brownianEntry B m z ∨ (m < T ∧ B m < 2+z) := by
  obtain ⟨t, ht, htT, hstop, hin, hout⟩ := hit
  by_cases h : t ≤ m
  · left
    refine ⟨t, ht, h, (hclose t ht h hstop).trans (by linarith), ?_⟩
    intro s hs hst
    exact lt_of_le_of_lt (hclose s hs (hst.trans h) (lt_of_le_of_lt hst hstop))
      (add_lt_add_right (hout s hs hst) z)
  · have hmt := lt_of_not_ge h
    exact Or.inr ⟨hmt.trans_le htT, lt_of_le_of_lt
      (hclose m hm le_rfl (hmt.trans hstop)) (add_lt_add_right (hout m hm hmt.le) z)⟩

/-- Conditional annulus transfer at a fixed history h, for mathlib's regular
conditional law. U records the coupled continuation, H the observed history.
In applications the three probabilistic inputs need only hold a.e. in h.
hclose is pointwise until failure; no good-event conditioning is assumed.
hentry and htail are Brownian marginal estimates, hbad the coupling error. -/
theorem conditionalAnnulusCrossing
    {Ω W Hist : Type*} [MeasurableSpace Ω] [MeasurableSpace Hist]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → W) (H : Ω → Hist) (h : Hist)
    (X B : W → ℝ → ℝ) (stop : W → ℝ) (bad : Set W)
    (T m z S b c₁ c₂ : ℝ) (hm : 0 ≤ m) (hz : 0 ≤ z) (hz' : z ≤ 1/10)
    (hS : 1-z ≤ S) (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpot : b*S^2*((2+z)^2-(1/2+z)^2) ≤ (1/2+z)^2*((2+z)^2-S^2))
    (hclose : ∀ w ∉ bad, ∀ s, 0 ≤ s → s ≤ m → s < stop w → B w s ≤ X w s + z)
    (hbad : condDistrib U H μ h bad ≤ ENNReal.ofReal (c₁*z))
    (hentry : condDistrib U H μ h {w | brownianEntry (B w) m z} ≤ ENNReal.ofReal b)
    (htail : condDistrib U H μ h {w | m < T ∧ B w m < 2+z} ≤ ENNReal.ofReal (c₂*z)) :
    condDistrib U H μ h {w | inward (X w) (stop w) T (1/2) 2} ≤
      ENNReal.ofReal (1/5+(3+c₁+c₂)*z) := by
  let K := condDistrib U H μ h
  let E : Set W := {w | brownianEntry (B w) m z}
  let L : Set W := {w | m < T ∧ B w m < 2+z}
  have incl : {w | inward (X w) (stop w) T (1/2) 2} ⊆ bad ∪ (E ∪ L) := by
    intro w hw
    by_cases hf : w ∈ bad
    · exact Or.inl hf
    · exact Or.inr (earlyOrLate _ _ _ _ _ _ hm (hclose w hf) hw)
  have hb' := brownianAnnulusPerturbation z S b hz hz' hS hb hpot
  calc
    _ ≤ K (bad ∪ (E ∪ L)) := measure_mono incl
    _ ≤ K bad + (K E + K L) := (measure_union_le _ _).trans
      (add_le_add_left (measure_union_le _ _) _)
    _ ≤ _ := add_le_add hbad (add_le_add (hentry.trans (ENNReal.ofReal_le_ofReal hb')) htail)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Compare the scale function in dimension n+2 with the one in dimension
four. Here x=outer/start and y=outer/inner. No dimension-dependent constant. -/
theorem annulusDimensionComparison (x y : ℝ) (hx : 1 ≤ x) (hy : x < y) (k : ℕ) :
    (x^(k+2)-1)*(y^2-1) ≤ (y^(k+2)-1)*(x^2-1) := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have inc : ∀ j : ℕ, x^(j+1)*(y+1) ≤ y^(j+1)*(x+1) := by
    intro j
    induction j with
    | zero => simp only [zero_add, pow_one]; nlinarith
    | succ j ih =>
      have step := mul_le_mul ih hy.le hx0 (mul_nonneg (pow_nonneg hy0 _) (by linarith : 0 ≤ x+1))
      simp only [pow_succ] at step ⊢
      linarith only [step]
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    have step := mul_le_mul_of_nonneg_right (inc (k+1))
      (mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ y-1 by linarith))
    rw [show k.succ + 2 = (k+2)+1 by omega, pow_succ x (k+2), pow_succ y (k+2)]
    nlinarith only [ih,step]

/-- Starting from the Brownian scale-function formula used in the paper,
derive the polynomial potential bound used below. Here d is the actual
dimension; dividing all three radii by r leaves both ratios unchanged. -/
theorem brownianScaleToPotential (d : ℕ) (hd : 4 ≤ d)
    (A S O x y b : ℝ) (hx : 1 ≤ x) (hy : x < y)
    (hs : x*S=O) (ha : y*A=O)
    (hscale : b*(y^(d-2)-1) ≤ x^(d-2)-1) :
    b*S^2*(O^2-A^2) ≤ A^2*(O^2-S^2) := by
  have hy' : 1 < y := lt_of_le_of_lt hx hy
  have pos : 0 < y^(d-2)-1 := sub_pos.mpr (one_lt_pow₀ hy' (by omega))
  have pos2 : 0 ≤ y^2-1 := by nlinarith [sq_nonneg (y-1)]
  have hdim := annulusDimensionComparison x y hx hy (d-4)
  rw [show d-4+2=d-2 by omega] at hdim
  have trans := (mul_le_mul_of_nonneg_right hscale pos2).trans hdim
  have h4 : b*(y^2-1) ≤ x^2-1 := by
    by_contra! hf
    have bad := mul_pos (sub_pos.mpr hf) pos
    nlinarith only [bad,trans]
  calc
    _ = (b*(y^2-1))*(S*A)^2 := by rw [← ha]; ring
    _ ≤ (x^2-1)*(S*A)^2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = _ := by rw [← hs]; ring

/-- The manuscript's formulation using the Brownian annulus scale function
and the fresh comparison. The actual and fresh paths need only agree within
e₁ strictly before stop. Only the fresh/Brownian error is charged as bad. -/
theorem annulusFromFreshComparison
    {Ω W Hist : Type*} [MeasurableSpace Ω] [MeasurableSpace Hist]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → W) (H : Ω → Hist) (h : Hist)
    (X F B : W → ℝ → ℝ) (stop : W → ℝ) (T m z S b e₁ e₂ c₁ c₂ : ℝ)
    (d : ℕ) (hd : 4 ≤ d) (hm : 0 ≤ m) (hz : 0 ≤ z) (hz' : z ≤ 1/10)
    (hS : 1-z ≤ S) (hS' : S ≤ 1+z) (hb : 0 ≤ b)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (herr : e₁+e₂ ≤ z)
    (hscale : b*(((2+z)/(1/2+z))^(d-2)-1) ≤ ((2+z)/S)^(d-2)-1)
    (htrack : ∀ w s, 0 ≤ s → s ≤ m → s < stop w → F w s ≤ X w s+e₁)
    (hgauss : condDistrib U H μ h {w | ∃ s, 0 ≤ s ∧ s ≤ m ∧ F w s+e₂ < B w s}
       ≤ ENNReal.ofReal (c₁*z))
    (hentry : condDistrib U H μ h {w | brownianEntry (B w) m z} ≤ ENNReal.ofReal b)
    (htail : condDistrib U H μ h {w | m < T ∧ B w m < 2+z} ≤ ENNReal.ofReal (c₂*z)) :
    condDistrib U H μ h {w | inward (X w) (stop w) T (1/2) 2} ≤
      ENNReal.ofReal (1/5+(3+c₁+c₂)*z) := by
  have hSpos : 0 < S := by linarith
  have hap : 0 < 1/2+z := by linarith
  have hOp : 0 < 2+z := by linarith
  have hx : 1 ≤ (2+z)/S := (one_le_div hSpos).mpr (by linarith)
  have hy : (2+z)/S < (2+z)/(1/2+z) :=
    div_lt_div_of_pos_left hOp hap (by linarith)
  have pot := brownianScaleToPotential d hd _ _ _ _ _ b hx hy
    (div_mul_cancel₀ _ hSpos.ne') (div_mul_cancel₀ _ hap.ne') hscale
  apply conditionalAnnulusCrossing μ U H h X B stop _ T m z S b c₁ c₂ hm hz hz'
    hS hb hc₁ hc₂ pot _ hgauss hentry htail
  intro w hw s hs hsm hstop
  have hBF : B w s ≤ F w s+e₂ := le_of_not_gt fun hh => hw ⟨s, hs, hsm, hh⟩
  linarith [htrack w s hs hsm hstop]

#print axioms annulusDimensionComparison
#print axioms brownianScaleToPotential
#print axioms annulusFromFreshComparison
#print axioms freshAtStoppingHistory
#print axioms brownianAnnulusPerturbation
#print axioms earlyOrLate
#print axioms conditionalAnnulusCrossing
end Annulus

/-! ## Finite-horizon covariance selection in Lemma 3.1
All estimates are on 0,…,N. Subtract the chord k ↦ (k/N) • V N and double
k modulo N. This avoids assuming a covariance limit beyond the available
horizon. The norm may be the operator norm. -/
section CovarianceSelection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_double (v : E) : ‖v+v‖ = 2*‖v‖ := by
  rw [← two_smul ℝ v, norm_smul]
  norm_num

/-- If D vanishes at the right endpoint, doubling k costs at most two
additivity errors, even when 2k lies outside the available horizon. -/
theorem wrappedDoubling (D : ℕ → E) (N k : ℕ) (hk : k ≤ N) (hN : D N = 0)
    (w : ℕ → ℝ) (hw : Monotone w) (hwn : ∀ i, 0 ≤ w i)
    (C : ℝ) (hC : 0 ≤ C)
    (hadd : ∀ i j, i+j ≤ N → ‖D (i+j)-D i-D j‖ ≤ C*w (i+j)) :
    ∃ j ≤ N, j ≤ k+k ∧ 2*‖D k‖ ≤ ‖D j‖ + 2*C*w (k+k) := by
  by_cases small : k+k ≤ N
  · refine ⟨k+k, small, le_rfl, ?_⟩
    have e := hadd k k small
    have id : D k + D k = D (k+k) - (D (k+k)-D k-D k) := by abel
    calc
      _ = ‖D k + D k‖ := (norm_double _).symm
      _ ≤ _ := by rw [id]; linarith [norm_sub_le (D (k+k)) (D (k+k)-D k-D k),
                                      mul_nonneg hC (hwn (k+k))]
  · let j := k+k-N
    let u := N-k
    have hu : k+u=N := by dsimp [u]; omega
    have hj : u+j=k := by dsimp [u,j]; omega
    have e₁ := hadd k u (by omega)
    have e₂ := hadd u j (by omega)
    rw [hu,hN] at e₁
    rw [hj] at e₂
    refine ⟨j, by dsimp [j]; omega, by dsimp [j]; omega, ?_⟩
    let a := D k-D u-D j
    let b := (0:E)-D k-D u
    have id : D k+D k = D j + (a-b) := by dsimp [a,b]; abel
    have ha : ‖a‖ ≤ C*w k := e₂
    have hb : ‖b‖ ≤ C*w N := e₁
    rw [← norm_double, id]
    linarith [norm_add_le (D j) (a-b), norm_sub_le a b,
      mul_le_mul_of_nonneg_left (hw (show k ≤ k+k by omega)) hC,
      mul_le_mul_of_nonneg_left (hw (show N ≤ k+k by omega)) hC]

/-- A finite maximum argument closes the recursion because w(2k)/w(k) < 2. -/
theorem chordEstimate (D : ℕ → E) (N : ℕ) (h₀ : D 0 = 0) (hN : D N = 0)
    (w : ℕ → ℝ) (hw : Monotone w) (hwn : ∀ i, 0 ≤ w i)
    (hwpos : ∀ i, i ≠ 0 → 0 < w i) (A C : ℝ) (hA : A < 2) (hC : 0 ≤ C)
    (hscale : ∀ i, w (i+i) = A*w i)
    (hadd : ∀ i j, i+j ≤ N → ‖D (i+j)-D i-D j‖ ≤ C*w (i+j)) :
    ∀ m ≤ N, ‖D m‖ ≤ (2*C*A/(2-A))*w m := by
  classical
  let f := fun i => ‖D i‖ / w i
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.range (N+1)) f
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
  have hbound (i : ℕ) (hi : i ≤ N) : ‖D i‖ ≤ f k * w i := by
    by_cases hz : i=0
    · subst i; rw [h₀,norm_zero]; exact mul_nonneg (div_nonneg (norm_nonneg _) (hwn _)) (hwn _)
    · exact (div_le_iff₀ (hwpos _ hz)).mp (hmax i (Finset.mem_range.mpr (by omega)))
  have hfk : 0 ≤ f k := div_nonneg (norm_nonneg _) (hwn _)
  have hA₀ : 0 ≤ A := by
    by_contra! hn
    have hneg := mul_neg_of_neg_of_pos hn (hwpos 1 (by decide))
    linarith [hscale 1,hwn (1+1)]
  have hpos : 0 < 2-A := by linarith
  have hc : f k ≤ 2*C*A/(2-A) := by
    by_cases hz : k=0
    · subst k; simp [f,h₀]; positivity
    · obtain ⟨j,hj,hj',hstep⟩ := wrappedDoubling D N k hkN hN w hw hwn C hC hadd
      have heq : f k*w k = ‖D k‖ := div_mul_cancel₀ _ (hwpos k hz).ne'
      have hrec := (hbound j hj).trans (mul_le_mul_of_nonneg_left (hw hj') hfk)
      rw [hscale] at hstep hrec
      apply (le_div_iff₀ hpos).mpr
      by_contra! hn
      have hn' := mul_lt_mul_of_pos_right hn (hwpos k hz)
      nlinarith only [hn',hstep,hrec,heq]
  intro m hm
  exact (hbound m hm).trans (mul_le_mul_of_nonneg_right hc (hwn _))

/-- The full deterministic covariance-selection step, for any normed real
space and 0<p<1. With Q=V N/N it gives ‖V m-mQ‖ ≤ const*m^p through N.
For p=.56, division by m gives precisely the rate m^(-.44) in Lemma 3.1. -/
theorem finiteHorizonCovariance (V : ℕ → E) (N : ℕ) (hN : N ≠ 0)
    (h₀ : V 0=0) (p C : ℝ) (hp : 0 < p) (hp' : p < 1) (hC : 0 ≤ C)
    (hadd : ∀ i j, i+j ≤ N → ‖V (i+j)-V i-V j‖ ≤ C*((i+j : ℕ) : ℝ)^p) :
    ∀ m ≤ N, ‖V m - ((m:ℝ)/N) • V N‖ ≤
      (2*C*(2:ℝ)^p/(2-(2:ℝ)^p)) * (m:ℝ)^p := by
  let D := fun k : ℕ => V k - ((k:ℝ)/N) • V N
  let w := fun k : ℕ => (k:ℝ)^p
  have hNR : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  have d₀ : D 0=0 := by simp [D,h₀]
  have dn : D N=0 := by simp [D,hNR]
  have hA : (2:ℝ)^p < 2 := by
    simpa using (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hp')
  apply chordEstimate D N d₀ dn w _ _ _ ((2:ℝ)^p) C hA hC _ _
  · intro a b hab
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hab) hp.le
  · intro i; exact Real.rpow_nonneg (by positivity) _
  · intro i hi; exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) _
  · intro i; dsimp [w]; push_cast
    rw [← two_mul, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  · intro i j hij
    have ident : D (i+j)-D i-D j = V (i+j)-V i-V j := by
      dsimp [D]; rw [Nat.cast_add,add_div,add_smul]; abel
    rw [ident]; exact hadd i j hij

#print axioms wrappedDoubling
#print axioms chordEstimate
#print axioms finiteHorizonCovariance
end CovarianceSelection

section GaussianErrors
open MeasureTheory Filter
open scoped Topology

/-- Removing Gaussian smoothing on both sides of a coupling costs the two
noise terms, plus the squared distance in the smoothed coupling. -/
theorem unsmoothSquaredDistance {E : Type*} [PseudoMetricSpace E]
    (x y x' y' : E) : dist x y ^ 2 ≤ 3 *
      (dist x x' ^ 2 + dist x' y' ^ 2 + dist y' y ^ 2) := by
  have ht := (dist_triangle x x' y).trans
    (add_le_add_left (dist_triangle x' y' y) _)
  have hsq := mul_self_le_mul_self dist_nonneg ht
  nlinarith [sq_nonneg (dist x x'-dist x' y'),
    sq_nonneg (dist x x'-dist y' y), sq_nonneg (dist x' y'-dist y' y)]

/-- The maximal-coupling mismatch step. W denotes the nonnegative distance
between the smoothed endpoints and vanishes off the mismatch event B.
Truncation gives a proof using only its 300th moment and P(B). -/
theorem mismatchMomentBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B : Set Ω) (hB : MeasurableSet B)
    (W : Ω → ℝ) (hW : ∀ x, 0 ≤ W x) (agree : ∀ x ∉ B, W x=0)
    (h₂ : Integrable (fun x => W x^2) μ)
    (h₃ : Integrable (fun x => W x^300) μ) (L : ℝ) (hL : 0 < L) :
    (∫ x, W x^2 ∂μ) ≤ μ.real B * L^2 + (L^298)⁻¹ * ∫ x, W x^300 ∂μ := by
  classical
  let g := B.indicator (fun _ : Ω => L^2)
  have hg : Integrable g μ := (integrable_const _).indicator hB
  have hpoint (x : Ω) : W x^2 ≤ g x + (L^298)⁻¹ * W x^300 := by
    by_cases hx : x ∈ B
    · simp only [g, Set.indicator_of_mem hx]
      by_cases small : W x ≤ L
      · have h := mul_self_le_mul_self (hW x) small
        nlinarith [mul_nonneg (inv_nonneg.mpr (pow_nonneg hL.le 298)) (pow_nonneg (hW x) 300)]
      · have hp : L^298 ≤ W x^298 := pow_le_pow_left₀ hL.le (le_of_not_ge small) _
        have he : W x^2 * L^298 ≤ W x^300 := by
          calc
            _ ≤ W x^2 * W x^298 := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
            _ = _ := by ring
        have hdiv := (le_div_iff₀ (pow_pos hL 298)).mpr he
        rw [div_eq_inv_mul] at hdiv
        linarith [sq_nonneg L]
    · simp [g,hx,agree x hx]
  have h := integral_mono h₂ (hg.add (h₃.const_mul _)) hpoint
  change (∫ x, W x^2 ∂μ) ≤ ∫ x, g x + (L^298)⁻¹ * W x^300 ∂μ at h
  rw [integral_add hg (h₃.const_mul (L^298)⁻¹), integral_const_mul] at h
  simpa [g,integral_indicator hB, setIntegral_const, smul_eq_mul] using h

/-- After writing x=m^(.018), the Bernstein tail multiplied by m^15
and the polynomial prefactor tends to zero. Any fixed prefactor power works. -/
theorem bernsteinTail (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun m : ℝ => m^a * Real.exp (-c * m^b)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a/b) c hc).comp
    (tendsto_rpow_atTop hb)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hm, show b*(a/b)=a by field_simp]

/-- The exponent in the manuscript's Bernstein estimate is at least
m^(.018)/2. This is the positive margin left after truncation. -/
theorem bernsteinExponent (m : ℝ) (hm : 1 ≤ m) :
    m^(0.018:ℝ)/2 ≤ m^(0.98:ℝ)/(m^(0.962:ℝ)+m^(0.96:ℝ)) := by
  have hm' : 0 < m := by linarith
  have hpow : m^(0.96:ℝ) ≤ m^(0.962:ℝ) := Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  apply (le_div_iff₀ (add_pos (Real.rpow_pos_of_pos hm' _) (Real.rpow_pos_of_pos hm' _))).mpr
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hm'.le (0.018:ℝ))
  have heq : m^(0.018:ℝ)*m^(0.962:ℝ)=m^(0.98:ℝ) := by
    rw [← Real.rpow_add hm']; norm_num
  nlinarith only [hmul,heq]

#print axioms unsmoothSquaredDistance
#print axioms mismatchMomentBound
#print axioms bernsteinTail
#print axioms bernsteinExponent
/-- Quantitative conversion used after maximal coupling of the smoothed laws.
Take L=k^.001. A mismatch probability at most A*k^(-.20) and a uniformly
bounded 300th moment give mean squared mismatch at most (A+B)*k^(-.19).
e is that second moment, and P and M are upper inputs to mismatchMomentBound. -/
theorem mismatchRate (k P M e A B : ℝ) (hk : 1 ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : P ≤ A*k^(-0.20:ℝ)) (hm : M ≤ B)
    (he : e ≤ P*(k^(0.001:ℝ))^2 + ((k^(0.001:ℝ))^298)⁻¹*M) :
    e ≤ (A+B)*k^(-0.19:ℝ) := by
  have hk' : 0 < k := by linarith
  have power (n : ℕ) : (k^(0.001:ℝ))^n = k^(0.001*(n:ℝ)) := by
    rw [Real.rpow_mul hk'.le,Real.rpow_natCast]
  have h₁ : k^(-0.20:ℝ)*(k^(0.001:ℝ))^2 ≤ k^(-0.19:ℝ) := by
    rw [power,← Real.rpow_add hk']
    apply Real.rpow_le_rpow_of_exponent_le hk
    norm_num
  have h₂ : ((k^(0.001:ℝ))^298)⁻¹ ≤ k^(-0.19:ℝ) := by
    rw [power,← Real.rpow_neg hk'.le]
    apply Real.rpow_le_rpow_of_exponent_le hk
    norm_num
  have hp' := mul_le_mul_of_nonneg_right hp (sq_nonneg (k^(0.001:ℝ)))
  have hm' := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (pow_nonneg (Real.rpow_nonneg hk'.le (0.001:ℝ)) 298))
  have hA' := mul_le_mul_of_nonneg_left h₁ hA
  have hB' := mul_le_mul_of_nonneg_right h₂ hB
  nlinarith only [he,hp',hm',hA',hB']

/-- Pathwise assembly of the final coupling. At each time compare the
original path to its replacement, then to the most recent block endpoint.
The grid may depend on the time; independent events are not required. -/
theorem pathErrorFromBlocks {E T I : Type*} [PseudoMetricSpace E]
    (X Y B : T → E) (grid : T → I) (y b : I → E)
    (splice walkOsc endpoints brownianOsc : ℝ)
    (hs : ∀ t, dist (X t) (Y t) ≤ splice)
    (hy : ∀ t, dist (Y t) (y (grid t)) ≤ walkOsc)
    (he : ∀ i, dist (y i) (b i) ≤ endpoints)
    (hb : ∀ t, dist (b (grid t)) (B t) ≤ brownianOsc) :
    ∀ t, dist (X t) (B t) ≤ splice + walkOsc + endpoints + brownianOsc := by
  intro t
  linarith [dist_triangle (X t) (Y t) (B t),
    dist_triangle (Y t) (y (grid t)) (B t),
    dist_triangle (y (grid t)) (b (grid t)) (B t), hs t,hy t,he (grid t),hb t]

#print axioms mismatchRate
#print axioms pathErrorFromBlocks

end GaussianErrors

section SpliceCovariance

open ProbabilityTheory
open scoped ProbabilityTheory RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Turn a pointwise splice on the good event into a mean squared endpoint error. -/
theorem spliceSecondMoment {X Y : Ω → ℝ} (h : MemLp (X-Y) 2 μ)
    (bad : Set Ω) (hb : MeasurableSet bad) (goodSize worstSize : ℝ)
    (good : ∀ x ∉ bad, |X x-Y x| ≤ goodSize)
    (worst : ∀ x ∈ bad, |X x-Y x| ≤ worstSize) :
    (∫ x, (X x-Y x)^2 ∂μ) ≤ goodSize^2 + μ.real bad * worstSize^2 := by
  classical
  let g := bad.indicator (fun _ : Ω => worstSize^2)
  have hg : Integrable g μ := (integrable_const _).indicator hb
  have hpt (x : Ω) : (X x-Y x)^2 ≤ goodSize^2 + g x := by
    by_cases hx : x ∈ bad
    · simp only [g,Set.indicator_of_mem hx]
      nlinarith [sq_abs (X x-Y x),sq_nonneg goodSize,
        mul_self_le_mul_self (abs_nonneg _) (worst x hx)]
    · simp [g,hx]
      nlinarith [sq_abs (X x-Y x),mul_self_le_mul_self (abs_nonneg _) (good x hx)]
  have hle := integral_mono h.integrable_sq ((integrable_const (goodSize^2)).add hg) hpt
  change (∫ x, (X x-Y x)^2 ∂μ) ≤ ∫ x, goodSize^2 + g x ∂μ at hle
  rw [integral_add (integrable_const _) hg] at hle
  simpa [g,integral_indicator hb,setIntegral_const,smul_eq_mul] using hle

omit [IsProbabilityMeasure μ] in
private theorem toLpNormSquare (f : Ω → ℝ) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- A coupling controls standard deviations by its *uncentred* mean squared
error, even when the two projected endpoints have different means. -/
theorem stddevSplice {X Y : Ω → ℝ} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    |Real.sqrt (variance X μ) - Real.sqrt (variance Y μ)| ≤
      Real.sqrt (∫ x, (X x-Y x)^2 ∂μ) := by
  let ctr (f : Ω → ℝ) := f - fun _ => ∫ x, f x ∂μ
  have cm (f : Ω → ℝ) (hf : MemLp f 2 μ) : MemLp (ctr f) 2 μ :=
    hf.sub (memLp_const _)
  have sd (f : Ω → ℝ) (hf : MemLp f 2 μ) :
      Real.sqrt (variance f μ) = ‖(cm f hf).toLp (ctr f)‖ := by
    rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable]
    change Real.sqrt (∫ x, (ctr f x)^2 ∂μ) = _
    rw [← toLpNormSquare _ (cm f hf), Real.sqrt_sq (norm_nonneg _)]
  have eqc : ctr X - ctr Y = ctr (X-Y) := by
    funext x
    change (X x - _) - (Y x - _) = (X x - Y x) - ∫ t, X t-Y t ∂μ
    rw [integral_sub (hx.integrable one_le_two) (hy.integrable one_le_two)]
    ring
  have e : (cm X hx).toLp (ctr X) - (cm Y hy).toLp (ctr Y) =
      (cm (X-Y) (hx.sub hy)).toLp (ctr (X-Y)) := by
    apply Lp.ext
    rw [← MemLp.toLp_sub]
    filter_upwards [((cm X hx).sub (cm Y hy)).coeFn_toLp,
      (cm (X-Y) (hx.sub hy)).coeFn_toLp] with x h₁ h₂
    rw [h₁,h₂,eqc]
  calc
    _ ≤ ‖(cm X hx).toLp (ctr X) - (cm Y hy).toLp (ctr Y)‖ := by
      rw [sd X hx,sd Y hy]
      exact abs_norm_sub_norm_le _ _
    _ = Real.sqrt (variance (X-Y) μ) := by rw [e,sd (X-Y) (hx.sub hy)]
    _ ≤ _ := Real.sqrt_le_sqrt (variance_le_expectation_sq (hx.sub hy).aestronglyMeasurable)

/-- In a restarted path the independent root suffix contributes its own
variance. This is the projected square-root covariance inequality before
normalization by the length. -/
theorem independentSpliceVariance {X U W : Ω → ℝ}
    (hx : MemLp X 2 μ) (hu : MemLp U 2 μ) (hw : MemLp W 2 μ)
    (hind : IndepFun U W μ) :
    |Real.sqrt (variance X μ) - Real.sqrt (variance U μ + variance W μ)| ≤
      Real.sqrt (∫ x, (X x-(U x+W x))^2 ∂μ) := by
  rw [← hind.variance_add hu hw]
  exact stddevSplice hx (hu.add hw)

/-- The spectral upper bound and the standard-deviation estimate give the
0.56 defect for each unit projection, by factoring a difference of squares. -/
theorem projectedCovarianceDefect (x y m C K : ℝ) (hm : 0 < m)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : |Real.sqrt x - Real.sqrt y| ≤ C*m^(0.06:ℝ))
    (size : Real.sqrt x + Real.sqrt y ≤ K * Real.sqrt m) :
    |x-y| ≤ (C*K)*m^(0.56:ℝ) := by
  have e : x-y = (Real.sqrt x-Real.sqrt y)*(Real.sqrt x+Real.sqrt y) := by
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy]
  rw [e,abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc
    _ ≤ (C*m^(0.06:ℝ))*(K*Real.sqrt m) :=
      mul_le_mul h size (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        ((abs_nonneg _).trans h)
    _ = _ := by
      rw [Real.sqrt_eq_rpow,show (0.56:ℝ)=0.06+1/2 by norm_num,Real.rpow_add hm]
      ring

#print axioms spliceSecondMoment
#print axioms stddevSplice
#print axioms independentSpliceVariance
#print axioms projectedCovarianceDefect

end SpliceCovariance

section BalancedCovariance

/-- Dividing the unnormalized standard-deviation bound by sqrt(m) produces
the summable correction m^(-0.44). -/
theorem normalizeSpliceVariance (v u m C : ℝ) (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hm : 0 < m) (h : |Real.sqrt v - Real.sqrt u| ≤ C*m^(0.06:ℝ)) :
    |Real.sqrt (v/m) - Real.sqrt (u/m)| ≤ C*m^(-(0.44:ℝ)) := by
  rw [Real.sqrt_div hv,Real.sqrt_div hu,← sub_div,abs_div,abs_of_pos (Real.sqrt_pos.2 hm)]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hm)).2
  convert h using 1
  rw [Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add hm]
  norm_num

/-- The normalized standard deviation of an independent sum lies between
the normalized standard deviations of the two pieces. -/
theorem sqrtWeightedBetween (a b s t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    min s t ≤ Real.sqrt ((a*s^2+b*t^2)/(a+b)) ∧
    Real.sqrt ((a*s^2+b*t^2)/(a+b)) ≤ max s t := by
  have hsum := add_pos ha hb
  have bound (x y : ℝ) (hx : 0 ≤ x) (hxs : x ≤ s) (hxt : x ≤ t)
      (hsy : s ≤ y) (hty : t ≤ y) :
      x ≤ Real.sqrt ((a*s^2+b*t^2)/(a+b)) ∧
      Real.sqrt ((a*s^2+b*t^2)/(a+b)) ≤ y := by
    have hlow : x^2 ≤ (a*s^2+b*t^2)/(a+b) := by
      apply (le_div_iff₀ hsum).2
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxs 2) ha.le,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxt 2) hb.le]
    have hhi : (a*s^2+b*t^2)/(a+b) ≤ y^2 := by
      apply (div_le_iff₀ hsum).2
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsy 2) ha.le,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hty 2) hb.le]
    constructor
    · simpa only [Real.sqrt_sq hx] using Real.sqrt_le_sqrt hlow
    · simpa only [Real.sqrt_sq (hs.trans hsy)] using Real.sqrt_le_sqrt hhi
  exact bound _ _ (le_min hs ht) (min_le_left ..) (min_le_right ..)
    (le_max_left ..) (le_max_right ..)

/-- Balanced halves accumulate a finite error independently of the horizon.
A is chosen so that the difference between the child and parent weights pays
for the error at this split. Only the terminal window is used as input. -/
theorem balancedSpectralWindow (s : ℕ → ℝ) (M N : ℕ) (hM : 2 ≤ M)
    (A C δ : ℝ) (hA : 0 ≤ A)
    (budget : C+A ≤ A*(3/4:ℝ)^(-(0.44:ℝ)))
    (leaf : ∀ n ≤ N, M ≤ 2*n → n ≤ M →
      |s n-1| ≤ δ-A*(n:ℝ)^(-(0.44:ℝ)))
    (step : ∀ n ≤ N, M < n →
      |s n-1| ≤ max |s (n/2)-1| |s (n-n/2)-1| + C*(n:ℝ)^(-(0.44:ℝ))) :
    ∀ n ≤ N, M ≤ 2*n → |s n-1| ≤ δ-A*(n:ℝ)^(-(0.44:ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hfloor
    by_cases small : n ≤ M
    · exact leaf n hn hfloor small
    have hnm : M < n := by omega
    have nh : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have child (j : ℕ) (hj : j < n) (hfj : M ≤ 2*j) (hsize : 4*j ≤ 3*n) :
        |s j-1| ≤ δ-A*(3/4:ℝ)^(-(0.44:ℝ))*(n:ℝ)^(-(0.44:ℝ)) := by
      have jpos : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have ratio : (j:ℝ) ≤ (3/4:ℝ)*n := by
        have hr : (4:ℝ)*j ≤ 3*n := by exact_mod_cast hsize
        linarith
      have hw := Real.rpow_le_rpow_of_nonpos jpos ratio (by norm_num : -(0.44:ℝ) ≤ 0)
      rw [Real.mul_rpow (by norm_num) nh.le] at hw
      have cost := mul_le_mul_of_nonneg_left hw hA
      linarith [ih j hj (le_trans hj.le hn) hfj]
    have c₁ := child (n/2) (by omega) (by omega) (by omega)
    have c₂ := child (n-n/2) (by omega) (by omega) (by omega)
    have cost := mul_le_mul_of_nonneg_right budget (Real.rpow_nonneg nh.le (-(0.44:ℝ)))
    linarith [step n hn hnm,max_le c₁ c₂]

/-- At normalized standard-deviation error 1/25 the variance lies strictly
inside the spectral interval required in the paper. -/
theorem varianceWindow (v : ℝ) (hv : 0 ≤ v) (h : |Real.sqrt v-1| ≤ 1/25) :
    0.9 ≤ v ∧ v ≤ 1.1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have lo : (24/25:ℝ) ≤ Real.sqrt v := by linarith
  have hi : Real.sqrt v ≤ (26/25:ℝ) := by linarith
  constructor
  · nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 24/25) lo 2, Real.sq_sqrt hv]
  · nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg v) hi 2, Real.sq_sqrt hv]

#print axioms normalizeSpliceVariance
#print axioms sqrtWeightedBetween
#print axioms balancedSpectralWindow
#print axioms varianceWindow

end BalancedCovariance

section ApplicationToProjections

open ProbabilityTheory

/-- At a successful synchronization cut the two translated fresh suffixes
have the same projected increment R. The two original paths can differ at
the endpoint only by their prefixes and their two splice errors. -/
theorem synchronizedTypeEndpoint (x y prefixX prefixY R D T : ℝ)
    (hx : |x-(prefixX+R)| ≤ D) (hy : |y-(prefixY+R)| ≤ D)
    (hp : |prefixX| ≤ T) (hq : |prefixY| ≤ T) : |x-y| ≤ 2*D+2*T := by
  rw [abs_le] at *
  constructor <;> linarith

/-- Combine a restart at the actual type with the replacement by a fixed
root type. The middle path can depend on the past. Independence is needed
only for the root suffix W and prefix U. -/
theorem rootRestartVariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X T U W : Ω → ℝ}
    (hx : MemLp X 2 μ) (ht : MemLp T 2 μ) (hu : MemLp U 2 μ) (hw : MemLp W 2 μ)
    (hind : IndepFun U W μ) (r t : ℝ)
    (restart : Real.sqrt (∫ x, (X x-T x)^2 ∂μ) ≤ r)
    (typeChange : Real.sqrt (∫ x, (T x-(U x+W x))^2 ∂μ) ≤ t) :
    |Real.sqrt (variance X μ)-Real.sqrt (variance U μ+variance W μ)| ≤ r+t := by
  have h₁ := (stddevSplice hx ht).trans restart
  have h₂ := (independentSpliceVariance ht hu hw hind).trans typeChange
  rw [abs_le] at *
  constructor <;> linarith

/-- The complete real-valued induction for a unit direction. It takes the
raw restart inequality, finite terminal-window estimates and an explicit
error budget. The output holds at every length in the indicated range. -/
theorem spectralBoundsFromSplices (V : ℕ → ℝ) (M N : ℕ) (hM : 2 ≤ M)
    (hV : ∀ n, 0 ≤ V n) (A C : ℝ) (hA : 0 ≤ A)
    (budget : C+A ≤ A*(3/4:ℝ)^(-(0.44:ℝ)))
    (leaf : ∀ n ≤ N, M ≤ 2*n → n ≤ M →
      |Real.sqrt (V n/n)-1| ≤ 1/25-A*(n:ℝ)^(-(0.44:ℝ)))
    (splice : ∀ i j, i+j ≤ N → 0 < i → 0 < j →
      |Real.sqrt (V (i+j))-Real.sqrt (V i+V j)| ≤ C*((i+j:ℕ):ℝ)^(0.06:ℝ)) :
    ∀ n ≤ N, M ≤ 2*n → 0.9 ≤ V n/n ∧ V n/n ≤ 1.1 := by
  let s (n : ℕ) := Real.sqrt (V n/n)
  have step (n : ℕ) (hn : n ≤ N) (hbig : M < n) :
      |s n-1| ≤ max |s (n/2)-1| |s (n-n/2)-1| + C*(n:ℝ)^(-(0.44:ℝ)) := by
    let i := n/2
    let j := n-n/2
    have hij : i+j=n := by dsimp [i,j]; omega
    have hip : 0 < i := by dsimp [i]; omega
    have hjp : 0 < j := by dsimp [j]; omega
    have hi : (0:ℝ) < i := by exact_mod_cast hip
    have hj : (0:ℝ) < j := by exact_mod_cast hjp
    have hr : (i:ℝ)+j=n := by exact_mod_cast hij
    have hp : (0:ℝ) < n := hr ▸ add_pos hi hj
    have hc := splice i j (hij ▸ hn) hip hjp
    rw [hij] at hc
    have err := normalizeSpliceVariance _ _ _ _ (hV n) (add_nonneg (hV i) (hV j)) hp hc
    have piece (k : ℕ) (hk : (0:ℝ) < k) : (k:ℝ)*s k^2=V k := by
      dsimp [s]
      rw [Real.sq_sqrt (div_nonneg (hV k) hk.le)]
      field_simp
    have bounds := sqrtWeightedBetween (i:ℝ) (j:ℝ) (s i) (s j) hi hj
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [piece i hi,piece j hj,hr] at bounds
    let D := max |s i-1| |s j-1|
    have li := abs_le.mp (show |s i-1| ≤ D from le_max_left ..)
    have lj := abs_le.mp (show |s j-1| ≤ D from le_max_right ..)
    have small : 1-D ≤ min (s i) (s j) := le_min (by linarith) (by linarith)
    have large : max (s i) (s j) ≤ 1+D := max_le (by linarith) (by linarith)
    change |s n-1| ≤ D + _
    change |s n-_| ≤ _ at err
    rw [abs_le] at err ⊢
    constructor <;> linarith [small.trans bounds.1,bounds.2.trans large]
  intro n hn hfloor
  have bound := balancedSpectralWindow s M N hM A C (1/25) hA budget leaf step n hn hfloor
  apply varianceWindow _ (div_nonneg (hV n) (Nat.cast_nonneg _))
  exact bound.trans (sub_le_self _ (mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

#print axioms synchronizedTypeEndpoint
#print axioms rootRestartVariance
#print axioms spectralBoundsFromSplices

end ApplicationToProjections

section TypeCoupling

open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Failure of all independent disjoint synchronization blocks has the
product probability, even though splice failure events need not be independent. -/
theorem noSynchronizedBlock {k : ℕ} (miss : Fin k → Set Ω) (ind : iIndepSet miss μ)
    (q : ℝ) (bound : ∀ b, μ.real (miss b) ≤ q) :
    μ.real (⋂ b, miss b) ≤ q^k := by
  have h : μ (⋂ b, miss b) = ∏ b, μ (miss b) := by
    simpa using ind.meas_biInter Finset.univ
  change (μ (⋂ b, miss b)).toReal ≤ _
  rw [h,ENNReal.toReal_prod]
  calc
    _ ≤ ∏ _b : Fin k, q := Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg)
      (fun b _ => bound b)
    _ = _ := by simp

/-- Apply deterministic-cut splice bounds for both starting types at
every candidate, before selecting a successful synchronization block. -/
theorem typeSpliceSecondMoment {k : ℕ} (miss f g : Fin k → Set Ω)
    (hm : ∀ b, MeasurableSet (miss b)) (hf : ∀ b, MeasurableSet (f b))
    (hg : ∀ b, MeasurableSet (g b)) (ind : iIndepSet miss μ)
    (q ε : ℝ) (block : ∀ b, μ.real (miss b) ≤ q)
    (fx : ∀ b, μ.real (f b) ≤ ε) (fy : ∀ b, μ.real (g b) ≤ ε)
    (X Y : Ω → ℝ) (hXY : MemLp (X-Y) 2 μ) (D T worst : ℝ)
    (maxSize : ∀ x, |X x-Y x| ≤ worst)
    (atCut : ∀ b x, x ∉ miss b → x ∉ f b → x ∉ g b →
      ∃ p₁ p₂ R : ℝ, |p₁| ≤ T ∧ |p₂| ≤ T ∧
        |X x-(p₁+R)| ≤ D ∧ |Y x-(p₂+R)| ≤ D) :
    (∫ x, (X x-Y x)^2 ∂μ) ≤ (2*D+2*T)^2 + (q^k + k*(2*ε))*worst^2 := by
  classical
  let bad := (⋂ b, miss b) ∪ ⋃ b, f b ∪ g b
  have measurable : MeasurableSet bad :=
    (MeasurableSet.iInter hm).union (MeasurableSet.iUnion (fun b => (hf b).union (hg b)))
  have good (x : Ω) (h : x ∉ bad) : |X x-Y x| ≤ 2*D+2*T := by
    have hn : ¬ ∀ b, x ∈ miss b := fun ha => h (Or.inl (Set.mem_iInter.mpr ha))
    obtain ⟨b,hb⟩ := Classical.not_forall.mp hn
    have he : x ∉ f b ∪ g b := fun he => h (Or.inr (Set.mem_iUnion.mpr ⟨b,he⟩))
    obtain ⟨p₁,p₂,R,h₁,h₂,hx,hy⟩ := atCut b x hb
      (fun hh => he (Or.inl hh)) (fun hh => he (Or.inr hh))
    exact synchronizedTypeEndpoint _ _ p₁ p₂ R D T hx hy h₁ h₂
  have sumBound : (∑ b, μ.real (f b ∪ g b)) ≤ ∑ _b : Fin k, (2*ε) := by
    apply Finset.sum_le_sum
    intro b _
    exact (measureReal_union_le _ _).trans (by linarith [fx b,fy b])
  have hb : μ.real bad ≤ q^k+k*(2*ε) := by
    have h₁ := noSynchronizedBlock miss ind q block
    have h₂ := (measureReal_iUnion_fintype_le (μ := μ) (fun b => f b ∪ g b)).trans sumBound
    dsimp [bad]
    apply (measureReal_union_le _ _).trans
    simpa using add_le_add h₁ h₂
  exact (spliceSecondMoment hXY bad measurable _ _ good (fun x _ => maxSize x)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hb (sq_nonneg worst)) _)

#print axioms noSynchronizedBlock
#print axioms typeSpliceSecondMoment

end TypeCoupling

section CommonCovariance

/-- In each unit direction the root covariance at N controls every smaller
length. Uniform raw restart and linear variance bounds yield a uniform
constant in the direction. This uses no change of matrix norm. -/
theorem commonProjectedCovariance {Dir : Type*} (V : Dir → ℕ → ℝ)
    (N : ℕ) (hN : N ≠ 0) (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (zero : ∀ e, V e 0=0) (pos : ∀ e n, 0 ≤ V e n)
    (linear : ∀ e n, n ≤ N → V e n ≤ K^2*n)
    (restart : ∀ e i j, i+j ≤ N → 0 < i → 0 < j →
      |Real.sqrt (V e (i+j))-Real.sqrt (V e i+V e j)| ≤ C*((i+j:ℕ):ℝ)^(0.06:ℝ)) :
    ∀ e m, m ≤ N → |V e m-((m:ℝ)/N)*V e N| ≤
      (2*(C*(2*K))*(2:ℝ)^(0.56:ℝ)/(2-(2:ℝ)^(0.56:ℝ)))*(m:ℝ)^(0.56:ℝ) := by
  intro e
  have add (i j : ℕ) (hn : i+j ≤ N) :
      ‖V e (i+j)-V e i-V e j‖ ≤ C*(2*K)*((i+j:ℕ):ℝ)^(0.56:ℝ) := by
    by_cases hi : i=0
    · subst i
      simpa [zero] using (mul_nonneg (mul_nonneg hC (mul_nonneg (by norm_num) hK))
        (Real.rpow_nonneg (Nat.cast_nonneg j) (0.56:ℝ)) : 0 ≤ C*(2*K)*(j:ℝ)^(0.56:ℝ))
    by_cases hj : j=0
    · subst j
      simpa [zero] using (mul_nonneg (mul_nonneg hC (mul_nonneg (by norm_num) hK))
        (Real.rpow_nonneg (Nat.cast_nonneg i) (0.56:ℝ)) : 0 ≤ C*(2*K)*(i:ℝ)^(0.56:ℝ))
    let m : ℝ := ((i+j:ℕ):ℝ)
    have mp : 0 < m := by dsimp [m]; exact_mod_cast (show 0 < i+j by omega)
    have size (x : ℝ) (hx : x ≤ K^2*m) : Real.sqrt x ≤ K*Real.sqrt m := by
      simpa only [Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK] using Real.sqrt_le_sqrt hx
    have hs₁ := size _ (linear e (i+j) hn)
    have hy : V e i+V e j ≤ K^2*m := by
      dsimp [m]
      push_cast
      linarith [linear e i (by omega),linear e j (by omega)]
    have hs₂ := size _ hy
    have h := projectedCovarianceDefect _ _ m C (2*K) mp (pos e _) (add_nonneg (pos e _) (pos e _))
      (restart e i j hn (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj)) (by linarith)
    simpa only [Real.norm_eq_abs,sub_sub] using h
  exact finiteHorizonCovariance (V e) N hN (zero e) _ _ (by norm_num) (by norm_num)
    (mul_nonneg hC (by positivity)) add

#print axioms commonProjectedCovariance

end CommonCovariance

section FixedWindow

open ProbabilityTheory

/-- At most n proposal coins can cause a discrepancy from the unreinforced
walk through n ticks. This bounds the normalized standard deviation uniformly
in the projection and starting type whenever the same bounds hold for them. -/
theorem finiteWindowPerturbation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n) (J a : ℝ) (hJ : 0 ≤ J) (ha : a ≤ 1)
    (X Y : Ω → ℝ) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (coin : Fin n → Set Ω) (meas : ∀ b, MeasurableSet (coin b))
    (rare : ∀ b, μ.real (coin b) ≤ 1-a) (agree : ∀ x, (∀ b, x ∉ coin b) → X x=Y x)
    (bound : ∀ x, |X x-Y x| ≤ 2*J*n) :
    |Real.sqrt (variance X μ/n)-Real.sqrt (variance Y μ/n)| ≤ 2*J*n*Real.sqrt (1-a) := by
  let bad := ⋃ b, coin b
  have prob : μ.real bad ≤ n*(1-a) := by
    apply (measureReal_iUnion_fintype_le (μ := μ) coin).trans
    simpa [mul_sub] using Finset.sum_le_sum (s := Finset.univ) (fun b _ => rare b)
  have hgood (x : Ω) (hout : x ∉ bad) : |X x-Y x| ≤ 0 := by
    rw [agree x (fun b hb => hout (Set.mem_iUnion.mpr ⟨b,hb⟩)),sub_self,abs_zero]
  have herr := spliceSecondMoment (hx.sub hy) bad (MeasurableSet.iUnion meas) 0 _ hgood
    (fun x _ => bound x)
  have cost := mul_le_mul_of_nonneg_right prob (sq_nonneg (2*J*n))
  have e : (∫ x, (X x-Y x)^2 ∂μ) ≤ ((2*J*n*Real.sqrt (1-a))*Real.sqrt n)^2 := by
    have id : ((2*J*n*Real.sqrt (1-a))*Real.sqrt n)^2 = (n*(1-a))*(2*J*n)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (sub_nonneg.mpr ha),Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [id]
    linarith
  have err := (stddevSplice hx hy).trans (Real.sqrt_le_sqrt e)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.sqrt_sq (by positivity)] at err
  rw [Real.sqrt_div (variance_nonneg _ _),Real.sqrt_div (variance_nonneg _ _),
    ← sub_div, abs_div,abs_of_pos (Real.sqrt_pos.2 hp)]
  exact (div_le_iff₀ (Real.sqrt_pos.2 hp)).2 err

#print axioms finiteWindowPerturbation

end FixedWindow

section QuantitativeSplice

/-- For the L² comparison the manuscript's m^(-200) is more than
sufficient. Already m^(-3) per candidate pays for k ≤ m trials and an
O(m) exceptional displacement. -/
theorem typeComparisonScale (m k p q D T J H v : ℝ) (hm : 1 ≤ m)
    (hk : 0 ≤ k) (hkm : k ≤ m)
    (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hp : p*m^3 ≤ 1) (hq : q*m^3 ≤ 1)
    (hd : D ≤ m^(0.06:ℝ)) (ht : T ≤ H*m^(0.06:ℝ))
    (estimate : v ≤ (2*D+2*T)^2+(q+k*(2*p))*(2*J*m)^2) :
    Real.sqrt v ≤ Real.sqrt ((2+2*H)^2+12*J^2)*m^(0.06:ℝ) := by
  have hmpos : 0 < m := by linarith
  have weight := Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 0.06)
  have hq₂ : q*m^2 ≤ 1 := by
    by_cases h : 0 ≤ q
    · nlinarith only [hq,mul_nonneg (mul_nonneg h (sq_nonneg m)) (sub_nonneg.mpr hm)]
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg m)]
  have hkp₂ : k*(p*m^2) ≤ 1 := by
    by_cases h : 0 ≤ p
    · nlinarith only [hp,mul_le_mul_of_nonneg_right hkm (mul_nonneg h (sq_nonneg m))]
    · nlinarith only [mul_nonpos_of_nonneg_of_nonpos hk
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg m))]
  have tail : (q+k*(2*p))*(2*J*m)^2 ≤ 12*J^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hq₂ (sq_nonneg J),
      mul_le_mul_of_nonneg_right hkp₂ (sq_nonneg J)]
  have g : 2*D+2*T ≤ (2+2*H)*m^(0.06:ℝ) := by linarith
  have gg := pow_le_pow_left₀ (by linarith : 0 ≤ 2*D+2*T) g 2
  have ww := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) weight 2
  have ss : 0 ≤ (2+2*H)^2+12*J^2 := by positivity
  have final : v ≤ (Real.sqrt ((2+2*H)^2+12*J^2)*m^(0.06:ℝ))^2 := by
    rw [mul_pow,Real.sq_sqrt ss]
    nlinarith only [estimate,tail,gg,mul_le_mul_of_nonneg_left ww
      (show 0 ≤ 12*J^2 by positivity)]
  simpa only [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hmpos.le _))]
    using Real.sqrt_le_sqrt final

#print axioms typeComparisonScale

end QuantitativeSplice

section ChoiceOfWindow

/-- A geometric budget exists for every fixed restart constant. -/
theorem spectralBudgetExists (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ C+A ≤ A*(3/4:ℝ)^(-(0.44:ℝ)) := by
  let b := (3/4:ℝ)^(-(0.44:ℝ))
  have hb : 1 < b := by
    dsimp [b]
    simpa using (Real.rpow_lt_rpow_of_neg (by norm_num : (0:ℝ) < 3/4)
      (by norm_num : (3/4:ℝ) < 1) (by norm_num : -(0.44:ℝ) < 0))
  refine ⟨C/(b-1),div_nonneg hC (by linarith),?_⟩
  change C+C/(b-1) ≤ C/(b-1)*b
  have h := div_mul_cancel₀ C (by linarith : b-1 ≠ 0)
  linarith

/-- A common small perturbation for the terminal window suffices, without
any dependence on the largest comparison length N. Here u is the normalized
unreinforced standard deviation and s its reinforced counterpart. -/
theorem terminalWindowMargin (s u A J M n a : ℝ) (hJ : 0 ≤ J)
    (hn : n ≤ M) (unreinforced : |u-1| ≤ 1/100)
    (perturbation : |s-u| ≤ 2*J*n*Real.sqrt (1-a))
    (chooseA : 2*J*M*Real.sqrt (1-a) ≤ 1/100)
    (chooseM : A*n^(-(0.44:ℝ)) ≤ 1/50) :
    |s-1| ≤ 1/25-A*n^(-(0.44:ℝ)) := by
  have small := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*J)) (Real.sqrt_nonneg (1-a))
  rw [abs_le] at unreinforced perturbation ⊢
  constructor <;> linarith

#print axioms spectralBudgetExists
#print axioms terminalWindowMargin

end ChoiceOfWindow

section RandomStartingType

/-- A restart can select its type using the past. For a finite set of types
one can use the sum of their unconditional second moments, at a cost of
at most the number of types. No conditional independence is needed here. -/
theorem selectedTypeSecondMoment {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (tag : Ω → I) (E : I → Ω → ℝ) (B : ℝ)
    (he : ∀ i, Integrable (fun x => (E i x)^2) μ)
    (hs : Integrable (fun x => (E (tag x) x)^2) μ)
    (bd : ∀ i, (∫ x, (E i x)^2 ∂μ) ≤ B) :
    (∫ x, (E (tag x) x)^2 ∂μ) ≤ Fintype.card I * B := by
  classical
  have hpt (x : Ω) : (E (tag x) x)^2 ≤ ∑ i, (E i x)^2 :=
    Finset.single_le_sum (f := fun i => (E i x)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (tag x))
  calc
    _ ≤ ∫ x, ∑ i, (E i x)^2 ∂μ :=
      integral_mono hs (integrable_finset_sum _ (fun i _ => he i)) hpt
    _ = ∑ i, ∫ x, (E i x)^2 ∂μ := integral_finset_sum _ (fun i _ => he i)
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum (fun i _ => bd i)
    _ = _ := by simp

#print axioms selectedTypeSecondMoment

end RandomStartingType

namespace ProposalArrays

open ProbabilityTheory
variable {G I L : Type*} [AddCommGroup G]

/-- The adjacency table is repeated at each lattice translate. An unused
label holds. A row records the proposed label and whether its coin is ≤ a. -/
abbrev Table (G I L : Type*) := I → L → Option (G × I)
abbrev Rows (I L : Type*) := I → L × Bool
abbrev Marks (G I : Type*) := Finset (Sym2 (G × I))

/-- Store previously crossed undirected edges in coordinates relative to
the present cell. After an accepted jump by d, subtract d at both ends. -/
noncomputable def localTick (T : Table G I L) (r : Rows I L) (i : I) (marks : Marks G I) :
    G × I × Marks G I := by
  classical
  exact match T i (r i).1 with
    | none => (0,i,marks)
    | some (d,j) =>
      let e : Sym2 (G × I) := s((0,i),(d,j))
      if e ∈ marks ∨ (r i).2 = true then
        (d,j,(insert e marks).image (Sym2.map (fun v : G × I => (v.1-d,v.2))))
      else (0,i,marks)

noncomputable def tick (T : Table G I L) (r : Rows I L)
    (s : G × I × Marks G I) : G × I × Marks G I :=
  let u := localTick T r s.2.1 s.2.2
  (s.1+u.1,u.2)

def translate (x : G) (s : G × I × Marks G I) : G × I × Marks G I := (x+s.1,s.2)

noncomputable def run (T : Table G I L) (s : G × I × Marks G I)
    (rows : List (Rows I L)) := rows.foldl (fun z r => tick T r z) s

theorem translatedRun (T : Table G I L) (x : G) (s : G × I × Marks G I)
    (rows : List (Rows I L)) : run T (translate x s) rows = translate x (run T s rows) := by
  induction rows generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have comm : tick T r (translate x s) = translate x (tick T r s) := by
      simp [tick,translate,add_assoc]
    change run T (tick T r (translate x s)) rs = translate x (run T (tick T r s) rs)
    rw [comm,ih]

theorem freshSuffixAgreement (T : Table G I L) (x y : G) (i : I)
    (rows : List (Rows I L)) :
    (run T (x,i,∅) rows).1-x = (run T (y,i,∅) rows).1-y ∧
    (run T (x,i,∅) rows).2 = (run T (y,i,∅) rows).2 := by
  have tr (z : G) : run T (z,i,∅) rows = translate z (run T (0,i,∅) rows) := by
    simpa [translate] using translatedRun T z (0,i,∅) rows
  rw [tr x,tr y]
  simp [translate]

/-- The forced row at a nonroot site names its parent edge and accepts even
when fresh. The forced row at the root is an unused label. -/
def ForcesParent (T : Table G I L) (root : I) (parent : I → I) (r : Rows I L) :=
  T root (r root).1 = none ∧ ∀ i, i ≠ root →
    ∃ d, T i (r i).1 = some (d,parent i) ∧ (r i).2 = true

theorem forcedTickType (T : Table G I L) (root : I) (parent : I → I)
    (fixes : parent root=root) (r : Rows I L) (force : ForcesParent T root parent r)
    (s : G × I × Marks G I) : (tick T r s).2.1 = parent s.2.1 := by
  classical
  rcases s with ⟨x,i,marks⟩
  by_cases h : i=root
  · subst i
    simp [tick,localTick,force.1,fixes]
  · obtain ⟨d,hd,hcoin⟩ := force.2 i h
    simp [tick,localTick,hd,hcoin]

theorem forcedBlockType (T : Table G I L) (root : I) (parent : I → I)
    (fixes : parent root=root) (s : G × I × Marks G I) (block : List (Rows I L))
    (force : ∀ r ∈ block, ForcesParent T root parent r) :
    (run T s block).2.1 = parent^[block.length] s.2.1 := by
  induction block generalizing s with
  | nil => rfl
  | cons r rs ih =>
    change (run T (tick T r s) rs).2.1 = parent^[rs.length+1] s.2.1
    rw [ih _ (fun t ht => force t (List.mem_cons_of_mem _ ht)),
      forcedTickType T root parent fixes r (force r (by simp)) s,Function.iterate_succ_apply]

/-- For a block as long as the tree height, all histories finish at the
root type. Fresh copies restarted there have identical relative prefixes
of every length under the same future rows. -/
theorem synchronizedFreshPaths (T : Table G I L) (root : I) (parent : I → I)
    (fixes : parent root=root) (s t : G × I × Marks G I) (block future : List (Rows I L))
    (force : ∀ r ∈ block, ForcesParent T root parent r)
    (height : ∀ i, parent^[block.length] i=root) :
    let u := run T s block
    let v := run T t block
    u.2.1=root ∧ v.2.1=root ∧ ∀ j,
      (run T (u.1,u.2.1,∅) (future.take j)).1-u.1 =
      (run T (v.1,v.2.1,∅) (future.take j)).1-v.1 := by
  dsimp only
  have hs := (forcedBlockType T root parent fixes s block force).trans (height _)
  have ht := (forcedBlockType T root parent fixes t block force).trans (height _)
  refine ⟨hs,ht,?_⟩
  intro j
  rw [hs,ht]
  exact (freshSuffixAgreement T _ _ root _).1

/-- Index the finite array by the disjoint union of the pastValue and suffix
ticks in their original order. Its iid law splits into the two product laws. -/
theorem splitArrayLaw {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (m n : ℕ) :
    MeasurePreserving (fun w : Fin m ⊕ Fin n → A =>
      ((fun i => w (.inl i)),(fun j => w (.inr j))))
      (Measure.pi (fun _ => ν))
      ((Measure.pi (fun _ : Fin m => ν)).prod (Measure.pi (fun _ : Fin n => ν))) :=
  measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ν)

theorem freshArrayLaw {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (ν : Measure A) [IsProbabilityMeasure ν] (m n : ℕ)
    (pastValue : (Fin m → A) → B) (rootPath : (Fin n → A) → C)
    (hp : Measurable pastValue) (hr : Measurable rootPath) :
    let μ := Measure.pi (fun _ : Fin m ⊕ Fin n => ν)
    let past := fun w : Fin m ⊕ Fin n → A => pastValue (fun i => w (.inl i))
    let suffix := fun w : Fin m ⊕ Fin n → A => rootPath (fun j => w (.inr j))
    IndepFun past suffix μ ∧ μ.map suffix = (Measure.pi (fun _ : Fin n => ν)).map rootPath := by
  let P := Measure.pi (fun _ : Fin m => ν)
  let Q := Measure.pi (fun _ : Fin n => ν)
  let μ := Measure.pi (fun _ : Fin m ⊕ Fin n => ν)
  let split := fun w : Fin m ⊕ Fin n → A => ((fun i => w (.inl i)),(fun j => w (.inr j)))
  have h : MeasurePreserving split μ (P.prod Q) := splitArrayLaw ν m n
  let l := Prod.fst ∘ split
  let r := Prod.snd ∘ split
  have ml : Measurable l := measurable_fst.comp h.measurable
  have mr : Measurable r := measurable_snd.comp h.measurable
  have pl : μ.map l = P := by
    rw [← Measure.map_map measurable_fst h.measurable,h.map_eq]
    simp [P,Q]
  have pr : μ.map r = Q := by
    rw [← Measure.map_map measurable_snd h.measurable,h.map_eq]
    simp [P,Q]
  have independent : IndepFun l r μ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map ml.aemeasurable mr.aemeasurable).2
    rw [pl,pr]
    exact h.map_eq
  constructor
  · exact independent.comp hp hr
  · change μ.map (rootPath ∘ r) = Q.map rootPath
    rw [← Measure.map_map hr mr,pr]

/-- Finite proposal labels and the acceptance bits give a finite row alphabet.
Thus any pastValue observable, and the entire fresh root path through the next
n ticks, are measurable without a separate path measurability assumption. -/
theorem concreteRootLaw [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {B : Type*} [MeasurableSpace B] [MeasurableSpace G]
    (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (root : I)
    (m n : ℕ) (past : (Fin m → Rows I L) → B) :
    let walk := fun (z : Fin n → Rows I L) (t : Fin (n+1)) =>
      (run T (0,root,∅) ((List.ofFn z).take t.val)).1
    let μ := Measure.pi (fun _ : Fin m ⊕ Fin n => ν)
    let pastValue := fun w : Fin m ⊕ Fin n → Rows I L => past (fun i => w (.inl i))
    let suffix := fun w : Fin m ⊕ Fin n → Rows I L => walk (fun j => w (.inr j))
    IndepFun pastValue suffix μ ∧ μ.map suffix = (Measure.pi (fun _ : Fin n => ν)).map walk := by
  exact freshArrayLaw ν m n past (fun (z : Fin n → Rows I L) (t : Fin (n+1)) =>
    (run T (0,root,∅) ((List.ofFn z).take t.val)).1) (measurable_of_countable _) (measurable_of_countable _)

/-- One concrete tick has independent rows, with a uniform label and an
independent Bernoulli(a) acceptance bit in each row. -/
noncomputable def tickLaw (I L : Type*) [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] (a : ℝ≥0∞) (ha : a ≤ 1) : Measure (Rows I L) :=
  Measure.pi (fun _ : I => (PMF.uniformOfFintype L).toMeasure.prod (PMF.bernoulli a ha).toMeasure)

instance tickLawProbability [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    (a : ℝ≥0∞) (ha : a ≤ 1) : IsProbabilityMeasure (tickLaw I L a ha) := by
  unfold tickLaw
  infer_instance

def forcingRows (label : I → L) : Set (Rows I L) :=
  Set.pi Set.univ (fun i => ({label i} : Set L) ×ˢ ({true} : Set Bool))

omit [AddCommGroup G] in
theorem forcingRowsWork (T : Table G I L) (root : I) (parent : I → I) (label : I → L)
    (hold : T root (label root)=none)
    (edge : ∀ i, i ≠ root → ∃ d, T i (label i)=some (d,parent i))
    (r : Rows I L) (hr : r ∈ forcingRows label) : ForcesParent T root parent r := by
  have atRow (i : I) : (r i).1 = label i ∧ (r i).2=true := hr i (Set.mem_univ _)
  constructor
  · simpa only [(atRow root).1] using hold
  · intro i h
    obtain ⟨d,hd⟩ := edge i h
    exact ⟨d,(atRow i).1 ▸ hd,(atRow i).2⟩

theorem forcingBlockMass [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (label : I → L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (h : ℕ) :
    (Measure.pi (fun _ : Fin h => tickLaw I L a ha))
      (Set.pi Set.univ (fun _ => forcingRows label)) =
      (((Fintype.card L : ℝ≥0∞)⁻¹*a)^Fintype.card I)^h := by
  have oneTick : tickLaw I L a ha (forcingRows label) =
      ((Fintype.card L : ℝ≥0∞)⁻¹*a)^Fintype.card I := by
    unfold tickLaw forcingRows
    rw [Measure.pi_pi]
    simp only [Measure.prod_prod,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply,PMF.bernoulli_apply,Bool.cond_true,Finset.prod_const,Finset.card_univ]
  rw [Measure.pi_pi]
  simp [oneTick]

section FiniteType

variable [Fintype I] [Nonempty I] [Fintype L] [Nonempty L]

/-- The expectation of f after one uniformly chosen proposal label. -/
noncomputable def avg (f : L → ℝ) : ℝ := (∑ l, f l) / Fintype.card L

private theorem cardPos (A : Type*) [Fintype A] [Nonempty A] : (0:ℝ) < Fintype.card A := by
  exact_mod_cast Fintype.card_pos

private theorem avg_const (c : ℝ) : avg (fun _ : L => c) = c := by
  simp [avg,ne_of_gt (cardPos L)]

omit [Nonempty L] in
private theorem avg_add (f g : L → ℝ) :
    avg (fun l => f l+g l) = avg f+avg g := by
  simp only [avg,Finset.sum_add_distrib,add_div]

omit [Nonempty L] in
private theorem avg_sub (f g : L → ℝ) :
    avg (fun l => f l-g l) = avg f-avg g := by
  simp only [avg,Finset.sum_sub_distrib,sub_div]

private theorem avg_mono {f g : L → ℝ} (h : ∀ l, f l ≤ g l) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun l _ => h l)) (cardPos L).le

noncomputable def transition (next : I → L → I) (f : I → ℝ) (i : I) :=
  avg (fun l => f (next i l))

omit [Nonempty I] in
/-- Reversal of each labelled oriented edge preserves counting measure.
This includes the unused labels, treated as loops. -/
theorem stationaryCounting (next : I → L → I) (rev : I × L ≃ I × L)
    (reverseType : ∀ p : I × L, (rev p).1=next p.1 p.2) (f : I → ℝ) :
    ∑ i, transition next f i = ∑ i, f i := by
  have e := rev.sum_comp (fun p : I × L => f p.1)
  simp only [reverseType,Fintype.sum_prod_type] at e
  unfold transition avg
  rw [← Finset.sum_div,e]
  simp [← Finset.mul_sum,ne_of_gt (cardPos L)]

omit [Nonempty I] [Nonempty L] in
/-- An antisymmetric projected displacement has zero total drift. -/
theorem driftSumZero (d : I → L → ℝ) (rev : I × L ≃ I × L)
    (reverseStep : ∀ p : I × L, d (rev p).1 (rev p).2 = -d p.1 p.2) :
    ∑ i, avg (d i) = 0 := by
  have e := rev.sum_comp (fun p : I × L => d p.1 p.2)
  simp only [reverseStep,Fintype.sum_prod_type,Finset.sum_neg_distrib] at e
  unfold avg
  rw [← Finset.sum_div,show (∑ i, ∑ l, d i l)=0 by linarith,zero_div]

omit [Fintype I] [Nonempty I] in
/-- A transition average equal to a global maximum forces equality at each
possible next type, including on the selected edge towards the root. -/
private theorem harmonicMaximum (next : I → L → I) (f : I → ℝ) (i : I)
    (harm : transition next f i=f i) (maximum : ∀ j, f j ≤ f i) (l : L) :
    f (next i l)=f i := by
  apply le_antisymm (maximum _)
  by_contra! hlt
  have hs : (∑ t, f (next i t)) < ∑ _t : L, f i := Finset.sum_lt_sum
    (fun j _ => maximum _) ⟨l,Finset.mem_univ _,hlt⟩
  have h := div_lt_div_of_pos_right hs (cardPos L)
  change transition next f i < avg (fun _ : L => f i) at h
  rw [harm,avg_const] at h
  exact (lt_irrefl _ h)

theorem harmonicConstant (next : I → L → I) (root : I) (parent : I → I) (H : ℕ)
    (edge : ∀ i, ∃ l, next i l=parent i) (height : ∀ i, parent^[H] i=root)
    (f : I → ℝ) (harm : ∀ i, transition next f i=f i) : ∀ i, f i=f root := by
  classical
  have peak (g : I → ℝ) (hg : ∀ i, transition next g i=g i) : ∀ i, g i ≤ g root := by
    obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
    have walk (n : ℕ) : g (parent^[n] u)=g u := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨l,hl⟩ := edge (parent^[n] u)
        rw [← hl,harmonicMaximum next g _ (hg _) (fun j => (hu j (by simp)).trans_eq ih.symm) l,ih]
    intro i
    simpa [height] using (hu i (by simp)).trans_eq (walk H).symm
  have neg : ∀ i, transition next (fun j => -f j) i = -f i := by
    intro i
    simpa only [transition,avg,Finset.sum_neg_distrib,neg_div] using congrArg Neg.neg (harm i)
  intro i
  exact le_antisymm (peak f harm i) (by simpa using peak (fun j => -f j) neg i)

omit [Nonempty L] in
/-- The finite Poisson equation. Add the total of f as a constant to I-P
to kill its constant kernel, and use finite-dimensional surjectivity. -/
theorem solvePoisson (next : I → L → I)
    (stationary : ∀ f : I → ℝ, ∑ i, transition next f i=∑ i, f i)
    (root : I) (constants : ∀ f : I → ℝ, (∀ i, transition next f i=f i) → ∀ i, f i=f root)
    (b : I → ℝ) (zeroMean : ∑ i, b i=0) :
    ∃ f : I → ℝ, ∀ i, f i-transition next f i=b i := by
  let D : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun f i => f i-transition next f i + ∑ j, f j
      map_add' := by
        intro f g
        funext i
        simp only [Pi.add_apply,transition,avg_add,Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c f
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,transition,avg,← Finset.mul_sum]
        ring }
  have sumD (f : I → ℝ) : ∑ i, D f i = (Fintype.card I:ℝ)*∑ i, f i := by
    change (∑ i, (f i-transition next f i + ∑ j, f j)) = _
    simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,stationary]
  have inj : Function.Injective D := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply LinearMap.ker_eq_bot'.2
    intro f hf
    have z : ∑ i, f i=0 := by
      have h := sumD f
      rw [hf] at h
      simpa [ne_of_gt (cardPos I)] using h.symm
    have hc := constants f (fun i => by
      have h := congrFun hf i
      change f i-transition next f i + ∑ j, f j=0 at h
      linarith)
    have hr : f root=0 := by
      have eqs : (∑ i, f i) = ∑ _i : I, f root := Finset.sum_congr rfl (fun i _ => hc i)
      rw [z] at eqs
      simpa [ne_of_gt (cardPos I)] using eqs.symm
    funext i
    exact (hc i).trans hr
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj b
  have z : ∑ i, f i=0 := by
    have h := sumD f
    rw [hf,zeroMean] at h
    simpa [ne_of_gt (cardPos I)] using h.symm
  refine ⟨f,fun i => ?_⟩
  have h := congrFun hf i
  change f i-transition next f i + ∑ j, f j = b i at h
  linarith

end FiniteType

section PeriodicMoments

variable [Fintype I] [Nonempty I] [Fintype L] [Nonempty L]

/-- At a=1 the proposed label at the current type is uniform at every
tick. Hold labels have zero displacement and keep the current type. -/
noncomputable def K (next : I → L → I) (d : I → L → ℝ) (f : ℝ → I → ℝ)
    (x : ℝ) (i : I) := avg (fun l => f (x+d i l) (next i l))

noncomputable def expectation (next : I → L → I) (d : I → L → ℝ) :
    ℕ → (ℝ → I → ℝ) → ℝ → I → ℝ
  | 0,f => f
  | n+1,f => K next d (expectation next d n f)

omit [Fintype I] [Nonempty I] in
private theorem evolveLinear (next : I → L → I) (d : I → L → ℝ)
    (f : ℝ → I → ℝ) (c : ℝ)
    (step : ∀ x i, K next d f x i=f x i+c) (n : ℕ) (x : ℝ) (i : I) :
    expectation next d n f x i = f x i+n*c := by
  induction n generalizing x i with
  | zero => simp [expectation]
  | succ n ih =>
    simp only [expectation,K,ih,avg_add,avg_const,Nat.cast_succ]
    have h := step x i
    unfold K at h
    linarith

omit [Fintype I] [Nonempty I] in
private theorem expectationMono (next : I → L → I) (d : I → L → ℝ)
    (n : ℕ) {f g : ℝ → I → ℝ} (h : ∀ x i, f x i ≤ g x i) :
    ∀ x i, expectation next d n f x i ≤ expectation next d n g x i := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun x i => avg_mono (fun l => ih _ _)

omit [Fintype I] [Nonempty I] [Nonempty L] in
private theorem expectationAdd (next : I → L → I) (d : I → L → ℝ)
    (n : ℕ) (f g : ℝ → I → ℝ) (x : ℝ) (i : I) :
    expectation next d n (fun y j => f y j+g y j) x i =
      expectation next d n f x i+expectation next d n g x i := by
  induction n generalizing x i with
  | zero => rfl
  | succ n ih => simp only [expectation,K,ih,avg_add]

omit [Fintype I] [Nonempty I] in
private theorem expectationConst (next : I → L → I) (d : I → L → ℝ)
    (n : ℕ) (c x : ℝ) (i : I) : expectation next d n (fun _ _ => c) x i=c := by
  induction n generalizing x i with
  | zero => rfl
  | succ n ih => simp only [expectation,K,ih,avg_const]

omit [Fintype I] [Nonempty I] [Nonempty L] in
private theorem expectationMul (next : I → L → I) (d : I → L → ℝ)
    (n : ℕ) (c : ℝ) (f : ℝ → I → ℝ) (x : ℝ) (i : I) :
    expectation next d n (fun y j => c*f y j) x i = c*expectation next d n f x i := by
  induction n generalizing x i with
  | zero => rfl
  | succ n ih =>
    simp only [expectation,K,ih,avg,← Finset.mul_sum]
    ring

omit [Nonempty I] in
private theorem boundedFunction (f : I → ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, |f i| ≤ B := by
  refine ⟨∑ j, |f j|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro i
  exact Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- Two Poisson equations yield correctors for the coordinate and for its
conditional squared increment. Both are functions on the finite type set. -/
theorem periodicCorrectors (next : I → L → I) (d : I → L → ℝ)
    (rev : I × L ≃ I × L) (rt : ∀ p : I × L, (rev p).1=next p.1 p.2)
    (rd : ∀ p : I × L, d (rev p).1 (rev p).2 = -d p.1 p.2)
    (root : I) (parent : I → I) (height : ℕ) (edge : ∀ i, ∃ l, next i l=parent i)
    (reach : ∀ i, parent^[height] i=root) :
    ∃ (χ h : I → ℝ) (γ : ℝ), 0 ≤ γ ∧
      (∀ i, avg (fun l => d i l+χ (next i l)-χ i)=0) ∧
      (∀ i, avg (fun l => (d i l+χ (next i l)-χ i)^2)+transition next h i=h i+γ) ∧
      γ=avg (fun i => avg (fun l => (d i l+χ (next i l)-χ i)^2)) := by
  have poisson := solvePoisson next (stationaryCounting next rev rt) root
    (harmonicConstant next root parent height edge reach)
  obtain ⟨χ,hχ⟩ := poisson _ (driftSumZero d rev rd)
  let v := fun i => avg (fun l => (d i l+χ (next i l)-χ i)^2)
  let γ := avg v
  have vn : ∀ i, 0 ≤ v i := fun i => by
    simpa only [avg_const] using (avg_mono (fun l => sq_nonneg (d i l+χ (next i l)-χ i)))
  have gn : 0 ≤ γ := by simpa only [avg_const] using avg_mono vn
  have z : (∑ i, (v i-γ))=0 := by
    simp [γ,avg,Finset.sum_sub_distrib]
    field_simp [ne_of_gt (cardPos I)]
  obtain ⟨h,hh⟩ := poisson _ z
  refine ⟨χ,h,γ,gn,?_,?_,rfl⟩
  · intro i
    rw [avg_sub,avg_add,avg_const]
    change avg (d i)+transition next χ i-χ i=0
    linarith [hχ i]
  · intro i
    change v i+transition next h i=h i+γ
    linarith [hh i]

omit [Fintype I] [Nonempty I] in
/-- The corrected coordinate has mean zero. Its squared expectation differs
from nγ by at most twice the uniform size of the second corrector. -/
theorem correctedMoments (next : I → L → I) (d : I → L → ℝ) (χ h : I → ℝ) (γ B : ℝ)
    (drift : ∀ i, avg (fun l => d i l+χ (next i l)-χ i)=0)
    (bracket : ∀ i, avg (fun l => (d i l+χ (next i l)-χ i)^2)+transition next h i=h i+γ)
    (hb : ∀ j, |h j| ≤ B) (n : ℕ) (i : I) :
    let F := fun x j => x+χ j-χ i
    expectation next d n F 0 i=0 ∧
      |expectation next d n (fun x j => (F x j)^2) 0 i-n*γ| ≤ 2*B := by
  let F := fun (x : ℝ) j => x+χ j-χ i
  let η := fun j l => d j l+χ (next j l)-χ j
  have jump (x : ℝ) (j : I) (l : L) : F (x+d j l) (next j l)=F x j+η j l := by
    dsimp [F,η]; ring
  have first (x : ℝ) (j : I) : K next d F x j=F x j+0 := by
    simp only [K,jump,avg_add,avg_const,η,drift,add_zero]
  have e₁ := evolveLinear next d F 0 first n 0 i
  let H := fun x j => (F x j)^2+h j
  have second (x : ℝ) (j : I) : K next d H x j=H x j+γ := by
    have expand (l : L) : H (x+d j l) (next j l) =
        ((F x j)^2+2*F x j*η j l)+(η j l)^2+h (next j l) := by
      simp only [H,jump]; ring
    have hm : avg (fun l => 2*F x j*η j l)=(2*F x j)*avg (η j) := by
      simp only [avg,← Finset.mul_sum]; ring
    simp only [K,expand,avg_add,avg_const,hm]
    have z : avg (η j)=0 := drift j
    change ((F x j)^2+2*F x j*avg (η j))+avg (fun l => (η j l)^2)+transition next h j =
      (F x j)^2+h j+γ
    rw [z]; linarith [bracket j]
  have e₂ := evolveLinear next d H γ second n 0 i
  change expectation next d n (fun x j => (F x j)^2+h j) 0 i = _ at e₂
  rw [expectationAdd] at e₂
  have hi := abs_le.mp (hb i)
  have low := expectationMono next d n (fun (_ : ℝ) j => (abs_le.mp (hb j)).1) 0 i
  have high := expectationMono next d n (fun (_ : ℝ) j => (abs_le.mp (hb j)).2) 0 i
  rw [expectationConst] at low high
  simp only [H,F,zero_add,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at e₂
  refine ⟨by simpa [F] using e₁,?_⟩
  change |expectation next d n (fun x j => (F x j)^2) 0 i - _| ≤ _
  rw [abs_le]; constructor <;> linarith

end PeriodicMoments

section RawVariance
variable [Fintype I] [Nonempty I] [Fintype L] [Nonempty L]

set_option maxHeartbeats 700000 in
omit [Fintype I] [Nonempty I] in
/-- Transfer the corrected second moment to the variance of the actual
displacement. The constants B and D control, respectively, the bracket
corrector and the change of coordinate at the endpoints. -/
theorem rawVarianceRate (next : I → L → I) (d : I → L → ℝ)
    (χ : I → ℝ) (γ B D : ℝ) (hB : 0 ≤ B)
    (shift : ∀ j i, |χ j-χ i| ≤ D) (n : ℕ) (hn : 1 ≤ n) (i : I)
    (mean : expectation next d n (fun x j => x+χ j-χ i) 0 i=0)
    (moment : |expectation next d n (fun x j => (x+χ j-χ i)^2) 0 i-n*γ| ≤ 2*B) :
    let V := expectation next d n (fun x _ => x^2) 0 i -
      (expectation next d n (fun x _ => x) 0 i)^2
    |V/n-γ| ≤ (γ+4*B+3*D^2)/Real.sqrt n := by
  let R := Real.sqrt n
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have one : (1:ℝ) ≤ R := by
    simpa [R] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have rp : 0 < R := by linarith
  have r2 : R^2=n := Real.sq_sqrt np.le
  let F := fun (x : ℝ) j => x+χ j-χ i
  let P := fun (f : ℝ → I → ℝ) => expectation next d n f 0 i
  have linearLe (f g : ℝ → I → ℝ) (c k : ℝ) (pt : ∀ x j, f x j ≤ c*g x j+k) :
      P f ≤ c*P g+k := by
    have h := expectationMono next d n pt 0 i
    rw [expectationAdd,expectationMul,expectationConst] at h
    exact h
  have avgF : P F=0 := mean
  have xlo := linearLe (fun x _ => x) F 1 D (fun x j => by
    dsimp [F]; linarith [(abs_le.mp (shift j i)).1])
  have xhi := linearLe F (fun x _ => x) 1 D (fun x j => by
    dsimp [F]; linarith [(abs_le.mp (shift j i)).2])
  have mx : |P (fun x _ => x)| ≤ D := abs_le.mpr ⟨by linarith,by linarith⟩
  have mx2 : (P (fun x _ => x))^2 ≤ D^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) mx 2
  have pt (x : ℝ) (j : I) :
      -(F x j)^2/R-(R+1)*D^2 ≤ x^2-(F x j)^2 ∧
      x^2-(F x j)^2 ≤ (F x j)^2/R+(R+1)*D^2 := by
    let z := x-F x j
    have zz : z= -(χ j-χ i) := by dsimp [z,F]; ring
    have zd : z^2 ≤ D^2 := by
      simpa only [zz,neg_sq,sq_abs] using
        (show (-(χ j-χ i))^2 ≤ D^2 by
          simpa only [neg_sq,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (shift j i) 2)
    have zy : x=F x j+z := by dsimp [z]; ring
    have h₁ : 2*F x j*z ≤ (F x j)^2/R+R*z^2 := by
      apply (sub_le_iff_le_add).1
      apply (le_div_iff₀ rp).2
      nlinarith [sq_nonneg (F x j-R*z)]
    have h₂ : -(2*F x j*z) ≤ (F x j)^2/R+R*z^2 := by
      apply (sub_le_iff_le_add).1
      apply (le_div_iff₀ rp).2
      nlinarith [sq_nonneg (F x j+R*z)]
    have id : x^2-(F x j)^2 = 2*F x j*z+z^2 := by
      calc
        _ = (F x j+z)^2-(F x j)^2 := congrArg (fun t => t^2-(F x j)^2) zy
        _ = _ := by ring
    rw [id]
    simp only [neg_div]
    have paid := add_le_add_left (mul_le_mul_of_nonneg_left zd rp.le) ((F x j)^2/R)
    constructor
    · calc
        _ = -((F x j)^2/R+R*D^2)-D^2 := by ring
        _ ≤ -((F x j)^2/R+R*D^2) := sub_le_self _ (sq_nonneg D)
        _ ≤ 2*F x j*z := by simpa only [neg_neg] using neg_le_neg (h₂.trans paid)
        _ ≤ _ := le_add_of_nonneg_right (sq_nonneg z)
    · calc
        _ ≤ ((F x j)^2/R+R*D^2)+D^2 := add_le_add (h₁.trans paid) zd
        _ = _ := by ring
  have up := linearLe (fun x _ => x^2) (fun x j => (F x j)^2) (1+R⁻¹) ((R+1)*D^2)
    (fun x j => by have h := (pt x j).2; rw [div_eq_inv_mul] at h; linarith)
  have down := expectationMono next d n (f := fun x j => (1-R⁻¹)*(F x j)^2 + (-(R+1)*D^2))
    (g := fun x _ => x^2)
    (fun x j => by have h := (pt x j).1; rw [div_eq_inv_mul] at h; linarith) 0 i
  rw [expectationAdd,expectationMul,expectationConst] at down
  change (1-R⁻¹)*P (fun x j => (F x j)^2) + _ ≤ P (fun x _ => x^2) at down
  change |P (fun x j => (F x j)^2)-n*γ| ≤ 2*B at moment
  obtain ⟨ml,mh⟩ := abs_le.mp moment
  have iid : R⁻¹*(n:ℝ)=R := by rw [← r2]; field_simp; ring
  have invLe : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one
  have mterm : R⁻¹*P (fun x j => (F x j)^2) ≤ R*γ+2*B := by
    have h := mul_le_mul_of_nonneg_left (show P (fun x j => (F x j)^2) ≤ n*γ+2*B by linarith)
      (inv_nonneg.mpr rp.le)
    nlinarith only [h,congrArg (fun z : ℝ => z*γ) iid,
      mul_le_mul_of_nonneg_right invLe (show 0 ≤ 2*B by linarith)]
  let v := P (fun x _ => x^2) - (P (fun x _ => x))^2
  have raw : |v-n*γ| ≤ (γ+4*B+3*D^2)*R := by
    dsimp [v]
    rw [abs_le]
    constructor <;> linarith only [up,down,ml,mh,mterm,mx2,sq_nonneg (P (fun x _ => x)),
      mul_le_mul_of_nonneg_right one hB,mul_le_mul_of_nonneg_right one (sq_nonneg D)]
  change |v/n-γ| ≤ _/R
  rw [show v/n-γ=(v-n*γ)/n by field_simp,abs_div,abs_of_pos np]
  apply (div_le_div_iff₀ np rp).2
  have t := mul_le_mul_of_nonneg_right raw rp.le
  nlinarith only [t,congrArg (fun z : ℝ => (γ+4*B+3*D^2)*z) r2]

end RawVariance

section UniformLabelPaths

variable [Fintype L] [Nonempty L]

/-- Splitting off the first independent uniform letter partitions the
uniform finite path law into a uniform head and a uniform tail. -/
private theorem avgFinSucc {A : Type*} [Fintype A] [Nonempty A]
    (n : ℕ) (f : (Fin (n+1) → A) → ℝ) :
    avg f = avg (fun l => avg (fun t : Fin n → A => f (Fin.cons l t))) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
  have h := e.sum_comp f
  have card := Fintype.card_congr e
  change Fintype.card (A × (Fin n → A)) = Fintype.card (Fin (n+1) → A) at card
  rw [Fintype.card_prod] at card
  simp only [Fintype.sum_prod_type] at h
  change (∑ a : A, ∑ t : Fin n → A, f (Fin.cons a t)) = ∑ w, f w at h
  unfold avg
  rw [← h,← card,Nat.cast_mul,← Finset.sum_div]
  ring

noncomputable def labelEndpoint (next : I → L → I) (d : I → L → ℝ) :
    (n : ℕ) → (Fin n → L) → ℝ → I → ℝ × I
  | 0,_,x,i => (x,i)
  | n+1,w,x,i => labelEndpoint next d n (Fin.tail w) (x+d i (w 0)) (next i (w 0))

/-- Expectation in the Poisson calculation is the actual expectation over
all equally likely iid label strings, for every endpoint test function. -/
theorem uniformLabelExpectation (next : I → L → I) (d : I → L → ℝ) (n : ℕ)
    (f : ℝ → I → ℝ) (x : ℝ) (i : I) :
    avg (fun w => let z := labelEndpoint next d n w x i; f z.1 z.2) =
      expectation next d n f x i := by
  induction n generalizing x i with
  | zero => exact avg_const (L := Fin 0 → L) (f x i)
  | succ n ih =>
    rw [avgFinSucc]
    simp only [labelEndpoint,Fin.cons_zero,Fin.tail_cons,ih,expectation,K]

end UniformLabelPaths

section UnreinforcedArrays
variable [DecidableEq I] [Fintype I] [Fintype L] [Nonempty L]

/-- The label that a path reads at its present type is uniform, even
though there is a separate random row for every type. -/
theorem selectedUniformLabel (i : I) (f : L → ℝ) :
    avg (fun r : I → L => f (r i))=avg f := by
  classical
  let e := Equiv.funSplitAt i L
  have h := e.sum_comp (fun p => f p.1)
  change (∑ r : I → L, f (r i))=∑ p : L × ({j // j ≠ i} → L), f p.1 at h
  have card := Fintype.card_congr e
  change Fintype.card (I → L)=Fintype.card (L × ({j // j ≠ i} → L)) at card
  rw [Fintype.card_prod] at card
  unfold avg
  rw [h,card,Nat.cast_mul,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  field_simp [ne_of_gt (cardPos L),ne_of_gt (cardPos ({j // j ≠ i} → L))]
  ring

def accepted (r : I → L) : Rows I L := fun i => (r i,true)
def move (T : Table G I L) (i : I) (l : L) : G × I := (T i l).getD (0,i)

omit [DecidableEq I] [Fintype I] [Fintype L] [Nonempty L] in
theorem acceptedTick (T : Table G I L) (r : I → L) (s : G × I × Marks G I) :
    (tick T (accepted r) s).1=s.1+(move T s.2.1 (r s.2.1)).1 ∧
    (tick T (accepted r) s).2.1=(move T s.2.1 (r s.2.1)).2 := by
  classical
  cases h : T s.2.1 (r s.2.1) with
  | none => simp [tick,localTick,move,accepted,h]
  | some p => rcases p with ⟨d,j⟩; simp [tick,localTick,move,accepted,h]

/-- This identifies the actual marked proposal recursion at a=1 with the
finite type transition calculation, for every starting mark set and for
every real-valued test of the projected endpoint and final type. -/
theorem unreinforcedArrayExpectation (T : Table G I L) (proj : G →+ ℝ) (n : ℕ)
    (s : G × I × Marks G I) (f : ℝ → I → ℝ) :
    avg (fun w : Fin n → I → L =>
      let z := run T s ((List.ofFn w).map accepted); f (proj z.1) z.2.1) =
    expectation (fun i l => (move T i l).2) (fun i l => proj (move T i l).1)
      n f (proj s.1) s.2.1 := by
  induction n generalizing s with
  | zero => simpa [List.ofFn_zero,run,expectation] using
      (avg_const (L := Fin 0 → I → L) (f (proj s.1) s.2.1))
  | succ n ih =>
    rw [avgFinSucc]
    simp only [List.ofFn_succ,Fin.cons_zero,List.map_cons,Fin.cons_succ]
    change avg (fun r => avg (fun w : Fin n → I → L =>
      let z := run T (tick T (accepted r) s) ((List.ofFn w).map accepted)
      f (proj z.1) z.2.1)) = _
    simp only [ih,(acceptedTick T _ s).1,(acceptedTick T _ s).2,map_add]
    exact selectedUniformLabel (L := L) s.2.1 (fun l => expectation (fun i t => (move T i t).2)
      (fun i t => proj (move T i t).1) n f (proj s.1+proj (move T s.2.1 l).1) (move T s.2.1 l).2)

end UnreinforcedArrays

section PeriodicLimit
variable [DecidableEq I] [Fintype I] [Nonempty I] [Fintype L] [Nonempty L]

/-- The projected variance limit, with a single constant for all
starting types and old marks, for the actual unreinforced proposal walk. -/
theorem periodicVarianceLimit (T : Table G I L) (proj : G →+ ℝ)
    (rev : I × L ≃ I × L) (rt : ∀ p : I × L, (rev p).1=(move T p.1 p.2).2)
    (rd : ∀ p : I × L, proj (move T (rev p).1 (rev p).2).1 = -proj (move T p.1 p.2).1)
    (root : I) (parent : I → I) (height : ℕ)
    (edge : ∀ i, ∃ l, (move T i l).2=parent i) (reach : ∀ i, parent^[height] i=root) :
    ∃ γ C : ℝ, 0 ≤ γ ∧ 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (i : I) (marks : Marks G I),
      let X := fun w : Fin n → I → L =>
        proj (run T (0,i,marks) ((List.ofFn w).map accepted)).1
      |(avg (fun w => (X w)^2)-(avg X)^2)/n-γ| ≤ C/Real.sqrt n := by
  let next := fun i l => (move T i l).2
  let d := fun i l => proj (move T i l).1
  obtain ⟨χ,h,γ,hγ,drift,bracket,_⟩ := periodicCorrectors next d rev rt rd root parent height edge reach
  obtain ⟨B,hB,bh⟩ := boundedFunction h
  obtain ⟨D,hD,bd⟩ := boundedFunction χ
  have shift (j i : I) : |χ j-χ i| ≤ 2*D := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp (bd j)).1,(abs_le.mp (bd j)).2,
      (abs_le.mp (bd i)).1,(abs_le.mp (bd i)).2]
  refine ⟨γ,γ+4*B+3*(2*D)^2,hγ,by positivity,?_⟩
  intro n hn i marks
  have cm := correctedMoments next d χ h γ B drift bracket bh n i
  have result := rawVarianceRate next d χ γ B (2*D) hB shift n hn i cm.1 cm.2
  have first := unreinforcedArrayExpectation T proj n (0,i,marks) (fun x _ => x)
  have second := unreinforcedArrayExpectation T proj n (0,i,marks) (fun x _ => x^2)
  dsimp only at first second ⊢
  rw [first,second,map_zero]
  exact result

omit [DecidableEq I] in
/-- If every corrected displacement vanished, the sum on any path
returning to its original type would vanish, by telescoping. A nonzero
projected translation along such a path forces strictly positive variance. -/
theorem positiveDirectionalRate (next : I → L → I) (d : I → L → ℝ) (χ : I → ℝ)
    (cycle : ∃ (n : ℕ) (w : Fin n → L) (i : I),
      (labelEndpoint next d n w 0 i).2=i ∧ (labelEndpoint next d n w 0 i).1 ≠ 0) :
    0 < avg (fun i => avg (fun l => (d i l+χ (next i l)-χ i)^2)) := by
  have someStep : ∃ i l, d i l+χ (next i l)-χ i ≠ 0 := by
    by_contra! flat
    have telescopes (n : ℕ) (w : Fin n → L) (x : ℝ) (i : I) :
        (labelEndpoint next d n w x i).1+χ (labelEndpoint next d n w x i).2=x+χ i := by
      induction n generalizing x i with
      | zero => rfl
      | succ n ih =>
        simp only [labelEndpoint]
        rw [ih]
        linarith [flat i (w 0)]
    obtain ⟨n,w,i,closed,displaced⟩ := cycle
    have e := telescopes n w 0 i
    rw [closed] at e
    exact displaced (by linarith)
  obtain ⟨i,l,h⟩ := someStep
  let v := fun i => avg (fun l => (d i l+χ (next i l)-χ i)^2)
  have vs (j : I) : 0 ≤ v j := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (cardPos L).le
  have vi : 0 < v i := div_pos (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨l,Finset.mem_univ l,sq_pos_of_ne_zero h⟩) (cardPos L)
  exact div_pos (Finset.sum_pos' (fun j _ => vs j) ⟨i,Finset.mem_univ i,vi⟩) (cardPos I)

end PeriodicLimit

section SmoothedComparison
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Equality of the coordinate means and second moments gives exactly the
moment cancellation used by a multivariate second-order Taylor polynomial. -/
theorem quadraticMomentMatch {D : Type*} [Fintype D] [IsProbabilityMeasure μ]
    (X Y : D → Ω → ℝ) (c : ℝ) (b : D → ℝ) (Q : D → D → ℝ)
    (ix : ∀ i, Integrable (X i) μ) (iy : ∀ i, Integrable (Y i) μ)
    (ixx : ∀ i j, Integrable (fun w => X i w*X j w) μ)
    (iyy : ∀ i j, Integrable (fun w => Y i w*Y j w) μ)
    (m : ∀ i, (∫ w, X i w ∂μ)=∫ w, Y i w ∂μ)
    (s : ∀ i j, (∫ w, X i w*X j w ∂μ)=∫ w, Y i w*Y j w ∂μ) :
    let poly := fun (Z : D → Ω → ℝ) w => c + (∑ i, b i*Z i w) +
        ∑ i, ∑ j, Q i j*(Z i w*Z j w)
    (∫ w, poly X w ∂μ)=∫ w, poly Y w ∂μ := by
  classical
  have eval (Z : D → Ω → ℝ) (iz : ∀ i, Integrable (Z i) μ)
      (izz : ∀ i j, Integrable (fun w => Z i w*Z j w) μ) :
      (∫ w, (c + (∑ i, b i*Z i w) + ∑ i, ∑ j, Q i j*(Z i w*Z j w)) ∂μ) =
        c + (∑ i, b i*∫ w, Z i w ∂μ) + ∑ i, ∑ j, Q i j*∫ w, Z i w*Z j w ∂μ := by
    have h₁ := integrable_finset_sum Finset.univ (fun i _ => (iz i).const_mul (b i))
    have h₂ (i : D) := integrable_finset_sum Finset.univ (fun j _ => (izz i j).const_mul (Q i j))
    have split := integral_add ((integrable_const c).add h₁) (integrable_finset_sum Finset.univ (fun i _ => h₂ i))
    simp only [Pi.add_apply] at split
    rw [split,
      integral_add (integrable_const c) h₁,integral_finset_sum Finset.univ (fun i _ => (iz i).const_mul (b i)),
      integral_finset_sum Finset.univ (fun i _ => h₂ i)]
    simp only [integral_finset_sum _ (fun j _ => (izz _ j).const_mul _),integral_const_mul,
      integral_const,measureReal_univ_eq_one,one_smul]
  dsimp only
  rw [eval X ix ixx,eval Y iy iyy]
  simp only [m,s]

/-- One Lindeberg replacement after smoothing a bounded test. The discarded
Taylor polynomial has the same expectation on both sides because its degree
is two. The two remainders need not be independent. -/
theorem smoothedReplacement (F G P Q U V : Ω → ℝ) (D : ℝ)
    (f : Integrable F μ) (g : Integrable G μ) (p : Integrable P μ) (q : Integrable Q μ)
    (u : Integrable U μ) (v : Integrable V μ)
    (moments : (∫ x, P x ∂μ) = ∫ x, Q x ∂μ)
    (leftTaylor : ∀ x, |F x-P x| ≤ D*U x) (rightTaylor : ∀ x, |G x-Q x| ≤ D*V x) :
    |(∫ x, F x ∂μ)-(∫ x, G x ∂μ)| ≤ D*((∫ x, U x ∂μ)+(∫ x, V x ∂μ)) := by
  have bound (A B R : Ω → ℝ) (ha : Integrable A μ) (hb : Integrable B μ) (hr : Integrable R μ)
      (err : ∀ x, |A x-B x| ≤ D*R x) :
      |(∫ x, A x ∂μ)-(∫ x, B x ∂μ)| ≤ D*∫ x, R x ∂μ := by
    rw [← integral_sub ha hb,← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono (ha.sub hb).abs (hr.const_mul _) err)
  have h₁ := abs_le.mp (bound F P U f p u leftTaylor)
  have h₂ := abs_le.mp (bound G Q V g q v rightTaylor)
  rw [abs_le]
  constructor <;> linarith

/-- The k successive replacements give the claimed k^(-1/2)ε^(-3)
scale, once the third-order remainder bound is available uniformly over
bounded tests. No independence is imposed between different hybrids. -/
theorem smoothedHybridRate (A : ℕ → ℝ) (k : ℕ) (hk : 0 < k) (C ε : ℝ)
    (step : ∀ j < k, |A (j+1)-A j| ≤ C*(ε^3)⁻¹*((k:ℝ)^((3:ℝ)/2))⁻¹) :
    |A k-A 0| ≤ C*(ε^3)⁻¹/(Real.sqrt k) := by
  let b := C*(ε^3)⁻¹*((k:ℝ)^((3:ℝ)/2))⁻¹
  have sumBd (n : ℕ) (hn : n ≤ k) : |A n-A 0| ≤ n*b := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := abs_sub_le (A (n+1)) (A n) (A 0)
      have hs : |A (n+1)-A n| ≤ b := step n (by omega)
      have hr := ih (by omega)
      push_cast
      linarith
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have powId : (k:ℝ)^((3:ℝ)/2) = k*Real.sqrt k := by
    rw [Real.sqrt_eq_rpow,show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add kp,Real.rpow_one]
  have h := sumBd k le_rfl
  dsimp [b] at h
  rw [powId] at h
  have cancel (u : ℝ) : (k:ℝ)*(u*((k:ℝ)*Real.sqrt k)⁻¹)=u/Real.sqrt k := by
    field_simp [kp.ne',(Real.sqrt_pos.2 kp).ne']; ring
  exact h.trans_eq (cancel _)

end SmoothedComparison

section CovarianceEntries
variable {A : Type*} [Fintype A]
noncomputable def finiteVariance (X : A → ℝ) := avg (fun w => (X w)^2)-(avg X)^2
noncomputable def finiteCovariance (X Y : A → ℝ) := avg (fun w => X w*Y w)-avg X*avg Y

theorem covariancePolarization (X Y : A → ℝ) :
    2*finiteCovariance X Y=finiteVariance (fun w => X w+Y w)-finiteVariance X-finiteVariance Y := by
  have sum (w : A) : (X w+Y w)^2=(X w)^2+(Y w)^2+2*(X w*Y w) := by ring
  have scale : avg (fun w => 2*(X w*Y w))=2*avg (fun w => X w*Y w) := by
    simp only [avg,← Finset.mul_sum];ring
  simp only [finiteVariance,finiteCovariance,sum,avg_add,scale]
  ring

/-- Apply the three scalar bounds in the directions e_i, e_j and e_i+e_j.
This gives the covariance entry and the same n^(-1/2) rate. -/
theorem covarianceEntryRate (X Y : A → ℝ) (n v w u C₁ C₂ C₃ : ℝ)
    (hx : |finiteVariance X/n-v| ≤ C₁/Real.sqrt n)
    (hy : |finiteVariance Y/n-w| ≤ C₂/Real.sqrt n)
    (hxy : |finiteVariance (fun t => X t+Y t)/n-u| ≤ C₃/Real.sqrt n) :
    |finiteCovariance X Y/n-(u-v-w)/2| ≤ ((C₁+C₂+C₃)/2)/Real.sqrt n := by
  have id := congrArg (fun s : ℝ => s/n) (covariancePolarization X Y)
  dsimp only at id
  simp only [sub_div,mul_div_assoc] at id
  rw [show ((C₁+C₂+C₃)/2)/Real.sqrt n = (C₁/Real.sqrt n+C₂/Real.sqrt n+C₃/Real.sqrt n)/2 by ring]
  rw [abs_le] at *
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hxy.1,hxy.2,id]

end CovarianceEntries

section ProposalProbabilities
variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

theorem forcingUniformLower (label : I → L) (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a) (h : ℕ) :
    let c := (((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h
    0 < c ∧ c ≤ (Measure.pi (fun _ : Fin h => tickLaw I L a ha))
      (Set.pi Set.univ (fun _ => forcingRows label)) := by
  rw [forcingBlockMass]
  dsimp only
  constructor
  · apply ENNReal.pow_pos
    apply ENNReal.pow_pos
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr (by simp),ENNReal.inv_pos.mpr (by norm_num)⟩
  · gcongr

omit [MeasurableSingletonClass L] in
/-- At a=1 independent uniform label rows with all bits set to true have
exactly the proposal law used by the independent-suffix theorem. -/
theorem acceptedRowLaw :
    MeasurePreserving (accepted (I := I) (L := L))
      (Measure.pi (fun _ : I => (PMF.uniformOfFintype L).toMeasure)) (tickLaw I L 1 le_rfl) := by
  have bc : PMF.bernoulli 1 le_rfl = PMF.pure true := by
    ext b
    cases b <;> simp [PMF.pure_apply]
  unfold accepted tickLaw
  apply measurePreserving_pi (fun _ : I => (PMF.uniformOfFintype L).toMeasure)
    (fun _ : I => (PMF.uniformOfFintype L).toMeasure.prod (PMF.bernoulli 1 le_rfl).toMeasure)
    (f := fun (_ : I) (l : L) => (l,true))
  intro i
  constructor
  · exact measurable_id.prodMk measurable_const
  · rw [bc,PMF.toMeasure_pure,Measure.prod_dirac]

end ProposalProbabilities

section LawAtOne

/-- Independent uniform letters give the uniform law on all finite tables. -/
theorem uniformTableLaw {D A : Type*} [Fintype D] [DecidableEq D] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    (PMF.uniformOfFintype (D → A)).toMeasure = Measure.pi (fun _ : D => (PMF.uniformOfFintype A).toMeasure) := by
  classical
  apply Measure.ext_of_singleton
  intro t
  have rect : ({t} : Set (D → A)) = Set.pi Set.univ (fun i => {t i}) := by
    ext w
    simp [Set.mem_pi,funext_iff]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply,
    rect,Measure.pi_pi]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply,
    Fintype.card_fun,ENNReal.inv_pow]

/-- Variance for the iid proposal measure is the finite uniform-label
variance used in the unreinforced covariance theorem. -/
theorem tickLawOneVariance [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (n : ℕ) (X : (Fin n → Rows I L) → ℝ) :
    variance X (Measure.pi (fun _ : Fin n => tickLaw I L 1 le_rfl)) =
      finiteVariance (fun w : Fin n → I → L => X (fun j => accepted (w j))) := by
  let μ := (PMF.uniformOfFintype (Fin n → I → L)).toMeasure
  let ν := Measure.pi (fun _ : Fin n => tickLaw I L 1 le_rfl)
  let lift := fun (w : Fin n → I → L) j => accepted (w j)
  have mp : MeasurePreserving lift μ ν := by
    dsimp [μ,ν,lift]
    rw [uniformTableLaw]
    apply measurePreserving_pi
    intro j
    rw [uniformTableLaw]
    exact acceptedRowLaw
  have integralId (f : (Fin n → Rows I L) → ℝ) :
      (∫ w, f w ∂ν) = avg (fun w => f (lift w)) := by
    rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (measurable_of_countable f).aestronglyMeasurable]
    dsimp [μ]
    rw [PMF.integral_eq_sum]
    simp only [PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
      ← Finset.mul_sum,avg,div_eq_inv_mul]
  obtain ⟨B,_,bd⟩ := boundedFunction X
  have hl : MemLp X 2 ν := MemLp.of_bound (measurable_of_countable X).aestronglyMeasurable B
    (ae_of_all _ (fun w => (Real.norm_eq_abs _).trans_le (bd w)))
  change variance X ν = _
  rw [variance_def' hl,finiteVariance]
  change (∫ w, (X w)^2 ∂ν)-(∫ w, X w ∂ν)^2 = _
  rw [integralId,integralId]

end LawAtOne

/-- The covariance rate on the same iid tick measure that drives the marked
walk, uniformly in the initial type and marks. The finite graph data are a
reverse-label permutation and parent paths to a fixed root. -/
theorem unreinforcedCovarianceOnTicks [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table G I L) (proj : G →+ ℝ) (rev : I × L ≃ I × L)
    (rt : ∀ p : I × L, (rev p).1=(move T p.1 p.2).2)
    (rd : ∀ p : I × L, proj (move T (rev p).1 (rev p).2).1 = -proj (move T p.1 p.2).1)
    (root : I) (parent : I → I) (H : ℕ) (edge : ∀ i, ∃ l, (move T i l).2=parent i)
    (height : ∀ i, parent^[H] i=root) :
    ∃ γ C : ℝ, 0 ≤ γ ∧ 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (i : I) (marks : Marks G I),
      |variance (fun w : Fin n → Rows I L => proj (run T (0,i,marks) (List.ofFn w)).1)
        (Measure.pi (fun _ : Fin n => tickLaw I L 1 le_rfl))/n-γ| ≤ C/Real.sqrt n := by
  obtain ⟨γ,C,ng,nc,rate⟩ := periodicVarianceLimit T proj rev rt rd root parent H edge height
  refine ⟨γ,C,ng,nc,?_⟩
  intro n hn i marks
  rw [tickLawOneVariance]
  simpa only [finiteVariance,List.map_ofFn,Function.comp_apply] using rate n hn i marks


section PathExtension
open scoped ProbabilityTheory MeasureTheory
private theorem gridSecond {A P : Type*} [MeasurableSpace A] [MeasurableSpace P]
    (ρ : Measure A) [IsFiniteMeasure ρ] (k : Kernel A P) [IsMarkovKernel k]
    {s : Set P} (hs : MeasurableSet s) :
    (ρ ⊗ₘ k).snd s=∫⁻ a, k a s ∂ρ := by
  rw [Measure.snd_apply hs,show Prod.snd ⁻¹' s=(Set.univ : Set A) ×ˢ s by ext; simp,
    Measure.compProd_apply_prod MeasurableSet.univ hs,Measure.restrict_univ]

/-- Extend an existing coupling by a reference path conditionally on its
grid values. The extension preserves the entire old coupling and the
reference path law, and the two grids agree almost surely. -/
theorem extendCouplingAtGrid {S P E : Type*} [MeasurableSpace S] [MeasurableSpace P]
    [StandardBorelSpace P] [Nonempty P] [MeasurableSpace E]
    (diagonal : MeasurableSet {z : E × E | z.1=z.2})
    (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure P) [IsProbabilityMeasure ν]
    (grid : S → E) (read : P → E) (hg : Measurable grid) (hr : Measurable read)
    (law : μ.map grid=ν.map read) :
    ∃ τ : Measure (S × P), τ.fst=μ ∧ τ.snd=ν ∧ ∀ᵐ z ∂τ, grid z.1=read z.2 := by
  let κ := condDistrib id read ν
  let η := κ.comap grid hg
  let τ := μ ⊗ₘ η
  have refLaw : (ν.map read) ⊗ₘ κ = ν.map (fun p => (read p,p)) :=
    compProd_map_condDistrib (Y := id) measurable_id.aemeasurable
  refine ⟨τ,Measure.fst_compProd _ _,?_,?_⟩
  · have sndRef : ((ν.map read) ⊗ₘ κ).snd=ν := by
      rw [refLaw,Measure.snd_map_prodMk hr]
      exact Measure.map_id
    ext s hs
    calc
      τ.snd s = ∫⁻ a, κ (grid a) s ∂μ := gridSecond μ η hs
      _ = ∫⁻ e, κ e s ∂(μ.map grid) := (lintegral_map (Kernel.measurable_coe κ hs) hg).symm
      _ = _ := by rw [law,← gridSecond (ν.map read) κ hs,sndRef]
  · have measurablePair : MeasurableSet {z : E × P | z.1=read z.2} :=
      (measurable_fst.prodMk (hr.comp measurable_snd)) diagonal
    have same : ∀ᵐ z ∂((ν.map read) ⊗ₘ κ), z.1=read z.2 := by
      rw [refLaw]
      apply (ae_map_iff (μ := ν) (f := fun p => (read p,p)) (hr.prodMk measurable_id).aemeasurable measurablePair).2
      exact ae_of_all _ (fun _ => rfl)
    have fibre := (Measure.ae_compProd_iff measurablePair).1 same
    rw [← law] at fibre
    apply (Measure.ae_compProd_iff (((hg.comp measurable_fst).prodMk (hr.comp measurable_snd)) diagonal)).2
    exact ae_of_ae_map hg.aemeasurable fibre

end PathExtension

/-- Restrict a smoothed test to the segment from its base point to a
single increment. A bound on its third directional derivative controls
the remainder in the Taylor polynomial used for one replacement. -/
theorem directionalTaylor (f : ℝ → ℝ) (B : ℝ)
    (smooth : ContDiffOn ℝ 2 f (Set.Icc 0 1))
    (third : DifferentiableOn ℝ (iteratedDerivWithin 2 f (Set.Icc 0 1)) (Set.Ioo 0 1))
    (bound : ∀ t ∈ Set.Ioo (0:ℝ) 1, |iteratedDerivWithin 3 f (Set.Icc 0 1) t| ≤ B) :
    |f 1 - taylorWithinEval f 2 (Set.Icc 0 1) 0 1| ≤ B/6 := by
  obtain ⟨t,ht,eqn⟩ := taylor_mean_remainder_lagrange (n := 2) (by norm_num : (0:ℝ) < 1)
    smooth third
  rw [eqn]
  norm_num [Nat.factorial,abs_div]
  linarith [bound t ht]


#print axioms translatedRun
#print axioms freshSuffixAgreement
#print axioms forcedTickType
#print axioms forcedBlockType
#print axioms synchronizedFreshPaths
#print axioms splitArrayLaw
#print axioms freshArrayLaw
#print axioms concreteRootLaw
#print axioms forcingRowsWork
#print axioms forcingBlockMass
#print axioms stationaryCounting
#print axioms driftSumZero
#print axioms harmonicConstant
#print axioms solvePoisson
#print axioms periodicCorrectors
#print axioms correctedMoments
#print axioms rawVarianceRate
#print axioms uniformLabelExpectation
#print axioms selectedUniformLabel
#print axioms acceptedTick
#print axioms unreinforcedArrayExpectation
#print axioms periodicVarianceLimit
#print axioms positiveDirectionalRate
#print axioms quadraticMomentMatch
#print axioms smoothedReplacement
#print axioms smoothedHybridRate
#print axioms covariancePolarization
#print axioms covarianceEntryRate
#print axioms forcingUniformLower
#print axioms acceptedRowLaw
#print axioms uniformTableLaw
#print axioms tickLawOneVariance
#print axioms unreinforcedCovarianceOnTicks
#print axioms extendCouplingAtGrid
#print axioms directionalTaylor

end ProposalArrays

namespace GridCoupling
open ProbabilityTheory
open scoped ProbabilityTheory

/-- Put the common mass on the diagonal and couple the two residuals
independently. No density, attainment assumption or atomlessness is needed. -/
theorem overlapCoupling {E : Type*} [MeasurableSpace E]
    (μ ν α : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (aμ : α ≤ μ) (aν : α ≤ ν) (diag : MeasurableSet {z : E × E | z.1=z.2}) :
    ∃ π : Measure (E × E), π.fst=μ ∧ π.snd=ν ∧ π {z | z.1 ≠ z.2} ≤ 1-α univ := by
  letI : IsFiniteMeasure α := ⟨lt_of_le_of_lt (aμ univ) (measure_lt_top μ _)⟩
  let U := μ-α
  let V := ν-α
  have ufin : U ≤ μ := Measure.sub_le
  have vfin : V ≤ ν := Measure.sub_le
  letI : IsFiniteMeasure U := ⟨lt_of_le_of_lt (ufin univ) (measure_lt_top μ _)⟩
  letI : IsFiniteMeasure V := ⟨lt_of_le_of_lt (vfin univ) (measure_lt_top ν _)⟩
  let r := 1-α univ
  have hu : U univ=r := by simp [U,r,Measure.sub_apply MeasurableSet.univ aμ]
  have hv : V univ=r := by simp [V,r,Measure.sub_apply MeasurableSet.univ aν]
  let D := α.map (fun x => (x,x))
  have df : D.fst=α := by
    rw [show D.fst = α.map id from Measure.fst_map_prodMk (X := id) measurable_id,Measure.map_id]
  have ds : D.snd=α := by
    rw [show D.snd = α.map id from Measure.snd_map_prodMk (Y := id) measurable_id,Measure.map_id]
  have dz : D {z | z.1 ≠ z.2}=0 := by
    change α.map _ _=0
    rw [Measure.map_apply (f := fun x : E => (x,x)) (s := {z : E × E | z.1 ≠ z.2}) (measurable_id.prodMk measurable_id) (show MeasurableSet {z : E × E | z.1 ≠ z.2} from diag.compl)]
    simp
  by_cases hr : r=0
  · have h₁ : U=0 := Measure.measure_univ_eq_zero.mp (hu.trans hr)
    have h₂ : V=0 := Measure.measure_univ_eq_zero.mp (hv.trans hr)
    have eq₁ := Measure.sub_add_cancel_of_le aμ
    have eq₂ := Measure.sub_add_cancel_of_le aν
    change U+α=μ at eq₁
    change V+α=ν at eq₂
    simp [h₁,h₂] at eq₁ eq₂
    exact ⟨D,df.trans eq₁,ds.trans eq₂,by rw [dz]; exact zero_le _⟩
  let R := r⁻¹ • U.prod V
  have rt : r ≠ ⊤ := by rw [← hu]; exact measure_ne_top _ _
  have f : R.fst=U := by
    change Measure.map Prod.fst (r⁻¹ • U.prod V) = U
    rw [Measure.map_smul,Measure.map_fst_prod,hv,smul_smul,ENNReal.inv_mul_cancel hr rt,one_smul]
  have s : R.snd=V := by
    change Measure.map Prod.snd (r⁻¹ • U.prod V) = V
    rw [Measure.map_smul,Measure.map_snd_prod,hu,smul_smul,ENNReal.inv_mul_cancel hr rt,one_smul]
  refine ⟨R+D,?_,?_,?_⟩
  · rw [Measure.fst_add,f,df]; exact Measure.sub_add_cancel_of_le aμ
  · rw [Measure.snd_add,s,ds]; exact Measure.sub_add_cancel_of_le aν
  · rw [Measure.add_apply,dz,add_zero]
    calc
      _ ≤ R univ := measure_mono (Set.subset_univ _)
      _ = r := by rw [← Measure.fst_univ,f,hu]

/-- Independent copies of a block coupling give exactly the prescribed
product laws of the two grids, including their full sequence of increments. -/
theorem independentGrid {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (π : Measure (E × F)) [IsProbabilityMeasure π] (k : ℕ) :
    let grid := Measure.pi (fun _ : Fin k => π)
    grid.map (fun z i => (z i).1) = Measure.pi (fun _ : Fin k => π.fst) ∧
    grid.map (fun z i => (z i).2) = Measure.pi (fun _ : Fin k => π.snd) := by
  constructor
  · exact (measurePreserving_pi (fun _ : Fin k => π) (fun _ => π.fst)
      (f := fun _ => Prod.fst) (fun _ => ⟨measurable_fst,rfl⟩)).map_eq
  · exact (measurePreserving_pi (fun _ : Fin k => π) (fun _ => π.snd)
      (f := fun _ => Prod.snd) (fun _ => ⟨measurable_snd,rfl⟩)).map_eq

section RejectionRows
variable {A : Type*} [MeasurableSpace A]

/-- First n draws in an infinite iid row are rejected. -/
def misses (B : Set A) (n : ℕ) : Set (ℕ → A) :=
  Set.pi (Finset.range n : Set ℕ) (fun _ => B)

/-- Exactly n rejected attempts precede an accepted label in C. -/
def hits (B C : Set A) (n : ℕ) : Set (ℕ → A) :=
  Set.pi (Finset.range (n+1) : Set ℕ) (fun j => if j=n then C else B)

theorem missLaw (ν : Measure A) [IsProbabilityMeasure ν] (B : Set A) (hB : MeasurableSet B) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)) (misses B n)=(ν B)^n := by
  rw [misses,Measure.infinitePi_pi _ (fun _ _ => hB)]
  simp

theorem hitLaw (ν : Measure A) [IsProbabilityMeasure ν] (B C : Set A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)) (hits B C n)=(ν B)^n*ν C := by
  rw [hits,Measure.infinitePi_pi _ (fun j _ => by by_cases h : j=n <;> simp [h,hB,hC])]
  rw [Finset.prod_range_succ]
  simp only [if_pos rfl]
  congr 1
  calc
    _ = ∏ _j ∈ Finset.range n, ν B := Finset.prod_congr rfl (fun j hj => by
      simp [ne_of_lt (Finset.mem_range.mp hj)])
    _ = _ := by simp

theorem firstHitLaw (ν : Measure A) [IsProbabilityMeasure ν] (B C : Set A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (disj : Disjoint B C) :
    (Measure.infinitePi (fun _ : ℕ => ν)) (⋃ n, hits B C n)=
      (∑' n : ℕ, (ν B)^n)*ν C := by
  have pair : Pairwise (fun i j => Disjoint (hits B C i) (hits B C j)) := by
    intro i j ne
    have ord (i j : ℕ) (lt : i < j) : Disjoint (hits B C i) (hits B C j) := by
      refine Set.disjoint_left.mpr (fun w hi hj => ?_)
      have yes := hi i (Finset.mem_range.mpr (by omega))
      have no := hj i (Finset.mem_range.mpr (by omega))
      simp only [if_pos rfl] at yes
      simp only [if_neg lt.ne] at no
      exact Set.disjoint_left.mp disj no yes
    rcases lt_or_gt_of_ne ne with h|h
    · exact ord i j h
    · exact (ord j i h).symm
  have meas (n : ℕ) : MeasurableSet (hits B C n) := by
    apply MeasurableSet.pi (Set.to_countable _)
    intro i _
    by_cases h : i=n <;> simp [h,hB,hC]
  rw [measure_iUnion pair meas]
  simp only [hitLaw ν B C hB hC,ENNReal.tsum_mul_right]

end RejectionRows

section GaussianDensity

private theorem fromDerivative (f g : ℝ → ℝ) (df : ∀ t, HasDerivAt f (g t) t)
    (zero : f 0=0) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |f t| ≤ M := by
  rcases eq_or_lt_of_le ht.1 with h|h
  · simpa [← h,zero] using hM
  obtain ⟨u,hu,du⟩ := exists_hasDerivAt_eq_slope f g h
    (fun z _ => (df z).continuousAt.continuousWithinAt) (fun z _ => df z)
  rw [zero,sub_zero,sub_zero,eq_div_iff h.ne'] at du
  rw [← du,abs_mul,abs_of_pos h]
  exact (mul_le_mul_of_nonneg_right (hb u ⟨hu.1.le,hu.2.le.trans ht.2⟩) h.le).trans
    (by simpa using mul_le_mul_of_nonneg_left ht.2 hM)

/-- Explicit directional Taylor remainder for the multivariate Gaussian
density on a shift of length at most one. r is the norm of the evaluation
point, s the norm of the increment and b their inner product. The envelope
is integrable in every finite dimension. -/
theorem smallGaussianShift (r s b : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hsmall : s ≤ 1)
    (dot : |b| ≤ r*s) :
    |Real.exp (-r^2/2+b-s^2/2) - Real.exp (-r^2/2)*(1+b+(b^2-s^2)/2)| ≤
      (4*Real.exp 19)*Real.exp (-r^2/8)*s^3 := by
  let z := fun t : ℝ => -r^2/2+b*t-s^2*t^2/2
  let v := fun t : ℝ => b-s^2*t
  let g := fun t : ℝ => Real.exp (z t)
  let c := Real.exp (-r^2/2)
  let a := b^2-s^2
  let F := fun t : ℝ => g t-c*(1+b*t+a*t^2/2)
  let F₁ := fun t : ℝ => g t*v t-c*(b+a*t)
  let F₂ := fun t : ℝ => g t*((v t)^2-s^2)-c*a
  let F₃ := fun t : ℝ => g t*((v t)^3-3*s^2*v t)
  have dz (t : ℝ) : HasDerivAt z (v t) t := by
    dsimp [z,v]; convert (((hasDerivAt_const t (-r^2/2)).add ((hasDerivAt_id t).const_mul b)).sub
      ((((hasDerivAt_id t).pow 2).const_mul (s^2)).div_const 2)) using 1; simp only [id_eq]; ring
  have dv (t : ℝ) : HasDerivAt v (-s^2) t := by
    dsimp [v]; convert (hasDerivAt_const t b).sub ((hasDerivAt_id t).const_mul (s^2)) using 1; ring
  have dg (t : ℝ) : HasDerivAt g (g t*v t) t := (dz t).exp
  have h₀ (t : ℝ) : HasDerivAt F (F₁ t) t := by
    dsimp only [F,F₁]
    convert (dg t).sub ((((hasDerivAt_const t 1).add ((hasDerivAt_id t).const_mul b)).add
      ((((hasDerivAt_id t).pow 2).const_mul a).div_const 2)).const_mul c) using 1; simp only [id_eq]; ring
  have h₁ (t : ℝ) : HasDerivAt F₁ (F₂ t) t := by
    dsimp only [F₁,F₂]
    convert ((dg t).mul (dv t)).sub (((hasDerivAt_const t b).add ((hasDerivAt_id t).const_mul a)).const_mul c) using 1; ring
  have h₂ (t : ℝ) : HasDerivAt F₂ (F₃ t) t := by
    dsimp only [F₂,F₃]
    convert ((dg t).mul (((dv t).pow 2).sub_const (s^2))).sub_const (c*a) using 1; ring
  let M := (4*Real.exp 19)*Real.exp (-r^2/8)*s^3
  have mp : 0 ≤ M := by dsimp [M]; positivity
  have third (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |F₃ t| ≤ M := by
    have s₂ : s*s ≤ s := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hsmall)]
    have st : s^2*t ≤ s := by nlinarith [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg s)]
    have vb : |v t| ≤ (1+r)*s := by
      dsimp [v]; rw [abs_le]
      constructor <;> nlinarith [(abs_le.mp dot).1,(abs_le.mp dot).2,mul_nonneg (sq_nonneg s) ht.1]
    have bt : b*t ≤ r := by
      calc
        _ ≤ (r*s)*t := mul_le_mul_of_nonneg_right (abs_le.mp dot).2 ht.1
        _ ≤ (r*s)*1 := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hr hs)
        _ ≤ r := by nlinarith [mul_le_mul_of_nonneg_left hsmall hr]
    have zbd : z t ≤ 1-r^2/4 := by dsimp [z]; nlinarith [sq_nonneg (r-2),sq_nonneg (s*t)]
    have vv := pow_le_pow_left₀ (abs_nonneg _) vb 3
    have pbd : |(v t)^3-3*s^2*v t| ≤ 4*(1+r)^3*s^3 := by
      have hh := abs_sub ((v t)^3) ((3*s^2)*v t)
      rw [abs_pow,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*s^2)] at hh
      have vh := mul_le_mul_of_nonneg_left vb (show 0 ≤ 3*s^2 by positivity)
      have rpow : 1+r ≤ (1+r)^3 := by nlinarith [sq_nonneg r,pow_nonneg hr 3]
      nlinarith only [hh,vv,vh,mul_le_mul_of_nonneg_right rpow (pow_nonneg hs 3)]
    have rex : (1+r)^3 ≤ Real.exp (3*r) := by
      rw [show 3*r = ((3:ℕ):ℝ)*r by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) 3
    have eb : Real.exp (1-r^2/4)*Real.exp (3*r) ≤ Real.exp 19*Real.exp (-r^2/8) := by
      rw [← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (r-12)]
    have eb' := (mul_le_mul_of_nonneg_left rex (Real.exp_pos _).le).trans eb
    dsimp only [F₃,g,M]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (1-r^2/4)*(4*(1+r)^3*s^3) :=
        mul_le_mul (Real.exp_le_exp.mpr zbd) pbd (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right eb' (show 0 ≤ 4*s^3 by positivity)]
  have b₂ := fromDerivative F₂ F₃ h₂ (by simp [F₂,v,g,c,a,z]) M mp third
  have b₁ := fromDerivative F₁ F₂ h₁ (by simp [F₁,v,g,c,z]) M mp b₂
  simpa [F,g,z,a,c,M] using fromDerivative F F₁ h₀ (by simp [F,g,z,c]) M mp b₁ 1 (by constructor <;> norm_num)

end GaussianDensity

section GaussianIntegral
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

noncomputable def shape (x : E) : ℝ := Real.exp (-‖x‖^2/2)
noncomputable def envelope (x : E) : ℝ := Real.exp (-‖x‖^2/8)
noncomputable def secondJet (x h : E) : ℝ :=
  shape x*(1+⟪x,h⟫_ℝ+((⟪x,h⟫_ℝ)^2-‖h‖^2)/2)

private theorem radialIntegrable (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : E => Real.exp (-c*‖x‖^2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
    (b := (c:ℂ)) (by simpa using hc) 0 (0:E)
  convert h.norm using 1
  ext x
  simp [Complex.norm_exp,← Complex.ofReal_pow]

private theorem shapeIntegrable : Integrable (shape (E := E)) := by
  convert radialIntegrable (E := E) (1/2) (by norm_num) using 1
  ext x; unfold shape; congr 1; ring

private theorem envelopeIntegrable : Integrable (envelope (E := E)) := by
  convert radialIntegrable (E := E) (1/8) (by norm_num) using 1
  ext x; unfold envelope; congr 1; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem largeGaussianJet (x h : E) (big : 1 ≤ ‖h‖) :
    |secondJet x h| ≤ (4*Real.exp 19)*envelope x*‖h‖^3 := by
  let r := ‖x‖
  let s := ‖h‖
  let b := ⟪x,h⟫_ℝ
  have rn : 0 ≤ r := norm_nonneg _
  have sn : 1 ≤ s := big
  have dot : |b| ≤ r*s := abs_real_inner_le_norm _ _
  have sqb : b^2 ≤ (r*s)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) dot 2
  have jet : |1+b+(b^2-s^2)/2| ≤ 4*(1+r)^2*s^2 := by
    have s₂ : 1 ≤ s^2 := by nlinarith [sq_nonneg (s-1)]
    have db : |b| ≤ r*s^2 := dot.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (by linarith : 0 ≤ s) (sub_nonneg.mpr sn)]) rn)
    rw [abs_le] at db ⊢
    constructor <;> nlinarith [sq_nonneg b,sq_nonneg (r*s),mul_nonneg rn (sq_nonneg s)]
  have expbd : Real.exp (-r^2/2)*(1+r)^2 ≤ Real.exp 19*Real.exp (-r^2/8) := by
    have h : (1+r)^2 ≤ (Real.exp r)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) 2
    calc
      _ ≤ Real.exp (-r^2/2)*(Real.exp r)^2 := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (r-3)]
  change |Real.exp (-r^2/2)*(1+b+(b^2-s^2)/2)| ≤ 4*Real.exp 19*Real.exp (-r^2/8)*s^3
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-r^2/2)*(4*(1+r)^2*s^2) := mul_le_mul_of_nonneg_left jet (Real.exp_pos _).le
    _ ≤ 4*Real.exp 19*Real.exp (-r^2/8)*s^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right expbd (show 0 ≤ 4*s^2 by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr sn)]

/-- Gaussian translation in a finite-dimensional real inner-product space.
Both the constant and the integrable dominating function are independent
of the direction and length of the increment. -/
theorem gaussianL1Taylor :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : E,
      Integrable (fun x => |shape (x-h)-secondJet x h|) ∧
      (∫ x, |shape (x-h)-secondJet x h|) ≤ C*‖h‖^3 := by
  let A := 4*Real.exp 19
  let mass := ∫ x : E, shape x
  let tail := ∫ x : E, envelope x
  have ap : 0 ≤ A := by dsimp [A]; positivity
  have mp : 0 ≤ mass := integral_nonneg (fun x => (Real.exp_pos _).le)
  have tp : 0 ≤ tail := integral_nonneg (fun x => (Real.exp_pos _).le)
  refine ⟨mass+A*tail,by positivity,?_⟩
  intro h
  let f := fun x : E => |shape (x-h)-secondJet x h|
  have cf : Continuous f := by dsimp [f,shape,secondJet]; fun_prop
  let g := fun x : E => (A*‖h‖^3)*envelope x
  have ig : Integrable g := envelopeIntegrable.const_mul _
  have hg : (∫ x, g x) = (A*tail)*‖h‖^3 := by
    dsimp [g,tail]; rw [integral_const_mul]; ring
  by_cases hs : ‖h‖ ≤ 1
  · have pt (x : E) : f x ≤ g x := by
      have t := smallGaussianShift ‖x‖ ‖h‖ (⟪x,h⟫_ℝ) (norm_nonneg _) (norm_nonneg _) hs
        (abs_real_inner_le_norm _ _)
      have id : -‖x-h‖^2/2 = -‖x‖^2/2+⟪x,h⟫_ℝ-‖h‖^2/2 := by
        rw [norm_sub_sq_real];ring
      dsimp [f,g,shape,secondJet,envelope,A]
      rw [id]; nlinarith only [t]
    have iff : Integrable f := ig.mono' cf.aestronglyMeasurable (ae_of_all _ (fun x => by
      simpa [f,Real.norm_eq_abs] using pt x))
    refine ⟨iff,?_⟩
    have hi := integral_mono iff ig pt
    rw [hg] at hi
    nlinarith only [hi,mul_nonneg mp (pow_nonneg (norm_nonneg h) 3)]
  · have big := le_of_not_ge hs
    have trans : Integrable (fun x : E => shape (x-h)) := shapeIntegrable.comp_sub_right h
    have pt (x : E) : f x ≤ shape (x-h)+g x := by
      have ht := abs_sub (shape (x-h)) (secondJet x h)
      rw [abs_of_nonneg (show 0 ≤ shape (x-h) from (Real.exp_pos _).le)] at ht
      dsimp [f,g,A]
      linarith only [ht,largeGaussianJet x h big]
    have iff : Integrable f := (trans.add ig).mono' cf.aestronglyMeasurable (ae_of_all _ (fun x => by
      simpa [f,Real.norm_eq_abs] using pt x))
    refine ⟨iff,?_⟩
    have hi := integral_mono iff (trans.add ig) pt
    change (∫ x, f x) ≤ ∫ x : E, shape (x-h)+g x at hi
    rw [integral_add trans ig,integral_sub_right_eq_self,hg] at hi
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) big 3
    change (∫ x, f x) ≤ _
    nlinarith only [hi,mul_le_mul_of_nonneg_left hh mp]

end GaussianIntegral


section ErrorProbabilities
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open Real

/-- Bernstein's exponential-moment bound for one centered truncated error. -/
theorem boundedErrorMGF (X : Ω → ℝ) (hX : Measurable X) (t B : ℝ)
    (bound : ∀ x, |X x| ≤ B) (small : |t| * B ≤ 1) (centered : ∫ x, X x ∂μ=0) :
    mgf X μ t ≤ exp (t^2*∫ x, (X x)^2 ∂μ) := by
  have hin : MemLp X 2 μ := MemLp.of_bound hX.aestronglyMeasurable B
    (ae_of_all _ (fun x => by simpa using bound x))
  have sb (x : Ω) : |t*X x| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)).trans small
  have he : Integrable (fun x => exp (t*X x)) μ := Integrable.mono'
    (integrable_const (exp 1)) (hX.const_mul t).exp.aestronglyMeasurable (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (abs_le.mp (sb x)).2))
  let F := fun x => 1+t*X x
  have hi : Integrable F μ := (integrable_const _).add ((hin.integrable one_le_two).const_mul t)
  have hi₂ : Integrable (fun x => t^2*(X x)^2) μ := hin.integrable_sq.const_mul _
  have pt (x : Ω) : exp (t*X x) ≤ F x+t^2*(X x)^2 := by
    dsimp [F]; nlinarith [(abs_le.mp (abs_exp_sub_one_sub_id_le (sb x))).2]
  have h := integral_mono he (hi.add hi₂) pt
  change mgf X μ t ≤ ∫ x, F x+t^2*(X x)^2 ∂μ at h
  rw [integral_add hi hi₂,integral_const_mul] at h
  have ef : (∫ x, F x ∂μ)=1 := by
    dsimp [F]; rw [integral_add (integrable_const _) ((hin.integrable one_le_two).const_mul t),
      integral_const_mul,centered]; simp
  rw [ef] at h
  exact h.trans (by linarith [Real.add_one_le_exp (t^2*∫ x, (X x)^2 ∂μ)])

/-- A finite union handles every partial sum at once. The endpoint
inequality holds for any choice of time indices, with no optional stopping. -/
theorem bernsteinGridMaximum {ι J : Type*} [Fintype J] (X : ι → Ω → ℝ)
    (ind : iIndepFun X μ) (meas : ∀ i, Measurable (X i)) (segments : J → Finset ι)
    (B V u t : ℝ) (ht : 0 ≤ t) (small : t*B ≤ 1)
    (bound : ∀ i x, |X i x| ≤ B) (center : ∀ i, ∫ x, X i x ∂μ=0)
    (var : ∀ j, (∑ i ∈ segments j, ∫ x, (X i x)^2 ∂μ) ≤ V) :
    μ.real (⋃ j, {x | u ≤ |∑ i ∈ segments j, X i x|}) ≤
      Fintype.card J * (2*exp (-t*u+t^2*V)) := by
  classical
  have one (j : J) (v : ℝ) (hv : |v|=t) :
      mgf (∑ i ∈ segments j, X i) μ v ≤ exp (t^2*V) := by
    rw [ind.mgf_sum meas]
    calc
      _ ≤ ∏ i ∈ segments j, exp (v^2*∫ x, (X i x)^2 ∂μ) :=
        Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => boundedErrorMGF _ (meas i)
          v B (bound i) (by rwa [hv]) (center i))
      _ ≤ _ := by
        rw [← Real.exp_sum,← Finset.mul_sum,← sq_abs v,hv]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (var j) (sq_nonneg _))
  have ex (j : J) (v : ℝ) : Integrable (fun x => exp (v*((∑ i ∈ segments j, X i) x))) μ := by
    have z : Measurable (∑ i ∈ segments j, X i) := by
      change Measurable (fun a => (∑ i ∈ segments j, X i) a)
      simp only [Finset.sum_apply]
      exact Finset.measurable_sum (segments j) (fun i _ => meas i)
    apply Integrable.mono' (integrable_const (exp (|v| * ((segments j).card*B))))
      (z.const_mul v).exp.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    calc
      _ ≤ |v*((∑ i ∈ segments j, X i) x)| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul,Finset.sum_apply]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have h := Finset.sum_le_sum (s := segments j) (fun i _ => bound i x)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using h)
  have both (j : J) : μ.real {x | u ≤ |∑ i ∈ segments j, X i x|} ≤ 2*exp (-t*u+t^2*V) := by
    let Z := ∑ i ∈ segments j, X i
    have plus := (measure_ge_le_exp_mul_mgf (X := Z) u ht (ex j t)).trans
      (mul_le_mul_of_nonneg_left (one j t (abs_of_nonneg ht)) (exp_pos _).le)
    have minus := (measure_le_le_exp_mul_mgf (X := Z) (-u) (neg_nonpos.mpr ht) (ex j (-t))).trans
      (mul_le_mul_of_nonneg_left (one j (-t) (by simp [abs_of_nonneg ht])) (exp_pos _).le)
    have inc : {x | u ≤ |∑ i ∈ segments j, X i x|} ⊆ {x | u ≤ Z x} ∪ {x | Z x ≤ -u} := by
      intro x hx
      change u ≤ |∑ i ∈ segments j, X i x| at hx
      change u ≤ Z x ∨ Z x ≤ -u
      simp only [Z,Finset.sum_apply]
      rcases le_or_gt 0 (∑ i ∈ segments j, X i x) with h|h
      · exact Or.inl (by rwa [abs_of_nonneg h] at hx)
      · exact Or.inr (by rw [abs_of_neg h] at hx;linarith)
    have h := (measureReal_mono (μ := μ) inc).trans (measureReal_union_le _ _)
    rw [← exp_add] at plus minus
    convert h.trans (add_le_add plus minus) using 1; simp; ring
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => both j)
  exact (measureReal_iUnion_fintype_le _).trans (by simpa using total)

/-- Insert the target and range into the variance-sensitive exponential
inequality. This choice automatically satisfies the truncation restriction. -/
theorem bernsteinParameter (u B V : ℝ) (hu : 0 < u) (hB : 0 ≤ B) (hV : 0 < V) :
    let t := u/(2*(V+B*u))
    0 ≤ t ∧ t*B ≤ 1 ∧ -t*u+t^2*V ≤ -u^2/(4*(V+B*u)) := by
  dsimp only
  have hp : 0 < V+B*u := by positivity
  refine ⟨by positivity,?_,?_⟩
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hB hu.le]
  · let q := V+B*u
    change -(u/(2*q))*u+(u/(2*q))^2*V ≤ -u^2/(4*q)
    have qpos : 0 < q := hp
    have paid : V ≤ q := by dsimp [q];linarith [mul_nonneg hB hu.le]
    calc
      _ ≤ -(u/(2*q))*u+(u/(2*q))^2*q := by gcongr
      _ = _ := by field_simp [qpos.ne'];ring

end ErrorProbabilities

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- In a normalized independent split, a first-power factor has mean
zero. Consequently the mixed terms need only moments through order p-2. -/
theorem independentSplitMoment (U V : Ω → ℝ) (p : ℕ) (hp : 4 ≤ p)
    (ind : IndepFun U V μ)
    (iu : ∀ j ≤ p, Integrable (fun x => (U x)^j) μ)
    (iv : ∀ j ≤ p, Integrable (fun x => (V x)^j) μ)
    (zu : ∫ x, U x ∂μ=0) (zv : ∫ x, V x ∂μ=0)
    (H : ℝ) (hn : 0 ≤ H)
    (lowU : ∀ j, 2 ≤ j → j ≤ p-2 → |∫ x, (U x)^j ∂μ| ≤ H)
    (lowV : ∀ j, 2 ≤ j → j ≤ p-2 → |∫ x, (V x)^j ∂μ| ≤ H) :
    (∫ x, (U x+V x)^p ∂μ) ≤ (∫ x, (U x)^p ∂μ)+(∫ x, (V x)^p ∂μ)+2^p*H^2 := by
  classical
  let u := fun j : ℕ => ∫ x, (U x)^j ∂μ
  let v := fun j : ℕ => ∫ x, (V x)^j ∂μ
  have indep (j k : ℕ) : IndepFun (fun x => (U x)^j) (fun x => (V x)^k) μ :=
    ind.comp (measurable_id.pow_const j) (measurable_id.pow_const k)
  have prodI (j : ℕ) (hj : j ≤ p) := (indep j (p-j)).integrable_mul (iu j hj) (iv _ (by omega))
  have split : (∫ x, (U x+V x)^p ∂μ) =
      ∑ j ∈ Finset.range (p+1), (u j*v (p-j))*(p.choose j) := by
    simp only [add_pow]
    have it (j : ℕ) (hj : j ∈ Finset.range (p+1)) :
        Integrable (fun x => (U x)^j*(V x)^(p-j)*(p.choose j:ℝ)) μ :=
      (prodI j (by have := Finset.mem_range.mp hj;omega)).mul_const _
    rw [integral_finset_sum _ it]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_mul_const]
    have hj' : j ≤ p := by have := Finset.mem_range.mp hj; omega
    exact congrArg (fun z : ℝ => z*(p.choose j)) ((indep j (p-j)).integral_mul_of_integrable
      (iu j hj') (iv _ (by omega)))
  have oneU : u 1=0 := by simpa [u] using zu
  have oneV : v 1=0 := by simpa [v] using zv
  have zeroU : u 0=1 := by simp [u]
  have zeroV : v 0=1 := by simp [v]
  have term (j : ℕ) (hj : j ≤ p) :
      (u j*v (p-j))*(p.choose j) ≤ (if j=0 then v p else 0)+(if j=p then u p else 0)
        +H^2*(p.choose j) := by
    have rest : (0:ℝ) ≤ H^2*(p.choose j) := by positivity
    by_cases h0 : j=0
    · subst j; simpa [zeroU,show 0 ≠ p by omega] using add_le_add_left rest (v p)
    by_cases hP : j=p
    · subst j; simp [h0,zeroV,sq_nonneg H]
    simp only [if_neg h0,if_neg hP,zero_add]
    by_cases h1 : j=1
    · rw [h1,oneU,zero_mul,zero_mul]; positivity
    by_cases h2 : p-j=1
    · rw [h2,oneV,mul_zero,zero_mul]; positivity
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ |u j*v (p-j)| := le_abs_self _
      _ ≤ H^2 := by
        rw [abs_mul,pow_two]
        exact mul_le_mul (lowU j (by omega) (by omega)) (lowV (p-j) (by omega) (by omega)) (abs_nonneg _) hn
  rw [split]
  have total := Finset.sum_le_sum (s := Finset.range (p+1)) (fun j hj =>
    term j (by have := Finset.mem_range.mp hj; omega))
  have weights : (∑ j ∈ Finset.range (p+1), (p.choose j:ℝ))=2^p := by
    exact_mod_cast Nat.sum_range_choose p
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,weights] at total
  simpa [u,v,add_comm,add_left_comm,mul_comm] using total

/-- Incorporate the splice error while keeping a contraction on the two
pure moments. r>1 can be arbitrarily close to 1 for each fixed p. -/
theorem perturbMomentPoint (x e r : ℝ) (hr : 1 < r) (p : ℕ) :
    |x+e|^p ≤ r^p*|x|^p + (1+(r-1)⁻¹)^p*|e|^p := by
  have h := abs_add_le x e
  have rp : 0 < r-1 := by linarith
  have pos : 0 ≤ 1+(r-1)⁻¹ := by positivity
  by_cases small : |e| ≤ (r-1)*|x|
  · have b : |x+e| ≤ r*|x| := by linarith
    have t := pow_le_pow_left₀ (abs_nonneg _) b p
    rw [mul_pow] at t
    exact t.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg pos _) (pow_nonneg (abs_nonneg _) _)))
  · have bound : |x| ≤ |e|/(r-1) := (le_div_iff₀ rp).2 (by linarith [le_of_not_ge small])
    rw [div_eq_inv_mul] at bound
    have t := pow_le_pow_left₀ (abs_nonneg _) (show |x+e| ≤ (1+(r-1)⁻¹)*|e| by linarith) p
    rw [mul_pow] at t
    exact t.trans (le_add_of_nonneg_left (mul_nonneg (pow_nonneg (by linarith : 0 ≤ r) _) (pow_nonneg (abs_nonneg _) _)))

/-- At fixed even order the normalized pure moments have total coefficient
at most 5/9. The mixed moments and the splice contribute a bounded D. -/
theorem uniformMomentFromSplit (M : ℕ → ℝ) (N : ℕ) (B D : ℝ)
    (initial : ∀ m ≤ N, m ≤ 1 → M m ≤ B)
    (step : ∀ m ≤ N, 2 ≤ m → M m ≤ (5/6)*max (M (m/2)) (M (m-m/2))+D) :
    ∀ m ≤ N, M m ≤ max B (6*D) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases small : m ≤ 1
    · exact (initial m hm small).trans (le_max_left ..)
    have a := ih (m/2) (by omega) (by omega)
    have b := ih (m-m/2) (by omega) (by omega)
    linarith only [step m hm (by omega), max_le a b,le_max_right B (6*D)]

end Moments


section JumpClock
open ProposalArrays
variable {L : Type*} [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

def acceptable (old : L → Bool) : Set (L × Bool) := {p | old p.1=true ∨ p.2=true}
def acceptedAt (old : L → Bool) (l : L) : Set (L × Bool) :=
  ({l} : Set L) ×ˢ (if old l then Set.univ else ({true} : Set Bool))

omit [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem acceptedUnion (old : L → Bool) : acceptable old=⋃ l, acceptedAt old l := by
  ext p
  rcases p with ⟨l,b⟩
  cases h : old l <;> cases b <;> simp [acceptable,acceptedAt,h]

noncomputable def proposalLaw (a : ℝ≥0∞) (ha : a ≤ 1) : Measure (L × Bool) :=
  (PMF.uniformOfFintype L).toMeasure.prod (PMF.bernoulli a ha).toMeasure

instance proposalProbability (a : ℝ≥0∞) (ha : a ≤ 1) : IsProbabilityMeasure (proposalLaw (L := L) a ha) := by
  unfold proposalLaw;infer_instance

theorem acceptedWeight (old : L → Bool) (a : ℝ≥0∞) (ha : a ≤ 1) (l : L) :
    proposalLaw a ha (acceptedAt old l)=(Fintype.card L:ℝ≥0∞)⁻¹*(if old l then 1 else a) := by
  rw [proposalLaw,acceptedAt,Measure.prod_prod,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  cases h : old l <;> simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),add_tsub_cancel_of_le ha]

/-- A complete row is read up to the first acceptance. With L the 2d
directions, the accepted direction has precisely the once-reinforced jump
law for the current marks. The countable union is over all possible waiting
times, and the all-rejected set has measure zero. -/
theorem genuineJumpLaw (old : L → Bool) (a : ℝ≥0∞) (ha : a ≤ 1) (apos : 0 < a) :
    let ν := proposalLaw (L := L) a ha
    let row := Measure.infinitePi (fun _ : ℕ => ν)
    let B := (acceptable old)ᶜ
    let w := fun l => if old l then (1:ℝ≥0∞) else a
    (∀ l, row (⋃ n, hits B (acceptedAt old l) n)=w l/(∑ i, w i)) ∧
      row (⋃ n, hits B (acceptable old) n)=1 := by
  classical
  let ν := proposalLaw (L := L) a ha
  let A := acceptable old
  let w := fun l => if old l then (1:ℝ≥0∞) else a
  let c := (Fintype.card L : ℝ≥0∞)⁻¹
  have am : MeasurableSet A := Set.to_countable _ |>.measurableSet
  have cm (l : L) : MeasurableSet (acceptedAt old l) := Set.to_countable _ |>.measurableSet
  have part : Pairwise (fun i j => Disjoint (acceptedAt old i) (acceptedAt old j)) := by
    intro i j h
    refine Set.disjoint_left.mpr (fun x hx hy => h ?_)
    exact (show x.1=i from hx.1).symm.trans (show x.1=j from hy.1)
  have mass : ν A=c*∑ i, w i := by
    dsimp [A];rw [acceptedUnion,measure_iUnion part cm,tsum_fintype]
    simp only [ν,acceptedWeight,← Finset.mul_sum,c,w]
  have cp : c ≠ 0 := (ENNReal.inv_pos.mpr (by simp)).ne'
  have cf : c ≠ ⊤ := by dsimp [c];simp [Fintype.card_ne_zero]
  have wp (l : L) : 0 < w l := by dsimp [w];split <;> simp_all
  have pos : ν A ≠ 0 := by
    rw [mass];exact (ENNReal.mul_pos cp ((lt_of_lt_of_le (wp (Classical.choice (inferInstance : Nonempty L))) (Finset.single_le_sum (f := w) (fun _ _ => zero_le _) (Finset.mem_univ _)))).ne').ne'
  have comp : 1-ν Aᶜ=ν A := by
    simpa only [compl_compl,measure_univ] using (measure_compl (μ := ν) am.compl (measure_ne_top _ _)).symm
  have disj (l : L) : Disjoint Aᶜ (acceptedAt old l) := by
    apply Set.disjoint_left.mpr
    intro x hn hc
    apply hn
    change x ∈ acceptable old
    rw [acceptedUnion];exact Set.mem_iUnion.mpr ⟨l,hc⟩
  constructor
  · intro l
    rw [firstHitLaw ν _ _ am.compl (cm l) (disj l),ENNReal.tsum_geometric,comp,
      show ν (acceptedAt old l)=c*w l from acceptedWeight old a ha l,mass,ENNReal.mul_inv (Or.inl cp) (Or.inl cf)]
    change (c⁻¹*(∑ i, w i)⁻¹)*(c*w l)=w l/(∑ i, w i)
    rw [div_eq_mul_inv]
    calc
      _ = (c⁻¹*c)*(w l*(∑ i, w i)⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel cp cf,one_mul]
  · rw [firstHitLaw ν _ _ am.compl am disjoint_compl_left,ENNReal.tsum_geometric,comp,
      ENNReal.inv_mul_cancel pos (measure_ne_top _ _)]

end JumpClock

/-- With f and g densities, their pointwise minimum realizes the overlap.
A setwise comparison on the single set {g<f} bounds the mass outside
the diagonal of the constructed coupling. -/
theorem coupleDensities {E : Type*} [MeasurableSpace E] (baseMeasure : Measure E)
    (f g : E → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (δ : ℝ≥0∞)
    [IsProbabilityMeasure (baseMeasure.withDensity f)] [IsProbabilityMeasure (baseMeasure.withDensity g)]
    (diag : MeasurableSet {z : E × E | z.1=z.2})
    (test : baseMeasure.withDensity f {x | g x < f x} ≤ baseMeasure.withDensity g {x | g x < f x}+δ) :
    ∃ π : Measure (E × E), π.fst=baseMeasure.withDensity f ∧ π.snd=baseMeasure.withDensity g ∧ π {z | z.1≠z.2} ≤ δ := by
  let μ := baseMeasure.withDensity f
  let ν := baseMeasure.withDensity g
  let α := baseMeasure.withDensity (fun x => min (f x) (g x))
  let S := {x | g x < f x}
  have hs : MeasurableSet S := measurableSet_lt hg hf
  have hμ : α ≤ μ := withDensity_mono (ae_of_all _ (fun x => min_le_left ..))
  have hν : α ≤ ν := withDensity_mono (ae_of_all _ (fun x => min_le_right ..))
  have eqS : α S=ν S := by
    simp only [α,ν,withDensity_apply _ hs]
    apply setLIntegral_congr_fun hs
    filter_upwards with x hx
    exact min_eq_right (le_of_lt hx)
  have eqC : α Sᶜ=μ Sᶜ := by
    simp only [α,μ,withDensity_apply _ hs.compl]
    apply setLIntegral_congr_fun hs.compl
    filter_upwards with x hx
    exact min_eq_left (le_of_not_gt hx)
  have h : 1 ≤ α univ+δ := by
    calc
      1 = μ S+μ Sᶜ := by rw [measure_add_measure_compl hs,measure_univ]
      _ ≤ (ν S+δ)+μ Sᶜ := add_le_add_right test _
      _ = α univ+δ := by rw [← eqS,← eqC,← measure_add_measure_compl hs];ac_rfl
  obtain ⟨π,p,q,b⟩ := overlapCoupling μ ν α hμ hν diag
  exact ⟨π,p,q,b.trans (tsub_le_iff_right.mpr (by simpa [add_comm] using h))⟩

/-- A 300th-moment union bound controls all within-group oscillations,
without requiring them to be independent. -/
theorem groupOscillationTail {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : J → Ω → ℝ) (meas : ∀ j, Measurable (W j))
    (T K : ℝ) (hT : 0 < T) (integ : ∀ j, Integrable (fun x => |W j x|^300) μ)
    (moment : ∀ j, (∫ x, |W j x|^300 ∂μ) ≤ K) :
    μ.real (⋃ j, {x | T ≤ |W j x|}) ≤ Fintype.card J*(K/T^300) := by
  have each (j : J) : μ.real {x | T ≤ |W j x|} ≤ K/T^300 := by
    let S := {x | T ≤ |W j x|}
    have hs : MeasurableSet S := measurableSet_le measurable_const (meas j).abs
    let g := S.indicator (fun _ : Ω => T^300)
    have ig : Integrable g μ := (integrable_const _).indicator hs
    have pt (x : Ω) : g x ≤ |W j x|^300 := by
      by_cases hx : x ∈ S
      · simp only [g,Set.indicator_of_mem hx];exact pow_le_pow_left₀ hT.le hx _
      · simp [g,hx,pow_nonneg (abs_nonneg (W j x)) 300]
    have h := (integral_mono ig (integ j) pt).trans (moment j)
    apply (le_div_iff₀ (pow_pos hT 300)).2
    simpa [g,integral_indicator hs,setIntegral_const,smul_eq_mul] using h
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
  exact (measureReal_iUnion_fintype_le _).trans (by simpa using total)

section SmoothLaws
open scoped InnerProductSpace
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The analytic bound passes through averaging over a random increment by
Fubini. The leading terms are the actual spatial Gaussian Taylor polynomials. -/
private theorem randomRemainder (C : ℝ)
    (estimate : ∀ h : E, Integrable (fun x => |shape (x-h)-secondJet x h|) ∧
      (∫ x, |shape (x-h)-secondJet x h|) ≤ C*‖h‖^3)
    (X : Ω → E) (hx : Measurable X) (mx : Integrable (fun w => ‖X w‖^3) μ) :
    let R := fun z : Ω × E => |shape (z.2-X z.1)-secondJet z.2 (X z.1)|
    Integrable R (μ.prod volume) ∧ (∫ z, R z ∂μ.prod volume) ≤ C*∫ w, ‖X w‖^3 ∂μ := by
  let R := fun z : Ω × E => |shape (z.2-X z.1)-secondJet z.2 (X z.1)|
  have rm : Measurable R := by dsimp [R,shape,secondJet];fun_prop
  have g (w : Ω) : (∫ x, ‖R (w,x)‖) ≤ C*‖X w‖^3 := by
    simpa [R,Real.norm_eq_abs] using (estimate (X w)).2
  have ig : Integrable R (μ.prod volume) := by
    apply (integrable_prod_iff rm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ (fun w => (estimate (X w)).1),?_⟩
    apply (mx.const_mul C).mono' rm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun x : E => norm_nonneg (R (w,x))))]
    exact g w
  refine ⟨ig,?_⟩
  change (∫ z, R z ∂μ.prod volume) ≤ _
  rw [integral_prod _ ig,← integral_const_mul]
  exact integral_mono ig.integral_prod_left (mx.const_mul C) (fun w => (estimate (X w)).2)

/-- One multivariate Gaussian smoothing replacement. The comparison is
between genuine mixture densities. Equal first and second moments cancel
their jets; only the two third absolute moments enter the error. Densities
are written without the common Gaussian normalizing constant. -/
theorem gaussianMixtureDifference :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : Ω → E), Measurable X → Measurable Y →
      Integrable (fun w => ‖X w‖^3) μ → Integrable (fun w => ‖Y w‖^3) μ →
      (∀ x, (∫ w, secondJet x (X w) ∂μ)=∫ w, secondJet x (Y w) ∂μ) →
      (∫ x, |(∫ w, shape (x-X w) ∂μ)-(∫ w, shape (x-Y w) ∂μ)|) ≤
        C*((∫ w, ‖X w‖^3 ∂μ)+(∫ w, ‖Y w‖^3 ∂μ)) := by
  obtain ⟨C,hC,estimate⟩ := gaussianL1Taylor (E := E)
  refine ⟨C,hC,?_⟩
  intro X Y hx hy mx my equal
  let R := fun (Z : Ω → E) (z : Ω × E) => |shape (z.2-Z z.1)-secondJet z.2 (Z z.1)|
  obtain ⟨ix,bx⟩ := randomRemainder C estimate X hx mx
  obtain ⟨iy,by'⟩ := randomRemainder C estimate Y hy my
  change Integrable (R X) (μ.prod volume) at ix
  change Integrable (R Y) (μ.prod volume) at iy
  have mshape (Z : Ω → E) (meas : Measurable Z) :
      Measurable (fun z : Ω × E => shape (z.2-Z z.1)) := by dsimp [shape]; fun_prop
  have integ (Z : Ω → E) (meas : Measurable Z) (x : E) : Integrable (fun w => shape (x-Z w)) μ := by
    apply (integrable_const (1:ℝ)).mono' ((mshape Z meas).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    filter_upwards with w
    simp [shape,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    nlinarith [sq_nonneg ‖x-Z w‖]
  have point : ∀ᵐ x : E, |(∫ w, shape (x-X w) ∂μ)-(∫ w, shape (x-Y w) ∂μ)| ≤
      (∫ w, R X (w,x) ∂μ)+(∫ w, R Y (w,x) ∂μ) := by
    filter_upwards [ix.prod_left_ae,iy.prod_left_ae] with x xok yok
    have side (Z : Ω → E) (meas : Measurable Z) (ok : Integrable (fun w => R Z (w,x)) μ) :
        |(∫ w, shape (x-Z w) ∂μ)-(∫ w, secondJet x (Z w) ∂μ)| ≤ ∫ w, R Z (w,x) ∂μ := by
      have m : Measurable (fun w => shape (x-Z w)-secondJet x (Z w)) := by dsimp [shape,secondJet];fun_prop
      have ir : Integrable (fun w => shape (x-Z w)-secondJet x (Z w)) μ :=
        ok.mono' m.aestronglyMeasurable (ae_of_all _ (fun w => le_rfl))
      have ij : Integrable (fun w => secondJet x (Z w)) μ := by
        convert (integ Z meas x).sub ir using 1
        ext w
        simp
      rw [← integral_sub (integ Z meas x) ij]
      exact abs_integral_le_integral_abs
    have a := abs_le.mp (side X hx xok)
    have b := abs_le.mp (side Y hy yok)
    rw [abs_le];constructor <;> linarith [equal x]
  let D := fun x => |(∫ w, shape (x-X w) ∂μ)-(∫ w, shape (x-Y w) ∂μ)|
  have dm : Measurable D := ((mshape X hx).stronglyMeasurable.integral_prod_left'.measurable.sub
    (mshape Y hy).stronglyMeasurable.integral_prod_left'.measurable).abs
  have id : Integrable D := (ix.integral_prod_right.add iy.integral_prod_right).mono' dm.aestronglyMeasurable (by
    simpa only [D,Real.norm_eq_abs,abs_abs] using point)
  have h := integral_mono_ae id (ix.integral_prod_right.add iy.integral_prod_right) point
  change (∫ x, D x) ≤ ∫ x, (∫ w, R X (w,x) ∂μ)+(∫ w, R Y (w,x) ∂μ) at h
  rw [integral_add ix.integral_prod_right iy.integral_prod_right,← integral_prod_symm _ ix,
    ← integral_prod_symm _ iy] at h
  change (∫ z, R X z ∂μ.prod volume) ≤ _ at bx
  change (∫ z, R Y z ∂μ.prod volume) ≤ _ at by'
  change (∫ x, D x) ≤ _
  linarith

end SmoothLaws

section BlockRecursion

/-- The loss in an independent balanced split is uniform over all even
orders p≥4, including odd lengths split as floor and ceiling. -/
theorem balancedPower (m : ℕ) (hm : 2 ≤ m) (p : ℕ) (hp : 4 ≤ p) :
    (Real.sqrt ((m/2:ℕ)/ (m:ℝ)))^p + (Real.sqrt ((m-m/2:ℕ)/(m:ℝ)))^p ≤ 5/9 := by
  let i := m/2
  let j := m-m/2
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ij : (i:ℝ)+j=m := by exact_mod_cast (show i+j=m by dsimp [i,j];omega)
  have il : (m:ℝ) ≤ 3*i := by exact_mod_cast (show m ≤ 3*i by dsimp [i];omega)
  have jl : (m:ℝ) ≤ 3*j := by exact_mod_cast (show m ≤ 3*j by dsimp [j];omega)
  let a := (i:ℝ)/m
  let b := (j:ℝ)/m
  have ab : a+b=1 := by dsimp [a,b];rw [← add_div,ij,div_self hm'.ne']
  have la : (1/3:ℝ) ≤ a := (le_div_iff₀ hm').2 (by linarith)
  have lb : (1/3:ℝ) ≤ b := (le_div_iff₀ hm').2 (by linarith)
  have four (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (Real.sqrt x)^p ≤ x^2 := by
    have root : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
    calc
      _ ≤ (Real.sqrt x)^4 := pow_le_pow_of_le_one (Real.sqrt_nonneg _) root hp
      _ = x^2 := by nlinarith [congrArg (fun z : ℝ => z^2) (Real.sq_sqrt h0)]
  have ha := four a (by linarith) (by linarith)
  have hb := four b (by linarith) (by linarith)
  change (Real.sqrt a)^p+(Real.sqrt b)^p ≤ _
  have hs : a*b ≥ 2/9 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr la) (sub_nonneg.mpr lb)]
  nlinarith [congrArg (fun z : ℝ => z^2) ab]

/-- The only lower order required in the binomial induction is p-2;
all intermediate moments of a normalized displacement follow pointwise. -/
theorem lowerMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (j q : ℕ) (hj : j ≤ q) (ij : Integrable (fun x => (X x)^j) μ)
    (iq : Integrable (fun x => |X x|^q) μ) :
    |∫ x, (X x)^j ∂μ| ≤ 1+∫ x, |X x|^q ∂μ := by
  have h (x : Ω) : |(X x)^j| ≤ 1+|X x|^q := by
    rw [abs_pow]
    rcases le_total |X x| 1 with hx|hx
    · have := pow_le_pow_left₀ (abs_nonneg _) hx j
      simp only [one_pow] at this;linarith [pow_nonneg (abs_nonneg (X x)) q]
    · linarith [pow_le_pow_right₀ hx hj]
  have hb := integral_mono ij.abs ((integrable_const (1:ℝ)).add iq) h
  change (∫ x, |(X x)^j| ∂μ) ≤ ∫ x, 1+|X x|^q ∂μ at hb
  rw [integral_add (integrable_const _) iq] at hb
  exact abs_integral_le_integral_abs.trans (by simpa using hb)

/-- From the actual one-split recurrence, iterating over even orders and
lengths gives constants uniform in the finite horizon. Constants may
depend on the order and the restart-error bounds, as in the manuscript. -/
theorem evenMomentBootstrap {T : Type*} (N : T → ℕ) (M : T → ℕ → ℕ → ℝ) (base : ℝ)
    (variance : ∀ t m, m ≤ N t → M t 2 m ≤ base)
    (split : ∀ j : ℕ, 1 ≤ j → ∀ H : ℝ, (∀ t m, m ≤ N t → M t (2*j) m ≤ H) →
      ∃ B D : ℝ, (∀ t m, m ≤ N t → m ≤ 1 → M t (2*(j+1)) m ≤ B) ∧
        ∀ t m, m ≤ N t → 2 ≤ m → M t (2*(j+1)) m ≤
          (5/6)*max (M t (2*(j+1)) (m/2)) (M t (2*(j+1)) (m-m/2))+D) :
    ∀ j : ℕ, 1 ≤ j → ∃ H : ℝ, ∀ t m, m ≤ N t → M t (2*j) m ≤ H := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j=0
    · subst j;exact ⟨base,variance⟩
    obtain ⟨H,hH⟩ := ih (by omega)
    obtain ⟨B,D,small,recur⟩ := split j (by omega) H hH
    exact ⟨max B (6*D),fun t => uniformMomentFromSplit _ (N t) B D (small t) (recur t)⟩

end BlockRecursion

section GaussianScaling
open scoped InnerProductSpace
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] in
private theorem jetIntegral (X : Ω → E) (hx : Measurable X) (mx : Integrable (fun w => ‖X w‖^3) μ)
    (x : E) :
    (∫ w, secondJet x (X w) ∂μ) = shape x*(1+(∫ w, ⟪x,X w⟫_ℝ ∂μ)+
      ((∫ w, (⟪x,X w⟫_ℝ)^2 ∂μ)-(∫ w, ‖X w‖^2 ∂μ))/2) := by
  have e (p : ℕ) (hp : p ≤ 3) : Integrable (fun w => ‖X w‖^p) μ := by
    apply ((integrable_const (1:ℝ)).add mx).mono' (hx.norm.pow_const p).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    rcases le_total ‖X w‖ 1 with h|h
    · have h' := pow_le_pow_left₀ (norm_nonneg _) h p
      simp only [one_pow] at h'
      change _ ≤ 1+‖X w‖^3
      linarith [pow_nonneg (norm_nonneg (X w)) 3]
    · change _ ≤ 1+‖X w‖^3
      linarith [pow_le_pow_right₀ h hp]
  have e₁ : Integrable (fun w => ‖X w‖) μ := by simpa using e 1 (by decide)
  have e₂ := e 2 (by decide)
  have mb : Measurable (fun w => ⟪x,X w⟫_ℝ) := ((continuous_const.inner continuous_id).measurable.comp hx : _)
  have b : Integrable (fun w => ⟪x,X w⟫_ℝ) μ := (e₁.const_mul ‖x‖).mono'
    mb.aestronglyMeasurable (ae_of_all _ (fun w => abs_real_inner_le_norm _ _))
  have b₂ : Integrable (fun w => (⟪x,X w⟫_ℝ)^2) μ := by
    apply (e₂.const_mul (‖x‖^2)).mono' (mb.pow_const 2).aestronglyMeasurable
    filter_upwards with w
    simpa [Real.norm_eq_abs,abs_pow,mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x (X w)) 2
  have h : Integrable (fun w => ((⟪x,X w⟫_ℝ)^2-‖X w‖^2)/2) μ := (b₂.sub e₂).div_const _
  simp only [secondJet,integral_const_mul]
  have e' := integral_add ((integrable_const (1:ℝ)).add b) h
  simp only [Pi.add_apply] at e'
  rw [e',integral_add (integrable_const _) b,integral_div,integral_sub b₂ e₂]
  simp

/-- On measuring space in units of the smoothing standard deviation ε,
moment matching gives an ε⁻³ bound without any dependence on the test
set. The integral is the L¹ distance of the two unnormalized densities. -/
theorem scaledGaussianReplacement :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), 0 < ε → ∀ (X Y : Ω → E), Measurable X → Measurable Y →
      Integrable (fun w => ‖X w‖^3) μ → Integrable (fun w => ‖Y w‖^3) μ →
      (∀ x : E, (∫ w, ⟪x,X w⟫_ℝ ∂μ)=∫ w, ⟪x,Y w⟫_ℝ ∂μ) →
      (∀ x : E, (∫ w, (⟪x,X w⟫_ℝ)^2 ∂μ)=∫ w, (⟪x,Y w⟫_ℝ)^2 ∂μ) →
      ((∫ w, ‖X w‖^2 ∂μ)=∫ w, ‖Y w‖^2 ∂μ) →
      (∫ x, |(∫ w, shape (x-ε⁻¹ • X w) ∂μ)-(∫ w, shape (x-ε⁻¹ • Y w) ∂μ)|) ≤
        C*(ε⁻¹)^3*((∫ w, ‖X w‖^3 ∂μ)+(∫ w, ‖Y w‖^3 ∂μ)) := by
  obtain ⟨C,c,est⟩ := gaussianMixtureDifference (E := E) (μ := μ)
  refine ⟨C,c,?_⟩
  intro ε he X Y hx hy mx my one two trace
  have sc (Z : Ω → E) (h : Integrable (fun w => ‖Z w‖^3) μ) :
      Integrable (fun w => ‖ε⁻¹ • Z w‖^3) μ := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),mul_pow] using h.const_mul (ε⁻¹^3)
  have h := est (fun w => ε⁻¹ • X w) (fun w => ε⁻¹ • Y w)
    (measurable_const.smul hx) (measurable_const.smul hy) (sc X mx) (sc Y my) (by
      intro x
      rw [jetIntegral _ (measurable_const.smul hx) (sc X mx),jetIntegral _ (measurable_const.smul hy) (sc Y my)]
      simp only [real_inner_smul_right,norm_smul,mul_pow,integral_const_mul,one,two,trace])
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),mul_pow,integral_const_mul,
    ← mul_add,mul_assoc] using h

end GaussianScaling

/-- Lift an actual smoothed endpoint coupling to two original endpoints.
The three joint laws (the coupled smoothed values and the two smoothing
experiments) are preserved simultaneously. Thus squared noise costs can
be integrated under their original laws. -/
theorem recoverEndpoints {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (diag : MeasurableSet {x : E × E | x.1=x.2})
    (π A B : Measure (E × E)) [IsProbabilityMeasure π] [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (left : π.fst=A.snd) (right : π.snd=B.snd) :
    ∃ τ : Measure (((E × E) × (E × E)) × (E × E)),
      τ.fst.fst=π ∧ τ.fst.snd=A ∧ τ.snd=B ∧
      ∀ᵐ z ∂τ, z.1.1.1=z.1.2.2 ∧ z.1.1.2=z.2.2 := by
  obtain ⟨ρ,prev,pa,matchA⟩ := ProposalArrays.extendCouplingAtGrid diag π A Prod.fst Prod.snd
    measurable_fst measurable_snd left
  haveI : IsProbabilityMeasure ρ := ⟨by rw [← Measure.fst_univ,prev,measure_univ]⟩
  let project := fun z : (E × E) × (E × E) => z.1.2
  have mp : Measurable project := measurable_snd.comp measurable_fst
  have law : ρ.map project=B.map Prod.snd := by
    change ρ.map (Prod.snd ∘ Prod.fst)=B.snd
    rw [← Measure.map_map measurable_snd measurable_fst]
    change ρ.fst.snd=B.snd
    rw [prev,right]
  obtain ⟨τ,pρ,pb,matchB⟩ := ProposalArrays.extendCouplingAtGrid diag ρ B _ _ mp measurable_snd law
  have m : ∀ᵐ z ∂τ.map Prod.fst, z.1.1=z.2.2 := by
    change ∀ᵐ z ∂τ.fst, _
    rwa [pρ]
  exact ⟨τ,pρ ▸ prev,pρ ▸ pa,pb,(ae_of_ae_map measurable_fst.aemeasurable m).and matchB⟩


section HighMoment

/-- A splice whose good and worst errors are G and W has a genuine
p-th moment bound under its original probability law. -/
theorem spliceMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (p : ℕ) (integ : Integrable (fun x => |Z x|^p) μ) (bad : Set Ω)
    (meas : MeasurableSet bad) (G W : ℝ) (hg : 0 ≤ G)
    (good : ∀ x ∉ bad, |Z x| ≤ G) (worst : ∀ x ∈ bad, |Z x| ≤ W) :
    (∫ x, |Z x|^p ∂μ) ≤ G^p+μ.real bad*W^p := by
  classical
  let f := bad.indicator (fun _ : Ω => W^p)
  have hi : Integrable f μ := (integrable_const _).indicator meas
  have every (x : Ω) : |Z x|^p ≤ G^p+f x := by
    by_cases h : x ∈ bad
    · simp only [f,Set.indicator_of_mem h]
      exact (pow_le_pow_left₀ (abs_nonneg _) (worst x h) _).trans (le_add_of_nonneg_left (pow_nonneg hg _))
    · simpa [f,h] using pow_le_pow_left₀ (abs_nonneg _) (good x h) p
  have b := integral_mono integ ((integrable_const (G^p)).add hi) every
  change (∫ x, |Z x|^p ∂μ) ≤ ∫ x, G^p+f x ∂μ at b
  rw [integral_add (integrable_const _) hi] at b
  simpa [f,integral_indicator meas,setIntegral_const,smul_eq_mul] using b

set_option maxRecDepth 4096 in
/-- The exceptional contribution is m^(300-198)=m^102. After taking
the 300th root this is the m^0.34 restart error in the manuscript. -/
theorem spliceOrder300 (m A J K P e : ℝ) (hm : 1 ≤ m) (tail : P ≤ K/m^198)
    (estimate : e ≤ (A*m^(0.06:ℝ))^300+P*(J*m)^300) :
    e ≤ (A^300+K*J^300)*m^102 := by
  have mp : 0 < m := by linarith
  have id : (m^(0.06:ℝ))^300=m^18 := by
    rw [← Real.rpow_natCast (m^(0.06:ℝ)) 300,← Real.rpow_mul mp.le,← Real.rpow_natCast m 18]
    norm_num
  have small := pow_le_pow_right₀ hm (by decide : 18 ≤ 102)
  have pp := mul_le_mul_of_nonneg_right tail (by positivity : 0 ≤ (J*m)^300)
  have scale : (K/m^198)*(J*m)^300=(K*J^300)*m^102 := by
    field_simp [mp.ne'];ring
  rw [scale] at pp
  rw [mul_pow,id] at estimate
  linarith only [estimate,pp,mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ A^300)]

/-- The deterministic within-group and splice losses and the exceptional
probabilities can be combined without conditioning on success. -/
theorem pathFailureBudget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F E₁ E₂ E₃ E₄ : Set Ω} (sub : F ⊆ ((E₁ ∪ E₂) ∪ E₃) ∪ E₄)
    (a b c d target : ℝ) (h₁ : μ.real E₁ ≤ a) (h₂ : μ.real E₂ ≤ b)
    (h₃ : μ.real E₃ ≤ c) (h₄ : μ.real E₄ ≤ d) (pay : a+b+c+d ≤ target) :
    μ.real F ≤ target := by
  have h := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
  linarith [measureReal_union_le (μ := μ) (E₁ ∪ E₂) E₃,measureReal_union_le (μ := μ) E₁ E₂]

end HighMoment

open scoped Topology in
/-- Quantitatively, the within-group Markov term and the Bernstein term
together fit within m^(-15), for arbitrary fixed prefactors, eventually. -/
theorem eventualGridBudget (A B c : ℝ) (hc : 0 < c) :
    ∀ᶠ m : ℝ in atTop, A*m^(-20.8:ℝ)+B*m^(0.2:ℝ)*Real.exp (-c*m^(0.018:ℝ)) ≤ m^(-15:ℝ) := by
  have dec : Tendsto (fun m : ℝ => m^(-5.8:ℝ)) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : 0 < (5.8:ℝ)))).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with m hm
    simp only [Function.comp_apply,Real.rpow_neg hm]
  have p := dec.const_mul A
  have q := (bernsteinTail 15.2 0.018 c (by norm_num) hc).const_mul B
  have sum : Tendsto (fun m : ℝ => A*m^(-5.8:ℝ)+B*(m^(15.2:ℝ)*Real.exp (-c*m^(0.018:ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using p.add q
  filter_upwards [sum.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),eventually_gt_atTop (0:ℝ)] with m h hm
  have mul (x y : ℝ) := (Real.rpow_add hm x y).symm
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm (15:ℝ))
  rw [add_mul, mul_assoc A, mul (-20.8) 15, mul (-15) 15,
    show (B*m^(0.2:ℝ)*Real.exp (-c*m^(0.018:ℝ)))*m^(15:ℝ)=
      B*((m^(0.2:ℝ)*m^(15:ℝ))*Real.exp (-c*m^(0.018:ℝ))) by ring,mul 0.2 15]
  norm_num at *
  exact h.le


section EndpointMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A numerical bound for the normalized endpoint of a *coupled* split.
All quantities on the right are moments of the two independent pieces
or of the splice error. -/
theorem coupledMomentStep (U V Z : Ω → ℝ) (p : ℕ) (hp : 4 ≤ p) (even : Even p)
    (ind : IndepFun U V μ)
    (iu : ∀ j ≤ p, Integrable (fun x => (U x)^j) μ)
    (iv : ∀ j ≤ p, Integrable (fun x => (V x)^j) μ)
    (iz : Integrable (fun x => |Z x|^p) μ)
    (isu : Integrable (fun x => (U x+V x)^p) μ)
    (ie : Integrable (fun x => |Z x-(U x+V x)|^p) μ)
    (zu : ∫ x, U x ∂μ=0) (zv : ∫ x, V x ∂μ=0)
    (H D L : ℝ) (hH : 0 ≤ H)
    (lowU : ∀ j, 2 ≤ j → j ≤ p-2 → |∫ x, (U x)^j ∂μ| ≤ H)
    (lowV : ∀ j, 2 ≤ j → j ≤ p-2 → |∫ x, (V x)^j ∂μ| ≤ H)
    (pure : (∫ x, (U x)^p ∂μ)+(∫ x, (V x)^p ∂μ) ≤ (5/9)*L)
    (cost : (∫ x, |Z x-(U x+V x)|^p ∂μ) ≤ D) :
    let r := (3/2:ℝ)^((p:ℝ)⁻¹)
    (∫ x, |Z x|^p ∂μ) ≤ (5/6)*L+(3/2)*2^p*H^2+(1+(r-1)⁻¹)^p*D := by
  let r := (3/2:ℝ)^((p:ℝ)⁻¹)
  have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (inv_pos.mpr pp)
  have id : r^p=(3/2:ℝ) := by
    dsimp [r];rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3/2),
      inv_mul_cancel₀ pp.ne',Real.rpow_one]
  let K := (1+(r-1)⁻¹)^p
  have kn : 0 ≤ K := by
    dsimp [K]
    have hpos : 0 < r-1 := sub_pos.mpr hr
    positivity
  have pt (x : Ω) : |Z x|^p ≤ (3/2)*(U x+V x)^p+K*|Z x-(U x+V x)|^p := by
    have h := perturbMomentPoint (U x+V x) (Z x-(U x+V x)) r hr p
    have eqn : U x+V x+(Z x-(U x+V x))=Z x := by ring
    simpa only [eqn,even.pow_abs,id,K] using h
  have h := integral_mono iz ((isu.const_mul (3/2)).add (ie.const_mul K)) pt
  change (∫ x, |Z x|^p ∂μ) ≤ ∫ x, (3/2)*(U x+V x)^p+K*|Z x-(U x+V x)|^p ∂μ at h
  rw [integral_add (isu.const_mul _) (ie.const_mul _),integral_const_mul,integral_const_mul] at h
  have hsum := independentSplitMoment U V p hp ind iu iv zu zv H hH lowU lowV
  change _ ≤ (5/6)*L+(3/2)*2^p*H^2+K*D
  linarith only [h,hsum,pure,mul_le_mul_of_nonneg_left cost kn]

omit [IsProbabilityMeasure μ] in
/-- The larger of the two half-path maxima requires no independence. -/
theorem twoMaxMoments (U V : Ω → ℝ) (p : ℕ)
    (u : ∀ x, 0 ≤ U x) (v : ∀ x, 0 ≤ V x)
    (iU : Integrable (fun x => U x ^ p) μ) (iV : Integrable (fun x => V x ^ p) μ)
    (iM : Integrable (fun x => (max (U x) (V x)) ^ p) μ) :
    (∫ x, (max (U x) (V x)) ^ p ∂μ) ≤ (∫ x, U x ^ p ∂μ) + ∫ x, V x ^ p ∂μ := by
  rw [← integral_add iU iV]
  apply integral_mono iM (iU.add iV)
  intro x
  change (max (U x) (V x))^p ≤ U x ^ p + V x ^ p
  rcases le_total (U x) (V x) with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (u x) p)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (v x) p)

end EndpointMoments

/-- Construct a coupling with the quantitative squared-distance bound from
two marginal moment bounds and a setwise comparison of the densities.
No moment assumption is made on a joint law or on a mismatch event. -/
theorem smoothedEndpointCoupling {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (baseMeasure : Measure E) (f g : E → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (baseMeasure.withDensity f)] [IsProbabilityMeasure (baseMeasure.withDensity g)]
    (k A H : ℝ) (hk : 1 ≤ k) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (test : baseMeasure.withDensity f {x | g x < f x} ≤ baseMeasure.withDensity g {x | g x < f x}
      + ENNReal.ofReal (A*k^(-0.20:ℝ)))
    (If : Integrable (fun x : E => ‖x‖^300) (baseMeasure.withDensity f))
    (Ig : Integrable (fun x : E => ‖x‖^300) (baseMeasure.withDensity g))
    (Mf : (∫ x : E, ‖x‖^300 ∂(baseMeasure.withDensity f)) ≤ H)
    (Mg : (∫ x : E, ‖x‖^300 ∂(baseMeasure.withDensity g)) ≤ H) :
    ∃ π : Measure (E × E), π.fst=baseMeasure.withDensity f ∧ π.snd=baseMeasure.withDensity g ∧
      Integrable (fun z : E × E => dist z.1 z.2^2) π ∧
      (∫ z, dist z.1 z.2^2 ∂π) ≤ (A+2^300*(H+H))*k^(-0.19:ℝ) := by
  have diag : MeasurableSet {z : E × E | z.1=z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  obtain ⟨π,pl,pr,mismatch⟩ := coupleDensities baseMeasure f g hf hg _ diag test
  haveI : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ,pl,measure_univ]⟩
  let W := fun z : E × E => dist z.1 z.2
  let T := fun z : E × E => ‖z.1‖^300+‖z.2‖^300
  have mapL : MeasurePreserving Prod.fst π (baseMeasure.withDensity f) := ⟨measurable_fst,pl⟩
  have mapR : MeasurePreserving Prod.snd π (baseMeasure.withDensity g) := ⟨measurable_snd,pr⟩
  have il : Integrable (fun z : E × E => ‖z.1‖^300) π := (mapL.integrable_comp If.aestronglyMeasurable).2 If
  have ir : Integrable (fun z : E × E => ‖z.2‖^300) π := (mapR.integrable_comp Ig.aestronglyMeasurable).2 Ig
  have it : Integrable T π := il.add ir
  have upper (z : E × E) : W z^300 ≤ (2:ℝ)^300*T z := by
    have d : W z ≤ ‖z.1‖+‖z.2‖ := by simpa [W,dist_eq_norm] using norm_sub_le z.1 z.2
    rcases le_total ‖z.1‖ ‖z.2‖ with h|h
    · have b : W z ≤ 2*‖z.2‖ := by linarith
      refine (pow_le_pow_left₀ dist_nonneg b 300).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) 300)) (by positivity)
    · have b : W z ≤ 2*‖z.1‖ := by linarith
      refine (pow_le_pow_left₀ dist_nonneg b 300).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) 300)) (by positivity)
  have wm : Measurable W := measurable_fst.dist measurable_snd
  have iw : Integrable (fun z => W z^300) π := (it.const_mul (2^300:ℝ)).mono'
    (wm.pow_const 300).aestronglyMeasurable (ae_of_all _ (fun z => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (show 0 ≤ W z from dist_nonneg) 300)] using upper z))
  have i2 : Integrable (fun z => W z^2) π := by
    apply ((integrable_const (1:ℝ)).add iw).mono' (wm.pow_const 2).aestronglyMeasurable
    filter_upwards with z
    change ‖W z^2‖ ≤ 1+W z^300
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    rcases le_total (W z) 1 with h|h
    · have e := pow_le_pow_left₀ dist_nonneg h 2
      linarith only [e,pow_nonneg (show 0 ≤ W z from dist_nonneg) 300]
    · exact (pow_le_pow_right₀ h (by decide : 2 ≤ 300)).trans (le_add_of_nonneg_left zero_le_one)
  have moment := integral_mono iw (it.const_mul (2^300:ℝ)) upper
  change (∫ z, W z^300 ∂π) ≤ ∫ z, (2:ℝ)^300*T z ∂π at moment
  rw [integral_const_mul] at moment
  have tc : (∫ z, T z ∂π) ≤ H+H := by
    change (∫ z, ‖z.1‖^300+‖z.2‖^300 ∂π) ≤ _
    rw [integral_add il ir]
    have meas300 : Measurable (fun x : E => ‖x‖^300) := measurable_id.norm.pow_const 300
    have ml := integral_map (μ := π) measurable_fst.aemeasurable (f := fun x : E => ‖x‖^300) meas300.aestronglyMeasurable
    have mr := integral_map (μ := π) measurable_snd.aemeasurable (f := fun x : E => ‖x‖^300) meas300.aestronglyMeasurable
    rw [← ml,← mr,mapL.map_eq,mapR.map_eq]
    exact add_le_add Mf Mg
  have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top mismatch
  rw [ENNReal.toReal_ofReal (mul_nonneg hA (Real.rpow_nonneg (by linarith) _))] at hp
  have b := mismatchMomentBound π {z | z.1≠z.2} diag.compl W (fun _ => dist_nonneg)
    (fun z h => dist_eq_zero.mpr (by simpa using h)) i2 iw (k^(0.001:ℝ)) (Real.rpow_pos_of_pos (by linarith) _)
  exact ⟨π,pl,pr,i2,mismatchRate k _ _ _ A _ hk hA (by positivity) hp
    (moment.trans (mul_le_mul_of_nonneg_left tc (by positivity))) b⟩

section Truncation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Removing the exceptional tail changes the mean of a centered increment
by at most its 300th moment divided by the truncation level to power 299. -/
theorem truncationBias (X : Ω → ℝ) (T : ℝ) (hT : 0 < T) (hx : Measurable X)
    (ix : Integrable X μ) (mx : Integrable (fun x => |X x|^300) μ)
    (center : (∫ x, X x ∂μ)=0) :
    |∫ x in {w | |X w| ≤ T}, X x ∂μ| ≤ (∫ x, |X x|^300 ∂μ)/T^299 := by
  let S := {w | |X w| ≤ T}
  have hs : MeasurableSet S := measurableSet_le hx.abs measurable_const
  have id := integral_add_compl hs ix
  rw [center] at id
  have zn : (∫ x in S, X x ∂μ) = -(∫ x in Sᶜ, X x ∂μ) := by linarith
  change |∫ x in S, X x ∂μ| ≤ _
  rw [zn,abs_neg]
  have upper (x : Ω) (h : x ∈ Sᶜ) : |X x| ≤ |X x|^300/T^299 := by
    change ¬ |X x| ≤ T at h
    have u : T ≤ |X x| := (lt_of_not_ge h).le
    apply (le_div_iff₀ (pow_pos hT _)).2
    calc
      _ ≤ |X x| * |X x|^299 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le u 299) (abs_nonneg _)
      _ = _ := by rw [pow_succ (|X x|) 299,mul_comm]
  have b := norm_integral_le_integral_norm (μ := μ.restrict Sᶜ) X
  rw [Real.norm_eq_abs] at b
  have hi : (∫ x in Sᶜ, ‖X x‖ ∂μ) ≤ ∫ x in Sᶜ, |X x|^300/T^299 ∂μ :=
    integral_mono_ae ix.norm.integrableOn (mx.div_const _).integrableOn
      ((ae_restrict_iff' hs.compl).2 (ae_of_all _ upper))
  have all := setIntegral_le_integral (μ := μ) (s := Sᶜ) (mx.div_const (T^299))
    (ae_of_all _ (fun x => div_nonneg (pow_nonneg (abs_nonneg _) _) (pow_pos hT _).le))
  exact (b.trans hi).trans (all.trans_eq (integral_div _ _))
end Truncation

section ConcreteBlock
open ProposalArrays
variable {G I L : Type*} [AddCommGroup G] [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L]

/-- The centered split estimate on the actual two disjoint proposal
intervals. The full block retains its marks across the cut. Only the two
comparison blocks start fresh. The scale is absorbed in the observable φ. -/
theorem arrayBlockMomentStep (T : Table G I L) (root : I) (φ : G → ℝ)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (m n p : ℕ)
    (hp : 4 ≤ p) (even : Even p) :
    let μ := Measure.pi (fun _ : Fin m ⊕ Fin n => ν)
    let value := fun rows : List (Rows I L) => φ (run T (0,root,∅) rows).1
    let left := fun w : Fin m ⊕ Fin n → Rows I L => List.ofFn (fun i => w (.inl i))
    let right := fun w : Fin m ⊕ Fin n → Rows I L => List.ofFn (fun j => w (.inr j))
    let X := fun w => value (left w)
    let Y := fun w => value (right w)
    let F := fun w => value (left w ++ right w)
    let U := fun w => X w-(∫ z, X z ∂μ)
    let V := fun w => Y w-(∫ z, Y z ∂μ)
    let Z := fun w => F w-(∫ z, F z ∂μ)
    ∀ (H D K : ℝ), 0 ≤ H →
      (∀ j, 2 ≤ j → j ≤ p-2 → |∫ w, (U w)^j ∂μ| ≤ H) →
      (∀ j, 2 ≤ j → j ≤ p-2 → |∫ w, (V w)^j ∂μ| ≤ H) →
      ((∫ w, (U w)^p ∂μ)+(∫ w, (V w)^p ∂μ) ≤ (5/9)*K) →
      ((∫ w, |Z w-(U w+V w)|^p ∂μ) ≤ D) →
      (∫ w, |Z w|^p ∂μ) ≤ (5/6)*K+(3/2)*2^p*H^2+
        (1+((3/2:ℝ)^((p:ℝ)⁻¹)-1)⁻¹)^p*D := by
  intro μ value left right X Y F U V Z H D K hH lu lv pure err
  have xy : IndepFun X Y μ := (freshArrayLaw ν m n
    (fun w => value (List.ofFn w)) (fun w => value (List.ofFn w))
    (measurable_of_countable _) (measurable_of_countable _)).1
  have uv : IndepFun U V μ := xy.comp (measurable_id.sub_const _) (measurable_id.sub_const _)
  have centered (A : (Fin m ⊕ Fin n → Rows I L) → ℝ) :
      (∫ w, A w-(∫ z, A z ∂μ) ∂μ)=0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _)]
    simp
  exact coupledMomentStep U V Z p hp even uv (fun _ _ => Integrable.of_finite)
    (fun _ _ => Integrable.of_finite) Integrable.of_finite Integrable.of_finite
    Integrable.of_finite (centered X) (centered Y) H D K hH lu lv pure err
end ConcreteBlock

/-- An error at a time inside a group is bounded by the splice error,
the error at that group's left endpoint and the two within-group
oscillations. Time may range over a real interval. -/
theorem pathErrorFromGrid {Ω I J E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (group : I → J)
    (walk pieces brownian : Ω → I → E) (leftWalk leftBrownian : Ω → J → E)
    (s u v w : ℝ) (A B C D : ℝ)
    (splice : μ.real {z | ∃ t, s < dist (walk z t) (pieces z t)} ≤ A)
    (grid : μ.real {z | ∃ j, u < dist (leftWalk z j) (leftBrownian z j)} ≤ B)
    (first : μ.real {z | ∃ t, v < dist (pieces z t) (leftWalk z (group t))} ≤ C)
    (second : μ.real {z | ∃ t, w < dist (leftBrownian z (group t)) (brownian z t)} ≤ D) :
    μ.real {z | ∃ t, s+u+v+w < dist (walk z t) (brownian z t)} ≤ A+B+C+D := by
  refine pathFailureBudget μ ?_ A B C D _ splice grid first second le_rfl
  intro z hz
  rcases hz with ⟨t,ht⟩
  by_contra avoid
  simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_exists,not_lt] at avoid
  have a := dist_triangle (walk z t) (pieces z t) (brownian z t)
  have b := dist_triangle (pieces z t) (leftWalk z (group t)) (brownian z t)
  have c := dist_triangle (leftWalk z (group t)) (leftBrownian z (group t)) (brownian z t)
  linarith [avoid.1.1.1 t,avoid.1.1.2 (group t),avoid.1.2 t,avoid.2 t]

/-- One independent common translation preserves a uniform discrepancy
bound on tests. In the replacement argument the common translation is
the sum of all increments except the one being replaced. -/
theorem averagedReplacement {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F G : Ω → ℝ)
    (hF : Integrable F μ) (hG : Integrable G μ) (δ : ℝ)
    (step : ∀ᵐ z ∂μ, |F z-G z| ≤ δ) :
    |(∫ z, F z ∂μ)-(∫ z, G z ∂μ)| ≤ δ := by
  rw [← integral_sub hF hG]
  have h := norm_integral_le_integral_norm (μ := μ) (fun z => F z-G z)
  rw [Real.norm_eq_abs] at h
  have le := integral_mono_ae (hF.sub hG).norm (integrable_const δ) step
  exact h.trans (by simpa using le)

/-- Disintegrating two smoothing experiments along their second components
transfers a mean-square coupling estimate to their original endpoints. -/
theorem unsmoothedEndpointCoupling {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    (π A B : Measure (E × E)) [IsProbabilityMeasure π] [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (left : π.fst=A.snd) (right : π.snd=B.snd)
    (iπ : Integrable (fun z : E × E => dist z.1 z.2^2) π)
    (iA : Integrable (fun z : E × E => dist z.1 z.2^2) A)
    (iB : Integrable (fun z : E × E => dist z.1 z.2^2) B) :
    ∃ η : Measure (E × E), η.fst=A.fst ∧ η.snd=B.fst ∧
      (∫ z, dist z.1 z.2^2 ∂η) ≤ 3*((∫ z, dist z.1 z.2^2 ∂A)+
        (∫ z, dist z.1 z.2^2 ∂π)+(∫ z, dist z.1 z.2^2 ∂B)) := by
  let E₂ := E × E
  let S := (E₂ × E₂) × E₂
  let c := fun z : E₂ => dist z.1 z.2 ^ 2
  have mc : Measurable c := (measurable_fst.dist measurable_snd).pow_const 2
  obtain ⟨τ,lπ,lA,lB,matchCoords⟩ := recoverEndpoints (measurableSet_eq_fun measurable_fst measurable_snd) π A B left right
  let p : S → E₂ := fun z => z.1.1
  let a : S → E₂ := fun z => z.1.2
  let b : S → E₂ := Prod.snd
  let endpoints : S → E₂ := fun z => ((a z).1,(b z).1)
  have mp : Measurable p := measurable_fst.comp measurable_fst
  have ma : Measurable a := measurable_snd.comp measurable_fst
  have mb : Measurable b := measurable_snd
  have me : Measurable endpoints := (measurable_fst.comp ma).prodMk (measurable_fst.comp mb)
  have P : MeasurePreserving p τ π := ⟨mp,by
    change τ.map (Prod.fst ∘ Prod.fst)=π
    rw [← Measure.map_map measurable_fst measurable_fst];exact lπ⟩
  have L : MeasurePreserving a τ A := ⟨ma,by
    change τ.map (Prod.snd ∘ Prod.fst)=A
    rw [← Measure.map_map measurable_snd measurable_fst];exact lA⟩
  have R : MeasurePreserving b τ B := ⟨mb,lB⟩
  have ip : Integrable (fun z => c (p z)) τ := (P.integrable_comp iπ.aestronglyMeasurable).2 iπ
  have ia : Integrable (fun z => c (a z)) τ := (L.integrable_comp iA.aestronglyMeasurable).2 iA
  have ib : Integrable (fun z => c (b z)) τ := (R.integrable_comp iB.aestronglyMeasurable).2 iB
  have bound : ∀ᵐ z ∂τ, c (endpoints z) ≤ 3*(c (a z)+c (p z)+c (b z)) := by
    filter_upwards [matchCoords] with z hz
    have h := unsmoothSquaredDistance (a z).1 (b z).1 (p z).1 (p z).2
    change (p z).1=(a z).2 ∧ (p z).2=(b z).2 at hz
    calc
      _ ≤ _ := h
      _ = _ := by dsimp only [c];rw [hz.1,hz.2,dist_comm (b z).2 (b z).1]
  have ibd : Integrable (fun z => 3*(c (a z)+c (p z)+c (b z))) τ := ((ia.add ip).add ib).const_mul 3
  have ie : Integrable (fun z => c (endpoints z)) τ := ibd.mono' (mc.comp me).aestronglyMeasurable (by
    filter_upwards [bound] with z h
    simpa only [c,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (dist (endpoints z).1 (endpoints z).2))] using h)
  have h := integral_mono_ae ie ibd bound
  have transport (f : S → E₂) (ν : Measure E₂) (pres : MeasurePreserving f τ ν) :
      (∫ z, c (f z) ∂τ)=∫ x, c x ∂ν := by
    rw [← pres.map_eq,integral_map pres.measurable.aemeasurable mc.aestronglyMeasurable]
  refine ⟨τ.map endpoints,?_,?_,?_⟩
  · change (τ.map endpoints).map Prod.fst=A.map Prod.fst
    rw [Measure.map_map measurable_fst me,← L.map_eq,Measure.map_map measurable_fst ma];rfl
  · change (τ.map endpoints).map Prod.snd=B.map Prod.fst
    rw [Measure.map_map measurable_snd me,← R.map_eq,Measure.map_map measurable_fst mb];rfl
  · change (∫ z, c z ∂τ.map endpoints) ≤ _
    rw [integral_map me.aemeasurable mc.aestronglyMeasurable]
    have iap : Integrable (fun z => c (a z)+c (p z)) τ := ia.add ip
    rw [integral_const_mul,integral_add iap ib,integral_add ia ip,
      transport a A L,transport p π P,transport b B R] at h
    exact h

/-- Construct the original endpoint grid under marginal moment, density
and smoothing-noise estimates. The two grid laws and the one-group
mean-square error all refer to the same coupling. -/
theorem constructEndpointGrid {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    (baseMeasure : Measure E) (f g : E → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (baseMeasure.withDensity f)] [IsProbabilityMeasure (baseMeasure.withDensity g)]
    (k : ℕ) (hk : 1 ≤ (k:ℝ)) (A H N : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (test : baseMeasure.withDensity f {x | g x < f x} ≤ baseMeasure.withDensity g {x | g x < f x}
      + ENNReal.ofReal (A*(k:ℝ)^(-0.20:ℝ)))
    (If : Integrable (fun x : E => ‖x‖^300) (baseMeasure.withDensity f))
    (Ig : Integrable (fun x : E => ‖x‖^300) (baseMeasure.withDensity g))
    (Mf : (∫ x : E, ‖x‖^300 ∂(baseMeasure.withDensity f)) ≤ H)
    (Mg : (∫ x : E, ‖x‖^300 ∂(baseMeasure.withDensity g)) ≤ H)
    (P Q : Measure (E × E)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (left : P.snd=baseMeasure.withDensity f) (right : Q.snd=baseMeasure.withDensity g)
    (ip : Integrable (fun z : E × E => dist z.1 z.2^2) P)
    (iq : Integrable (fun z : E × E => dist z.1 z.2^2) Q)
    (noise : (∫ z, dist z.1 z.2^2 ∂P)+(∫ z, dist z.1 z.2^2 ∂Q) ≤ N*(k:ℝ)^(-0.19:ℝ)) :
    ∃ η : Measure (E × E), η.fst=P.fst ∧ η.snd=Q.fst ∧
      (∫ z, dist z.1 z.2^2 ∂η) ≤ (3*(A+2^300*(H+H)+N))*(k:ℝ)^(-0.19:ℝ) ∧
      let grid := Measure.pi (fun _ : Fin k => η)
      grid.map (fun z i => (z i).1) = Measure.pi (fun _ : Fin k => P.fst) ∧
      grid.map (fun z i => (z i).2) = Measure.pi (fun _ : Fin k => Q.fst) := by
  obtain ⟨π,pl,pr,iπ,hπ⟩ := smoothedEndpointCoupling baseMeasure f g hf hg _ A H hk hA hH test If Ig Mf Mg
  haveI : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ,pl,measure_univ]⟩
  obtain ⟨η,el,er,hη⟩ := unsmoothedEndpointCoupling π P Q (pl.trans left.symm) (pr.trans right.symm) iπ ip iq
  haveI : IsProbabilityMeasure η := ⟨by rw [← Measure.fst_univ,el,Measure.fst_univ,measure_univ]⟩
  refine ⟨η,el,er,?_,?_⟩
  · linarith only [hη,hπ,noise]
  · simpa only [el,er] using independentGrid η k

#print axioms overlapCoupling
#print axioms independentGrid
#print axioms missLaw
#print axioms hitLaw
#print axioms firstHitLaw
#print axioms smallGaussianShift
#print axioms gaussianL1Taylor
#print axioms boundedErrorMGF
#print axioms bernsteinGridMaximum
#print axioms bernsteinParameter
#print axioms independentSplitMoment
#print axioms perturbMomentPoint
#print axioms uniformMomentFromSplit
#print axioms acceptedWeight
#print axioms genuineJumpLaw
#print axioms coupleDensities
#print axioms groupOscillationTail
#print axioms gaussianMixtureDifference
#print axioms balancedPower
#print axioms lowerMoment
#print axioms evenMomentBootstrap
#print axioms scaledGaussianReplacement
#print axioms recoverEndpoints
#print axioms spliceMoment
#print axioms spliceOrder300
#print axioms pathFailureBudget
#print axioms eventualGridBudget
#print axioms coupledMomentStep
#print axioms twoMaxMoments
#print axioms smoothedEndpointCoupling
#print axioms truncationBias
#print axioms arrayBlockMomentStep
#print axioms pathErrorFromGrid
#print axioms averagedReplacement
#print axioms unsmoothedEndpointCoupling
#print axioms constructEndpointGrid

end GridCoupling


namespace PathMaximum
set_option maxRecDepth 4096

open ProbabilityTheory ProposalArrays
open scoped ProbabilityTheory

variable {G I L : Type*} [NormedAddCommGroup G]

/-- Displacement at a tick of a fresh path, in the manuscript's Y coordinates. -/
noncomputable def pos (T : Table G I L) (i : I) (w : List (Rows I L)) (t : ℕ) : G :=
  (run T (0,i,∅) (w.take t)).1

noncomputable def peak (T : Table G I L) (i : I) (w : List (Rows I L)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t : Fin (w.length+1) => ‖pos T i w t.val‖)

theorem at_le_peak (T : Table G I L) (i : I) (w : List (Rows I L)) (t : ℕ) (ht : t ≤ w.length) :
    ‖pos T i w t‖ ≤ peak T i w :=
  Finset.le_sup' (fun t : Fin (w.length+1) => ‖pos T i w t.val‖) (Finset.mem_univ ⟨t,by omega⟩)

theorem peak_nonneg (T : Table G I L) (i : I) (w : List (Rows I L)) : 0 ≤ peak T i w :=
  (norm_nonneg _).trans (at_le_peak T i w 0 (Nat.zero_le _))

/-- Linear interpolation between two observed ticks stays inside the same
closed ball as its two endpoints. -/
theorem interpolated_le_peak [NormedSpace ℝ G] (T : Table G I L) (s : I) (w : List (Rows I L))
    (j : ℕ) (hj : j+1 ≤ w.length) (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    ‖(1-θ) • pos T s w j + θ • pos T s w (j+1)‖ ≤ peak T s w := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg h₀]
  have h := add_le_add (mul_le_mul_of_nonneg_left (at_le_peak T s w j (by omega)) (sub_nonneg.mpr h₁))
    (mul_le_mul_of_nonneg_left (at_le_peak T s w (j+1) hj) h₀)
  linarith only [h]

/-- Compare the continuation with its marks retained to a fresh continuation
from the type at the cut. The position at the cut is subtracted exactly once. -/
def SpliceOK (T : Table G I L) (i : I) (u v : List (Rows I L)) (e : ℝ) : Prop :=
  let s := run T (0,i,∅) u
  ∀ t ≤ v.length, ‖(run T s (v.take t)).1 - s.1 - pos T s.2.1 v t‖ ≤ e

theorem peak_split (T : Table G I L) (i : I) (u v : List (Rows I L)) (e : ℝ)
    (good : SpliceOK T i u v e) :
    let s := run T (0,i,∅) u
    peak T i (u++v) ≤ max (peak T i u) (‖s.1‖+peak T s.2.1 v+e) := by
  let s := run T (0,i,∅) u
  apply Finset.sup'_le
  intro t _
  by_cases h : t.val ≤ u.length
  · have cut : (u++v).take t.val=u.take t.val := List.take_append_of_le_length h
    exact (by simpa only [pos,cut] using at_le_peak T i u t.val h : ‖pos T i (u++v) t.val‖ ≤ peak T i u) |>.trans (le_max_left _ _)
  · let b := t.val-u.length
    have hb : b ≤ v.length := by have := t.isLt; simp only [List.length_append] at this; dsimp [b]; omega
    have cut : (u++v).take t.val=u++v.take b := by
      simp only [List.take_append_eq_append_take,List.take_of_length_le (by omega : u.length ≤ t.val),b]
    have z : pos T i (u++v) t.val = (run T s (v.take b)).1 := by
      simp only [pos,cut,run,List.foldl_append,s]
    let d := (run T s (v.take b)).1-s.1-pos T s.2.1 v b
    have hd : ‖d‖ ≤ e := good b hb
    have id : (run T s (v.take b)).1=s.1+pos T s.2.1 v b+d := by dsimp [d];abel
    refine le_trans ?_ (le_max_right _ _)
    rw [z,id]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add_left (at_le_peak T s.2.1 v b hb) _)) hd)

/-- Concatenating two independently sampled finite words gives the iid
word of the combined length. The observable may depend on every prefix. -/
theorem wordIntegral {A : Type*} [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] (m n : ℕ) (F : List A → ℝ) :
    (∫ w : Fin (m+n) → A, F (List.ofFn w) ∂Measure.pi (fun _ => ν)) =
    ∫ z : (Fin m → A) × (Fin n → A), F (List.ofFn z.1 ++ List.ofFn z.2)
      ∂(Measure.pi (fun _ => ν)).prod (Measure.pi (fun _ => ν)) := by
  let e := finSumFinEquiv (m := m) (n := n)
  let split := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => A)).symm
  let join := MeasurableEquiv.piCongrLeft (fun _ : Fin (m+n) => A) e
  have mp := (measurePreserving_piCongrLeft (fun _ : Fin (m+n) => ν) e).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => ν))
  have eqn (z : (Fin m → A) × (Fin n → A)) : List.ofFn (join (split z))=List.ofFn z.1++List.ofFn z.2 := by
    rw [List.ofFn_add]
    congr 1
    · apply congrArg List.ofFn;funext i
      exact MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => A) (split z) (.inl i)
    · apply congrArg List.ofFn;funext i
      exact MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => A) (split z) (.inr i)
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (fun z => congrArg F (eqn z)))

/-- A large prefix endpoint pays for the right-hand maximum through its
second moment. No moment of an interpolated path is assumed. -/
theorem halfPeakPoint (T X U Y b : ℝ) (ht : 0 ≤ T) (hx : 0 ≤ X) (hu : 0 ≤ U)
    (hy : 0 ≤ Y) (hb : 0 < b) (ux : U ≤ X)
    (bound : T ≤ max X (U+Y+b)) :
    T^300 ≤ (6/5:ℝ)^300*(X^300+Y^300)+(12*b)^300+
      (12:ℝ)^300*(U^2/b^2)*Y^300 := by
  have rem : 0 ≤ (12:ℝ)^300*(U^2/b^2)*Y^300 := by positivity
  have left (h : T ≤ (6/5)*X) : T^300 ≤ (6/5:ℝ)^300*(X^300+Y^300) := by
    refine (pow_le_pow_left₀ ht h 300).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hy 300)) (by positivity)
  have right (h : T ≤ (6/5)*Y) : T^300 ≤ (6/5:ℝ)^300*(X^300+Y^300) := by
    refine (pow_le_pow_left₀ ht h 300).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hx 300)) (by positivity)
  by_cases h₁ : T ≤ (6/5)*X
  · linarith only [left h₁,rem,pow_nonneg (show 0 ≤ 12*b by positivity) 300]
  by_cases h₂ : T ≤ (6/5)*Y
  · linarith only [right h₂,rem,pow_nonneg (show 0 ≤ 12*b by positivity) 300]
  have pp : 0 ≤ (6/5:ℝ)^300*(X^300+Y^300) :=
    mul_nonneg (pow_nonneg (by norm_num) _) (add_nonneg (pow_nonneg hx _) (pow_nonneg hy _))
  by_cases h₃ : T ≤ 12*b
  · linarith only [pow_le_pow_left₀ ht h₃ 300,pp,rem]
  have h : T ≤ U+Y+b := by rcases max_cases X (U+Y+b) with h|h <;> rw [h.1] at bound <;> linarith
  have big : b ≤ U := by linarith
  have ybig : T ≤ 12*Y := by linarith
  have ratio : 1 ≤ U^2/b^2 := (le_div_iff₀ (sq_pos_of_pos hb)).2 (by nlinarith [sq_le_sq' (by linarith : -U ≤ b) big])
  have rr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio (by positivity : 0 ≤ (12:ℝ)^300)) (pow_nonneg hy 300)
  have zz := pow_le_pow_left₀ ht ybig 300
  rw [mul_pow] at zz
  simp only [mul_one] at rr
  linarith only [zz,rr,pp,pow_nonneg (show 0 ≤ 12*b by positivity) 300]

theorem halfCoefficient (m i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (bi : i ≤ (2/3)*m) (bj : j ≤ (2/3)*m) :
    (6/5:ℝ)^300*(i^150+j^150) ≤ (1/4)*m^150 := by
  have h := add_le_add (pow_le_pow_left₀ hi bi 150) (pow_le_pow_left₀ hj bj 150)
  rw [mul_pow] at h
  have r : (6/5:ℝ)^300*((2/3)^150+(2/3)^150) ≤ 1/4 := by norm_num
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (6/5:ℝ)^300)
    _ = (6/5:ℝ)^300*((2/3)^150+(2/3)^150)*m^150 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right r (pow_nonneg (by linarith : 0 ≤ m) _)


/-- A deterministic finite-range bound for the actual walk, including holds. -/
theorem runRange (T : Table G I L) (J : ℝ) (hj : 0 ≤ J)
    (edge : ∀ i l d b, T i l=some (d,b) → ‖d‖ ≤ J)
    (s : G × I × Marks G I) (w : List (Rows I L)) :
    ‖(run T s w).1‖ ≤ ‖s.1‖+J*w.length := by
  classical
  induction w generalizing s with
  | nil => simp [run]
  | cons r w ih =>
    have inc : ‖(localTick T r s.2.1 s.2.2).1‖ ≤ J := by
      unfold localTick
      split
      · simpa using hj
      · rename_i d z h
        dsimp only
        split
        · exact edge _ _ _ _ h
        · simpa using hj
    have step := (norm_add_le s.1 (localTick T r s.2.1 s.2.2).1).trans (add_le_add_left inc _)
    have h := ih (tick T r s)
    change ‖(run T (tick T r s) w).1‖ ≤ _
    change ‖(run T (tick T r s) w).1‖ ≤ ‖s.1+(localTick T r s.2.1 s.2.2).1‖+J*w.length at h
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem peakRange (T : Table G I L) (J : ℝ) (hj : 0 ≤ J)
    (edge : ∀ i l d b, T i l=some (d,b) → ‖d‖ ≤ J) (i : I) (w : List (Rows I L)) :
    peak T i w ≤ J*w.length := by
  apply Finset.sup'_le
  intro t _
  have h := runRange T J hj edge (0,i,∅) (w.take t.val)
  have len : (w.take t.val).length ≤ w.length := by simp
  exact (by simpa [pos] using h : ‖pos T i w t.val‖ ≤ J*(w.take t.val).length).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast len) hj)

/-- At the end of the k² pieces the remainder is shorter than k².
The range estimate applies with every mark carried in from the pieces. -/
theorem unusedWalkInterval (T : Table G I L) (J : ℝ) (hJ : 0 ≤ J)
    (edge : ∀ i l x t, T i l=some (x,t) → ‖x‖ ≤ J)
    (s : G × I × Marks G I) (m k : ℕ) (hk : 0 < k)
    (w : List (Rows I L)) (len : w.length=m%(k^2))
    (cutoff : (k:ℝ) ≤ (m:ℝ)^(0.20:ℝ)) (t : ℕ) :
    ‖(run T s (w.take t)).1-s.1‖ ≤ J*(m:ℝ)^(0.40:ℝ) := by
  have tr := translatedRun T s.1 (0,s.2) (w.take t)
  have start : translate s.1 (0,s.2)=s := by simp [translate]
  rw [start] at tr
  have eqn : (run T s (w.take t)).1-s.1=(run T (0,s.2) (w.take t)).1 := by
    rw [tr];simp [translate]
  rw [eqn]
  have h := runRange T J hJ edge (0,s.2) (w.take t)
  simp only [norm_zero,zero_add] at h
  have n : (w.take t).length ≤ k^2 := by
    exact (show (w.take t).length ≤ w.length by simp).trans (len ▸ (Nat.mod_lt _ (pow_pos hk 2)).le)
  have u : ((w.take t).length:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast n
  have id : ((m:ℝ)^(0.20:ℝ))^2=(m:ℝ)^(0.40:ℝ) := by
    rw [← Real.rpow_natCast ((m:ℝ)^(0.20:ℝ)) 2,← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  exact h.trans (mul_le_mul_of_nonneg_left (u.trans ((pow_le_pow_left₀ (Nat.cast_nonneg k) cutoff 2).trans_eq id)) hJ)

section ProductMoment
variable {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]

/-- Integrate the half-path inequality first over the unused proposals.
The suffix type and the prefix endpoint may be arbitrarily dependent. -/
theorem productMoment (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (T : A × B → ℝ) (X U : A → ℝ) (Y : A → B → ℝ) (bad : Set (A × B))
    (b W M : ℝ) (hb : 0 < b)
    (ht : ∀ z, 0 ≤ T z) (hx : ∀ x, 0 ≤ X x) (hu : ∀ x, 0 ≤ U x) (hy : ∀ x y, 0 ≤ Y x y)
    (ux : ∀ x, U x ≤ X x) (cap : ∀ z ∈ bad, T z ≤ W)
    (good : ∀ z ∉ bad, T z ≤ max (X z.1) (U z.1+Y z.1 z.2+b))
    (suffix : ∀ x, (∫ y, Y x y^300 ∂Q) ≤ M) :
    (∫ z, T z^300 ∂P.prod Q) ≤ (6/5:ℝ)^300*((∫ x, X x^300 ∂P)+M)+(12*b)^300+
       ((12:ℝ)^300/b^2)*(∫ x, U x^2 ∂P)*M+(P.prod Q).real bad*W^300 := by
  classical
  let r := (6/5:ℝ)^300
  let c := (12:ℝ)^300/b^2
  have hr : 0 ≤ r := by dsimp [r];positivity
  have hc : 0 ≤ c := by dsimp [c];positivity
  let f := fun z : A × B => r*(X z.1^300+Y z.1 z.2^300)+(12*b)^300+c*U z.1^2*Y z.1 z.2^300
  let loss := bad.indicator (fun _ : A × B => W^300)
  have pos (z : A × B) : 0 ≤ f z :=
    add_nonneg (add_nonneg (mul_nonneg hr (add_nonneg (pow_nonneg (hx _) _) (pow_nonneg (hy _ _) _)))
      (pow_nonneg (by positivity : 0 ≤ 12*b) _)) (mul_nonneg (mul_nonneg hc (sq_nonneg _)) (pow_nonneg (hy _ _) _))
  have pt (z : A × B) : T z^300 ≤ f z + loss z := by
    by_cases bz : z ∈ bad
    · simp only [loss,Set.indicator_of_mem bz]
      exact (pow_le_pow_left₀ (ht z) (cap z bz) 300).trans (le_add_of_nonneg_left (pos z))
    · simp only [loss,Set.indicator_of_not_mem bz,add_zero]
      have h := halfPeakPoint _ _ _ _ _ (ht z) (hx _) (hu _) (hy _ _) hb (ux _) (good z bz)
      dsimp [f,r,c]
      convert h using 1;ring
  have atX (x : A) : (∫ y, f (x,y) ∂Q) ≤ r*(X x^300+M)+(12*b)^300+c*U x^2*M := by
    let yfun := fun y => Y x y^300
    have eqn (y : B) : f (x,y) = (r*X x^300+(12*b)^300)+(r+c*U x^2)*yfun y := by dsimp [f,yfun];ring
    simp_rw [eqn]
    rw [integral_add (integrable_const _) (Integrable.of_finite : Integrable (fun y => (r+c*U x^2)*yfun y) Q),integral_const_mul]
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul,one_mul]
    have hh := mul_le_mul_of_nonneg_left (suffix x) (add_nonneg hr (mul_nonneg hc (sq_nonneg (U x))))
    dsimp [yfun]
    linarith only [hh]
  have total := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite atX
  change (∫ x, ∫ y, f (x,y) ∂Q ∂P) ≤ ∫ x, r*(X x^300+M)+(12*b)^300+c*U x^2*M ∂P at total
  have eqn (x : A) : r*(X x^300+M)+(12*b)^300+c*U x^2*M =
      r*(X x^300)+(r*M+(12*b)^300)+(c*M)*(U x^2) := by ring
  simp_rw [eqn] at total
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul,integral_const_mul,integral_const] at total
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul,one_mul] at total
  have h := integral_mono (μ := P.prod Q) Integrable.of_finite Integrable.of_finite pt
  change _ ≤ ∫ z, f z + loss z ∂P.prod Q at h
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_prod f Integrable.of_finite] at h
  have hbad : MeasurableSet bad := (Set.to_countable _).measurableSet
  have hl : (∫ z, loss z ∂P.prod Q)=(P.prod Q).real bad*W^300 := by simp [loss,integral_indicator hbad,setIntegral_const,smul_eq_mul]
  rw [hl] at h
  change _ ≤ r*((∫ x, X x^300 ∂P)+M)+(12*b)^300+c*(∫ x, U x^2 ∂P)*M+_
  linarith only [h,total]
end ProductMoment

/-- The induction closes with one constant for every horizon and starting
type. Large constants from order 300 are fixed before the induction. -/
theorem halfBudget (i j m V J L C P E X U : ℝ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hm : 1 ≤ m) (bi : i ≤ (2/3)*m) (bj : j ≤ (2/3)*m)
    (hJ : 0 ≤ J) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (budget : 4*(12:ℝ)^300*V ≤ L)
    (absorb : 2*((12:ℝ)^300*L^150+J^300) ≤ C)
    (px : X ≤ C*i^150) (pu : U ≤ V*m) (tail : P ≤ 1/m^200)
    (bound : E ≤ (6/5:ℝ)^300*(X+C*j^150)+(12*Real.sqrt (L*m))^300+
      ((12:ℝ)^300/(Real.sqrt (L*m))^2)*U*(C*j^150)+P*(J*m)^300) :
    E ≤ C*m^150 := by
  have mp : 0 < m := by linarith
  have lp : 0 < L := by linarith
  have lm : 0 ≤ L*m := (mul_pos lp mp).le
  have sq := Real.sq_sqrt lm
  have sp : (Real.sqrt (L*m))^300=(L*m)^150 := by
    rw [show 300=2*150 by decide,pow_mul,sq]
  rw [mul_pow 12,sp,mul_pow L,sq] at bound
  have half := halfCoefficient m i j hi hj bi bj
  have main : (6/5:ℝ)^300*(X+C*j^150) ≤ (1/4)*C*m^150 := by
    calc
      _ ≤ (6/5:ℝ)^300*(C*i^150+C*j^150) :=
        mul_le_mul_of_nonneg_left (add_le_add_right px _) (by positivity)
      _ = C*((6/5:ℝ)^300*(i^150+j^150)) := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left half hC]
  have coeff : ((12:ℝ)^300/(L*m))*U ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left pu (by positivity : 0 ≤ (12:ℝ)^300/(L*m))).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos lp mp)]
    linarith only [mul_le_mul_of_nonneg_right budget mp.le]
  have jp := pow_le_pow_left₀ hj (show j ≤ m by linarith) 150
  have rare := (mul_le_mul_of_nonneg_right coeff (mul_nonneg hC (pow_nonneg hj 150))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left jp hC) (by norm_num : (0:ℝ) ≤ 1/4))
  have ex := mul_le_mul_of_nonneg_right tail (pow_nonneg (mul_nonneg hJ mp.le) 300)
  have id : (1/m^200)*(J*m)^300=J^300*m^100 := by
    rw [mul_pow,show m^300=m^200*m^100 by rw [← pow_add]]
    field_simp;ring
  rw [id] at ex
  have worst := ex.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 100 ≤ 150)) (pow_nonneg hJ _))
  linarith only [bound,main,rare,worst,mul_le_mul_of_nonneg_right absorb (pow_nonneg mp.le 150)]

private theorem indicatorMass {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (D : Set A) (hd : MeasurableSet D) :
    (∫ x, D.indicator (fun _ => (1:ℝ)) x ∂μ)=μ.real D := by
  rw [integral_indicator hd,setIntegral_const]
  simp [smul_eq_mul]

section Concrete
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

noncomputable abbrev words (ν : Measure (Rows I L)) (n : ℕ) := Measure.pi (fun _ : Fin n => ν)

noncomputable def peakMoment (T : Table G I L) (ν : Measure (Rows I L)) (i : I) (n : ℕ) : ℝ :=
  ∫ w, (peak T i (List.ofFn w))^300 ∂words ν n

noncomputable def endpointSecond (T : Table G I L) (ν : Measure (Rows I L)) (i : I) (n : ℕ) : ℝ :=
  ∫ w, ‖(run T (0,i,∅) (List.ofFn w)).1‖^2 ∂words ν n

/-- The deterministic-cut splice hypothesis S(i+j), expressed on the
two independent halves of the proposal word. -/
def BadCut (T : Table G I L) (s : I) (i j : ℕ) : Set ((Fin i → Rows I L) × (Fin j → Rows I L)) :=
  {z | ¬SpliceOK T s (List.ofFn z.1) (List.ofFn z.2) (((i+j:ℕ):ℝ)^(0.06:ℝ))}

theorem peakMomentStep (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (J V L₀ C : ℝ) (hJ : 0 ≤ J) (hV : 0 ≤ V) (hC : 0 ≤ C) (hl : 1 ≤ L₀)
    (budget : 4*(12:ℝ)^300*V ≤ L₀) (absorb : 2*((12:ℝ)^300*L₀^150+J^300) ≤ C)
    (edge : ∀ i l d b, T i l=some (d,b) → ‖d‖ ≤ J)
    (s : I) (i j : ℕ) (hm : 1 ≤ i+j) (bi : 3*i ≤ 2*(i+j)) (bj : 3*j ≤ 2*(i+j))
    (second : endpointSecond T ν s i ≤ V*(i:ℝ))
    (first : peakMoment T ν s i ≤ C*(i:ℝ)^150)
    (next : ∀ t, peakMoment T ν t j ≤ C*(j:ℝ)^150)
    (splice : ((words ν i).prod (words ν j)).real (BadCut T s i j) ≤ 1/((i+j:ℕ):ℝ)^200) :
    peakMoment T ν s (i+j) ≤ C*((i+j:ℕ):ℝ)^150 := by
  classical
  let m : ℝ := (i+j:ℕ)
  have hm' : (1:ℝ) ≤ m := by dsimp [m];exact_mod_cast hm
  have mp : 0 < m := by linarith
  have lp : 0 < L₀ := by linarith
  let b := Real.sqrt (L₀*m)
  have bp : 0 < b := Real.sqrt_pos.2 (mul_pos lp mp)
  have eb : m^(0.06:ℝ) ≤ b := by
    rw [show b=Real.sqrt (L₀*m) from rfl,Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hm' (by norm_num : (0.06:ℝ) ≤ 1/2)).trans
      (Real.rpow_le_rpow mp.le (by nlinarith only [mul_le_mul_of_nonneg_right hl mp.le]) (by norm_num))
  let S := fun x : Fin i → Rows I L => run T (0,s,∅) (List.ofFn x)
  let U := fun x => ‖(S x).1‖
  let X := fun x : Fin i → Rows I L => peak T s (List.ofFn x)
  let Y := fun (x : Fin i → Rows I L) (y : Fin j → Rows I L) => peak T (S x).2.1 (List.ofFn y)
  let F := fun z : (Fin i → Rows I L) × (Fin j → Rows I L) => peak T s (List.ofFn z.1 ++ List.ofFn z.2)
  have ux (x) : U x ≤ X x := by
    simpa only [U,X,S,pos,List.take_length] using at_le_peak T s (List.ofFn x) (List.ofFn x).length le_rfl
  have cap (z) (_ : z ∈ BadCut T s i j) : F z ≤ J*m := by
    simpa [F,m] using peakRange T J hJ edge s (List.ofFn z.1++List.ofFn z.2)
  have good (z) (ok : z ∉ BadCut T s i j) : F z ≤ max (X z.1) (U z.1+Y z.1 z.2+b) := by
    have hg : SpliceOK T s (List.ofFn z.1) (List.ofFn z.2) (m^(0.06:ℝ)) := Classical.not_not.mp ok
    exact (peak_split T s _ _ _ hg).trans (max_le_max_left _ (add_le_add_left eb _))
  have h := productMoment (words ν i) (words ν j) F X U Y (BadCut T s i j)
    b (J*m) (C*(j:ℝ)^150) bp
    (fun _ => peak_nonneg ..) (fun _ => peak_nonneg ..) (fun _ => norm_nonneg _) (fun _ _ => peak_nonneg ..)
    ux cap good (fun x => next (S x).2.1)
  have ir : (i:ℝ) ≤ (2/3)*m := by
    have a : 3*(i:ℝ) ≤ 2*m := by dsimp [m];exact_mod_cast bi
    linarith
  have jr : (j:ℝ) ≤ (2/3)*m := by
    have a : 3*(j:ℝ) ≤ 2*m := by dsimp [m];exact_mod_cast bj
    linarith
  have su : (∫ x, U x^2 ∂words ν i) ≤ V*m := second.trans (mul_le_mul_of_nonneg_left (by dsimp [m];exact_mod_cast (Nat.le_add_right i j) : (i:ℝ) ≤ m) hV)
  rw [peakMoment,wordIntegral ν i j (fun w => peak T s w^300)]
  exact halfBudget _ _ m V J L₀ C _ _ _ _ (Nat.cast_nonneg i) (Nat.cast_nonneg j) hm' ir jr hJ hC hl
    budget absorb first su splice h

/-- Uniformity in the finite horizon is part of the quantifier order.
V is the second moment constant of a fresh endpoint at every starting type. -/
theorem uniformFreshPathMaximumForLaws (T : Table G I L)
    (J V : ℝ) (hJ : 0 ≤ J) (hV : 0 ≤ V) (edge : ∀ i l d b, T i l=some (d,b) → ‖d‖ ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure (Rows I L)) [IsProbabilityMeasure ν], ∀ N : ℕ,
      (∀ s m, m ≤ N → endpointSecond T ν s m ≤ V*(m:ℝ)) →
      (∀ s i j, 2 ≤ i+j → i+j ≤ N →
        ((words ν i).prod (words ν j)).real (BadCut T s i j) ≤ 1/((i+j:ℕ):ℝ)^200) →
      ∀ m ≤ N, ∀ s, peakMoment T ν s m ≤ C*(m:ℝ)^150 := by
  classical
  let L₀ := 1+4*(12:ℝ)^300*V
  let C := 2*((12:ℝ)^300*L₀^150+J^300)
  have hl : 1 ≤ L₀ := by dsimp [L₀];linarith only [mul_nonneg (by positivity : 0 ≤ 4*(12:ℝ)^300) hV]
  have budget : 4*(12:ℝ)^300*V ≤ L₀ := by dsimp [L₀];linarith
  have hc : 0 ≤ C := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
    (pow_nonneg (by linarith : 0 ≤ L₀) _)) (pow_nonneg hJ _))
  refine ⟨C,hc,?_⟩
  intro ν _ N second splice m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hN s
    by_cases small : m ≤ 1
    · have all (w : Fin m → Rows I L) : peak T s (List.ofFn w)^300 ≤ (J*(m:ℝ))^300 := by
        apply pow_le_pow_left₀ (peak_nonneg ..)
        simpa using peakRange T J hJ edge s (List.ofFn w)
      have h := integral_mono (μ := words ν m) Integrable.of_finite (integrable_const _) all
      change peakMoment T ν s m ≤ _ at h
      simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul,one_mul] at h
      have jc : J^300 ≤ C := by dsimp [C];linarith only [pow_nonneg hJ 300,mul_nonneg (by positivity : 0 ≤ (12:ℝ)^300) (pow_nonneg (by linarith : 0 ≤ L₀) 150)]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with rfl|rfl
      · simpa using h
      · simpa using (h.trans (by simpa using jc : _ ≤ C*(1:ℝ)^150))
    · let i := m/2
      let j := m-i
      have hi : i < m := by dsimp [i];omega
      have hj : j < m := by dsimp [i,j];omega
      have sum : i+j=m := by dsimp [i,j];omega
      rw [← sum]
      apply peakMomentStep T ν J V L₀ C hJ hV hc hl budget le_rfl edge s i j
      · omega
      · dsimp [i,j];omega
      · dsimp [i,j];omega
      · exact second s i (by omega)
      · exact ih i hi (by omega) s
      · exact fun t => ih j hj (by omega) t
      · exact splice s i j (by omega) (by omega)

theorem uniformFreshPathMaximum (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (J V : ℝ) (hJ : 0 ≤ J) (hV : 0 ≤ V) (edge : ∀ i l d b, T i l=some (d,b) → ‖d‖ ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (∀ s m, m ≤ N → endpointSecond T ν s m ≤ V*(m:ℝ)) →
      (∀ s i j, 2 ≤ i+j → i+j ≤ N →
        ((words ν i).prod (words ν j)).real (BadCut T s i j) ≤ 1/((i+j:ℕ):ℝ)^200) →
      ∀ m ≤ N, ∀ s, peakMoment T ν s m ≤ C*(m:ℝ)^150 := by
  obtain ⟨C,hC,bound⟩ := uniformFreshPathMaximumForLaws T J V hJ hV edge
  exact ⟨C,hC,bound ν⟩

/-- The bad event in the manuscript, on the original length-n word. -/
def FullBad (T : Table G I L) (s : I) (i n : ℕ) : Set (Fin n → Rows I L) :=
  {w | ¬SpliceOK T s ((List.ofFn w).take i) ((List.ofFn w).drop i) ((n:ℝ)^(0.06:ℝ))}

theorem badCutLaw (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (s : I) (i j : ℕ) :
    ((words ν i).prod (words ν j)).real (BadCut T s i j) = (words ν (i+j)).real (FullBad T s i (i+j)) := by
  classical
  let F := fun w : List (Rows I L) => if ¬SpliceOK T s (w.take i) (w.drop i) (((i+j:ℕ):ℝ)^(0.06:ℝ)) then (1:ℝ) else 0
  have h := wordIntegral ν i j F
  have left (w) : F (List.ofFn w) = (FullBad T s i (i+j)).indicator (fun _ => (1:ℝ)) w := by
    simp only [FullBad,F,Set.indicator_apply,Set.mem_setOf_eq]
  have right (z : (Fin i → Rows I L) × (Fin j → Rows I L)) :
      F (List.ofFn z.1++List.ofFn z.2) = (BadCut T s i j).indicator (fun _ => (1:ℝ)) z := by
    have ln : (List.ofFn z.1).length=i := List.length_ofFn
    have take : (List.ofFn z.1++List.ofFn z.2).take i=List.ofFn z.1 := by
      exact (congrArg (fun k => (List.ofFn z.1++List.ofFn z.2).take k) ln.symm).trans (by rw [List.take_left])
    have drop : (List.ofFn z.1++List.ofFn z.2).drop i=List.ofFn z.2 := by
      exact (congrArg (fun k => (List.ofFn z.1++List.ofFn z.2).drop k) ln.symm).trans (by rw [List.drop_left])
    simp only [BadCut,F,take,drop,Set.indicator_apply,Set.mem_setOf_eq]
  simp_rw [left,right] at h
  rw [← indicatorMass ((words ν i).prod (words ν j)) (BadCut T s i j) (Set.to_countable _).measurableSet,
    ← indicatorMass (words ν (i+j)) (FullBad T s i (i+j)) (Set.to_countable _).measurableSet]
  exact h.symm

section RootData
variable {d : ℕ}
abbrev Cell (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable def endpoint (T : Table (Cell d) I L) (s : I) {m : ℕ} (w : Fin m → Rows I L) : Cell d :=
  (run T (0,s,∅) (List.ofFn w)).1

/-- Use the manuscript's preceding estimates: the root covariance in each
coordinate, the root mean, and the L² comparison of types on common rows. -/
theorem endpointFromRoot (T : Table (Cell d) I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o s : I) (m : ℕ) (hm : 1 ≤ m) (A B D : ℝ) (dt : 0 ≤ D)
    (cov : ∀ k : Fin d, ProbabilityTheory.variance (fun w : Fin m → Rows I L => endpoint T o w k) (words ν m) ≤ A*m)
    (mean : ∀ k : Fin d, |∫ w, endpoint T o w k ∂words ν m| ≤ B*(m:ℝ)^(0.06:ℝ))
    (types : (∫ w, ‖endpoint T s w-endpoint T o w‖^2 ∂words ν m) ≤ D*(m:ℝ)^(0.12:ℝ)) :
    endpointSecond T ν s m ≤ (2*((d:ℝ)*(A+B^2)+D))*(m:ℝ) := by
  classical
  let μ := words ν m
  let X := fun w : Fin m → Rows I L => endpoint T o w
  let Y := fun w : Fin m → Rows I L => endpoint T s w
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have small : (m:ℝ)^(0.12:ℝ) ≤ m := by
    simpa using Real.rpow_le_rpow_of_exponent_le mp (by norm_num : (0.12:ℝ) ≤ 1)
  have id : ((m:ℝ)^(0.06:ℝ))^2=(m:ℝ)^(0.12:ℝ) := by
    rw [← Real.rpow_natCast ((m:ℝ)^(0.06:ℝ)) 2,← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  have coordinate (k : Fin d) : (∫ w, (X w k)^2 ∂μ) ≤ (A+B^2)*m := by
    let g := fun w : Fin m → Rows I L => X w k
    have mem : MemLp g 2 μ := ⟨(measurable_of_countable _).aestronglyMeasurable,eLpNorm_lt_top_of_finite⟩
    have v := ProbabilityTheory.variance_def' mem
    change ProbabilityTheory.variance g μ=(∫ w, (g w)^2 ∂μ)-(∫ w, g w ∂μ)^2 at v
    have b := pow_le_pow_left₀ (abs_nonneg _) (mean k) 2
    rw [sq_abs,mul_pow,id] at b
    have a : ProbabilityTheory.variance g μ ≤ A*m := cov k
    change (∫ w, (g w)^2 ∂μ) ≤ _
    change (∫ w, g w ∂μ)^2 ≤ _ at b
    linarith only [v,b,a,mul_le_mul_of_nonneg_left small (sq_nonneg B)]
  have ns (x : Cell d) : ‖x‖^2=∑ k : Fin d, (x k)^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simp [Real.norm_eq_abs]
  have root : (∫ w, ‖X w‖^2 ∂μ) ≤ (d:ℝ)*(A+B^2)*m := by
    simp_rw [ns]
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => coordinate k)
    simpa [mul_assoc] using h
  have pt (w) : ‖Y w‖^2 ≤ 2*(‖X w‖^2+‖Y w-X w‖^2) := by
    have h : ‖Y w‖ ≤ ‖X w‖+‖Y w-X w‖ := by
      calc
        _ = ‖X w+(Y w-X w)‖ := by congr 1;abel
        _ ≤ _ := norm_add_le _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖X w‖-‖Y w-X w‖)]
  have h := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite pt
  rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite] at h
  change (∫ w, ‖Y w‖^2 ∂μ) ≤ _
  have t : (∫ w, ‖Y w-X w‖^2 ∂μ) ≤ D*(m:ℝ)^(0.12:ℝ) := types
  linarith only [h,root,t,mul_le_mul_of_nonneg_left small dt]

/-- For a fixed step bound and fixed constants in the root estimates, one
C works simultaneously for all horizons, lengths, and starting types. -/
theorem uniformPathMaximumFromRoot (T : Table (Cell d) I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (J A B D : ℝ) (hJ : 0 ≤ J) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (edge : ∀ i l x t, T i l=some (x,t) → ‖x‖ ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (∀ s m i, i ≤ m → 2 ≤ m → m ≤ N → (words ν m).real (FullBad T s i m) ≤ 1/(m:ℝ)^200) →
      (∀ m, 1 ≤ m → m ≤ N → ∀ k : Fin d,
        ProbabilityTheory.variance (fun w : Fin m → Rows I L => endpoint T o w k) (words ν m) ≤ A*m) →
      (∀ m, 1 ≤ m → m ≤ N → ∀ k : Fin d,
        |∫ w, endpoint T o w k ∂words ν m| ≤ B*(m:ℝ)^(0.06:ℝ)) →
      (∀ s m, 1 ≤ m → m ≤ N → (∫ w, ‖endpoint T s w-endpoint T o w‖^2 ∂words ν m) ≤ D*(m:ℝ)^(0.12:ℝ)) →
      ∀ m ≤ N, ∀ s, peakMoment T ν s m ≤ C*(m:ℝ)^150 := by
  obtain ⟨C,hC,all⟩ := uniformFreshPathMaximum T ν J (2*((d:ℝ)*(A+B^2)+D)) hJ (by positivity) edge
  refine ⟨C,hC,?_⟩
  intro N splice cov mean types
  apply all N
  · intro s m hN
    cases m with
    | zero => simp [endpointSecond,run]
    | succ n =>
      exact endpointFromRoot T ν o s _ (by omega) A B D hD (cov _ (by omega) hN)
        (mean _ (by omega) hN) (types s _ (by omega) hN)
  · intro s i j hm hn
    rw [badCutLaw]
    exact splice s _ _ (by omega) hm hn

end RootData

/-- The simultaneous estimate is valid on the probability space of any
coupling retaining the individual row-word marginals. -/
theorem pieceOscillations {Ω K : Type*} [MeasurableSpace Ω] [Fintype K]
    (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (start : K → I)
    (w : K → Ω → Fin n → Rows I L) (pres : ∀ k, MeasurePreserving (w k) μ (words ν n))
    (C t : ℝ) (ht : 0 < t) (moment : ∀ s, peakMoment T ν s n ≤ C*(n:ℝ)^150) :
    μ.real (⋃ k, {x | t ≤ peak T (start k) (List.ofFn (w k x))}) ≤
      Fintype.card K*(C*(n:ℝ)^150/t^300) := by
  classical
  let f := fun k (z : Fin n → Rows I L) => peak T (start k) (List.ofFn z)
  have hm (k : K) : Measurable (f k) := measurable_of_countable _
  have nn (k : K) (x : Ω) : 0 ≤ f k (w k x) := peak_nonneg .. 
  have hi (k : K) : Integrable (fun x => |f k (w k x)|^300) μ := by
    simp only [abs_of_nonneg (nn k _)]
    exact ((pres k).integrable_comp ((hm k).pow_const 300).aestronglyMeasurable).2 Integrable.of_finite
  have hp (k : K) : (∫ x, |f k (w k x)|^300 ∂μ) ≤ C*(n:ℝ)^150 := by
    simp only [abs_of_nonneg (nn k _)]
    have eqn := integral_map (μ := μ) (pres k).measurable.aemeasurable ((hm k).pow_const 300).aestronglyMeasurable
    rw [← eqn,(pres k).map_eq]
    exact moment (start k)
  have h := GridCoupling.groupOscillationTail μ (fun k x => f k (w k x))
    (fun k => (hm k).comp (pres k).measurable) t _ ht hi hp
  simpa only [abs_of_nonneg (nn _ _),f] using h

end Concrete

theorem pieceDimensions (m : ℕ) (hm : 1 ≤ m) :
    let k := ⌊(m:ℝ)^(0.20:ℝ)⌋₊
    0 < k ∧ ((k^2:ℕ):ℝ) ≤ (m:ℝ)^(0.40:ℝ) ∧
      ((m/k^2:ℕ):ℝ) ≤ 4*(m:ℝ)^(0.60:ℝ) := by
  let x := (m:ℝ)^(0.20:ℝ)
  let k := ⌊x⌋₊
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have xp : 1 ≤ x := Real.one_le_rpow one (by norm_num)
  have kp : 0 < k := Nat.floor_pos.mpr xp
  have id : x^2=(m:ℝ)^(0.40:ℝ) := by
    dsimp [x];rw [← Real.rpow_natCast _ 2,← Real.rpow_mul mp.le];norm_num
  have kl : (k:ℝ) ≤ x := Nat.floor_le (by linarith)
  have kr : x ≤ 2*(k:ℝ) := by
    have h : (1:ℝ) ≤ k := by exact_mod_cast kp
    change x ≤ 2*(⌊x⌋₊:ℝ)
    change (1:ℝ) ≤ ⌊x⌋₊ at h
    linarith [Nat.lt_floor_add_one x]
  have kj : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have j := pow_le_pow_left₀ (by linarith : 0 ≤ x) kr 2
  have ar : ((m/k^2:ℕ):ℝ)*(k:ℝ)^2 ≤ m := by exact_mod_cast Nat.div_mul_le_self m (k^2)
  have mul : (m:ℝ)^(0.40:ℝ)*(m:ℝ)^(0.60:ℝ)=m := by rw [← Real.rpow_add mp];norm_num
  refine ⟨kp,?_,?_⟩
  · push_cast;exact (pow_le_pow_left₀ kj kl 2).trans_eq id
  · apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos mp (0.40:ℝ))
    rw [← id] at mul ⊢
    change ((m/k^2:ℕ):ℝ)*x^2 ≤ 4*(m:ℝ)^(0.60:ℝ)*x^2
    calc
      _ ≤ ((m/k^2:ℕ):ℝ)*(2*(k:ℝ))^2 := mul_le_mul_of_nonneg_left j (Nat.cast_nonneg _)
      _ = 4*(((m/k^2:ℕ):ℝ)*(k:ℝ)^2) := by ring
      _ ≤ 4*(m:ℝ) := mul_le_mul_of_nonneg_left ar (by norm_num)
      _ = _ := by linarith only [mul]

/-- The union of all within-piece oscillation failures has probability
at most 4^150 C m^(-50.6) at the manuscript's threshold m^0.47. -/
theorem pieceTailRate (m : ℕ) (hm : 1 ≤ m) (C : ℝ) (hc : 0 ≤ C) :
    let k := ⌊(m:ℝ)^(0.20:ℝ)⌋₊
    let l := m/k^2
    ((k^2:ℕ):ℝ)*(C*(l:ℝ)^150/((m:ℝ)^(0.47:ℝ))^300) ≤
      4^150*C*(m:ℝ)^(-50.6:ℝ) := by
  let k := ⌊(m:ℝ)^(0.20:ℝ)⌋₊
  let l := m/k^2
  obtain ⟨_,kg,lg⟩ := pieceDimensions m hm
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have id (e : ℝ) (n : ℕ) : ((m:ℝ)^e)^n=(m:ℝ)^(e*(n:ℝ)) := by rw [Real.rpow_mul mp.le,Real.rpow_natCast]
  have u := pow_le_pow_left₀ (Nat.cast_nonneg l) lg 150
  change ((k^2:ℕ):ℝ)*(C*(l:ℝ)^150/((m:ℝ)^(0.47:ℝ))^300) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos (Real.rpow_pos_of_pos mp _) _)]
  refine (mul_le_mul kg (mul_le_mul_of_nonneg_left u hc) (by positivity) (Real.rpow_nonneg mp.le _)).trans ?_
  rw [mul_pow,id,id]
  have h₁ := Real.rpow_add mp (0.40:ℝ) (0.60*(150:ℝ))
  have h₂ := Real.rpow_add mp (-50.6:ℝ) (0.47*(300:ℝ))
  have equal : (0.40:ℝ)+0.60*150=(-50.6)+0.47*300 := by norm_num
  rw [equal,h₂] at h₁
  apply le_of_eq
  simp only [Nat.cast_ofNat]
  calc
    _ = (4^150*C)*((m:ℝ)^(0.40:ℝ)*(m:ℝ)^(0.60*(150:ℝ))) := by ring
    _ = (4^150*C)*(m:ℝ)^(-50.6:ℝ)*(m:ℝ)^(0.47*(300:ℝ)) := by rw [← h₁,mul_assoc (4^150*C)]


#print axioms at_le_peak
#print axioms peak_nonneg
#print axioms interpolated_le_peak
#print axioms peak_split
#print axioms wordIntegral
#print axioms halfPeakPoint
#print axioms halfCoefficient
#print axioms runRange
#print axioms peakRange
#print axioms unusedWalkInterval
#print axioms productMoment
#print axioms halfBudget
#print axioms peakMomentStep
#print axioms uniformFreshPathMaximum
#print axioms badCutLaw
#print axioms endpointFromRoot
#print axioms uniformPathMaximumFromRoot
#print axioms pieceOscillations
#print axioms pieceDimensions
#print axioms pieceTailRate
end PathMaximum

namespace TypeSynchronization
set_option maxRecDepth 4096

open ProbabilityTheory ProposalArrays PathMaximum
open scoped ProbabilityTheory
open Filter MeasureTheory Set

section Trials
variable {A : Type*}

/-- None of the first k disjoint h-row blocks consists entirely of
forcing rows. Only complete blocks will be used. -/
def Avoid (B : Set A) (h : ℕ) : ℕ → List A → Prop
  | 0, _ => True
  | k+1, w => (¬∀ x ∈ w.take h, x ∈ B) ∧ Avoid B h k (w.drop h)

theorem findBlock (B : Set A) (h k : ℕ) (w : List A) (fit : k*h ≤ w.length)
    (hit : ¬Avoid B h k w) :
    ∃ u b v : List A, w=u++b++v ∧ b.length=h ∧ u.length+h ≤ k*h ∧ ∀ x ∈ b, x ∈ B := by
  induction k generalizing w with
  | zero => exact False.elim (hit trivial)
  | succ k ih =>
    have hfit : h ≤ w.length := by rw [Nat.succ_mul] at fit;omega
    have len : (w.take h).length=h := by simp [hfit]
    by_cases all : ∀ x ∈ w.take h, x ∈ B
    · exact ⟨[],w.take h,w.drop h,by simp,len,by simp [Nat.succ_mul],all⟩
    have sub : ¬Avoid B h k (w.drop h) := fun h' => hit ⟨all,h'⟩
    obtain ⟨u,b,v,hw,hb,hl,good⟩ := ih (w.drop h) (by rw [Nat.succ_mul] at fit; simp only [List.length_drop];omega) sub
    refine ⟨w.take h++u,b,v,?_,hb,?_,good⟩
    · rw [List.append_assoc,List.append_assoc,← List.append_assoc u b v,← hw,List.take_append_drop]
    · rw [List.length_append,len,Nat.succ_mul];omega

private theorem eventIntegral {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ : Measure X) (P : X → Prop) [DecidablePred P] :
    (∫ x, if P x then (1:ℝ) else 0 ∂μ)=μ.real {x | P x} := by
  let S := {x | P x}
  have eqn (x : X) : (if P x then (1:ℝ) else 0)=S.indicator (fun _ => 1) x := by
    by_cases hx : P x <;> simp [S,hx]
  simp_rw [eqn]
  rw [integral_indicator (Set.to_countable S).measurableSet,setIntegral_const]
  simp [smul_eq_mul,S]

variable [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]

theorem eventAppend (ν : Measure A) [IsProbabilityMeasure ν] (i j : ℕ) (P : List A → Prop) :
    (Measure.pi (fun _ : Fin (i+j) => ν)).real {w | P (List.ofFn w)} =
    ((Measure.pi (fun _ : Fin i => ν)).prod (Measure.pi (fun _ : Fin j => ν))).real
      {z | P (List.ofFn z.1++List.ofFn z.2)} := by
  classical
  rw [← eventIntegral _ (fun w => P (List.ofFn w)),
    ← eventIntegral _ (fun z : (Fin i → A) × (Fin j → A) => P (List.ofFn z.1++List.ofFn z.2))]
  exact wordIntegral ν i j (fun w => if P w then 1 else 0)

theorem avoidProbability (ν : Measure A) [IsProbabilityMeasure ν] (B : Set A) (h : ℕ)
    (q : ℝ) (hq : 0 ≤ q)
    (miss : (Measure.pi (fun _ : Fin h => ν)).real {w | ¬∀ x ∈ List.ofFn w, x ∈ B} ≤ q)
    (k m : ℕ) (fit : k*h ≤ m) :
    (Measure.pi (fun _ : Fin m => ν)).real {w | Avoid B h k (List.ofFn w)} ≤ q^k := by
  classical
  induction k generalizing m with
  | zero => simp [Avoid,Measure.real]
  | succ k ih =>
    have hm : h ≤ m := by rw [Nat.succ_mul] at fit;omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [eventAppend ν h n (Avoid B h (k+1))]
    let D := {w : Fin h → A | ¬∀ x ∈ List.ofFn w, x ∈ B}
    let E := {w : Fin n → A | Avoid B h k (List.ofFn w)}
    have eqn : {z : (Fin h → A) × (Fin n → A) | Avoid B h (k+1) (List.ofFn z.1++List.ofFn z.2)}=D ×ˢ E := by
      ext z
      have l := List.length_ofFn (f := z.1)
      have left : (List.ofFn z.1++List.ofFn z.2).take h=List.ofFn z.1 :=
        (congrArg (fun u => (List.ofFn z.1++List.ofFn z.2).take u) l.symm).trans (by rw [List.take_left])
      have right : (List.ofFn z.1++List.ofFn z.2).drop h=List.ofFn z.2 :=
        (congrArg (fun u => (List.ofFn z.1++List.ofFn z.2).drop u) l.symm).trans (by rw [List.drop_left])
      simp only [Set.mem_setOf_eq,Avoid,left,right,D,E,Set.mem_prod]
    rw [eqn,Measure.real,Measure.prod_prod,ENNReal.toReal_mul,pow_succ']
    exact mul_le_mul miss (ih n (by rw [Nat.succ_mul] at fit;omega)) ENNReal.toReal_nonneg hq

end Trials

section Paths
variable {G I L : Type*} [NormedAddCommGroup G]

noncomputable def pairPeak (T : Table G I L) (i j : I) (w : List (Rows I L)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t : Fin (w.length+1) => ‖pos T i w t.val-pos T j w t.val‖)

theorem pairAt (T : Table G I L) (i j : I) (w : List (Rows I L)) (t : ℕ) (ht : t ≤ w.length) :
    ‖pos T i w t-pos T j w t‖ ≤ pairPeak T i j w :=
  Finset.le_sup' (fun t : Fin (w.length+1) => ‖pos T i w t.val-pos T j w t.val‖)
    (Finset.mem_univ ⟨t,by omega⟩)

theorem pairRange (T : Table G I L) (J : ℝ) (jp : 0 ≤ J)
    (edge : ∀ i l d b, T i l=some (d,b) → ‖d‖ ≤ J) (i j : I) (w : List (Rows I L)) :
    pairPeak T i j w ≤ 2*J*w.length := by
  apply Finset.sup'_le
  intro t _
  have hi := (at_le_peak T i w t.val (by omega)).trans (peakRange T J jp edge i w)
  have hj := (at_le_peak T j w t.val (by omega)).trans (peakRange T J jp edge j w)
  linarith [norm_sub_le (pos T i w t.val) (pos T j w t.val)]

theorem peakAtCommonCut (T : Table G I L) (J : ℝ) (jp : 0 ≤ J)
    (edge : ∀ i l d b, T i l=some (d,b) → ‖d‖ ≤ J) (i j : I) (u v : List (Rows I L))
    (D : ℝ) (dp : 0 ≤ D) (same : (run T (0,i,∅) u).2.1=(run T (0,j,∅) u).2.1)
    (gi : SpliceOK T i u v D) (gj : SpliceOK T j u v D) :
    pairPeak T i j (u++v) ≤ 2*J*u.length+2*D := by
  let a := run T (0,i,∅) u
  let b := run T (0,j,∅) u
  apply Finset.sup'_le
  intro t _
  by_cases early : t.val ≤ u.length
  · have z (i : I) : pos T i (u++v) t.val=pos T i u t.val := by
      simp only [pos,List.take_append_of_le_length early]
    rw [z,z]
    linarith only [(pairAt T i j u t.val early).trans (pairRange T J jp edge i j u),dp]
  · let r := t.val-u.length
    have hr : r ≤ v.length := by have := t.isLt; simp only [List.length_append] at this;dsimp [r];omega
    have cut : (u++v).take t.val=u++v.take r := by
      simp only [List.take_append_eq_append_take,List.take_of_length_le (by omega : u.length ≤ t.val),r]
    have z (i : I) : pos T i (u++v) t.val = (run T (run T (0,i,∅) u) (v.take r)).1 := by
      simp only [pos,cut,run,List.foldl_append]
    let x := pos T i (u++v) t.val
    let y := pos T j (u++v) t.val
    let f := pos T a.2.1 v r
    have ea : ‖x-a.1-f‖ ≤ D := by simpa only [x,z,a,f] using gi r hr
    have eb : ‖y-b.1-f‖ ≤ D := by simpa only [y,z,b,a,f,same] using gj r hr
    have pre := pairRange T J jp edge i j u
    have hab : ‖a.1-b.1‖ ≤ 2*J*u.length := by
      simpa only [a,b,pos,List.take_length] using (pairAt T i j u u.length le_rfl).trans pre
    have id : x-y=(a.1-b.1)+((x-a.1-f)-(y-b.1-f)) := by abel
    change ‖x-y‖ ≤ _
    rw [id]
    linarith only [norm_add_le (a.1-b.1) ((x-a.1-f)-(y-b.1-f)),norm_sub_le (x-a.1-f) (y-b.1-f),ea,eb,hab]

theorem forcingGivesCut (T : Table G I L) (o : I) (B : Set (Rows I L)) (h : ℕ)
    (force : ∀ (s : G × I × Marks G I) (b : List (Rows I L)),
      b.length=h → (∀ r ∈ b, r ∈ B) → (run T s b).2.1=o)
    (J : ℝ) (jp : 0 ≤ J) (edge : ∀ i l x t, T i l=some (x,t) → ‖x‖ ≤ J)
    (i j : I) (w : List (Rows I L)) (k : ℕ) (fit : k*h ≤ w.length)
    (hit : ¬Avoid B h k w) (D : ℝ) (dp : 0 ≤ D)
    (atCut : ∀ p ≤ k*h, SpliceOK T i (w.take p) (w.drop p) D ∧ SpliceOK T j (w.take p) (w.drop p) D) :
    pairPeak T i j w ≤ 2*J*(k*h:ℕ)+2*D := by
  obtain ⟨u,b,v,rfl,hb,hl,good⟩ := findBlock B h k w fit hit
  have len : (u++b).length ≤ k*h := by simpa [hb] using hl
  obtain ⟨gi,gj⟩ := atCut _ len
  rw [List.take_left,List.drop_left] at gi gj
  have ends (t : I) : (run T (0,t,∅) (u++b)).2.1=o := by
    simpa only [run,List.foldl_append] using force (run T (0,t,∅) u) b hb good
  exact (peakAtCommonCut T J jp edge i j _ v D dp ((ends i).trans (ends j).symm) gi gj).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast len) (by positivity)) _)
end Paths

section PairMoment
variable {G I L : Type*} [NormedAddCommGroup G] [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L]

theorem trialMoment (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (B : Set (Rows I L)) (o : I) (h : ℕ)
    (force : ∀ (s : G × I × Marks G I) (b : List (Rows I L)),
      b.length=h → (∀ r ∈ b, r ∈ B) → (run T s b).2.1=o)
    (q J : ℝ) (qp : 0 ≤ q) (jp : 0 ≤ J)
    (miss : (words ν h).real {w | ¬∀ x ∈ List.ofFn w, x ∈ B} ≤ q)
    (edge : ∀ i l x t, T i l=some (x,t) → ‖x‖ ≤ J)
    (m k : ℕ) (fit : k*h ≤ m) (i j : I)
    (splice : ∀ s n, n ≤ m → (words ν m).real (FullBad T s n m) ≤ 1/(m:ℝ)^200) :
    (∫ w, pairPeak T i j (List.ofFn w)^2 ∂words ν m) ≤
      (2*J*((k*h:ℕ):ℝ)+2*(m:ℝ)^(0.06:ℝ))^2+
      (q^k+(m+1:ℕ)*(2*(1/(m:ℝ)^200)))*(2*J*m)^2 := by
  classical
  let μ := words ν m
  let D := (m:ℝ)^(0.06:ℝ)
  let F := fun n : Fin (m+1) => FullBad T i n.val m ∪ FullBad T j n.val m
  let A := {w : Fin m → Rows I L | Avoid B h k (List.ofFn w)}
  let bad := A ∪ ⋃ n, F n
  let Z := fun w : Fin m → Rows I L => pairPeak T i j (List.ofFn w)
  have dp : 0 ≤ D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have non (w) : 0 ≤ Z w := (norm_nonneg _).trans (pairAt T i j (List.ofFn w) 0 (Nat.zero_le _))
  have cap (w) : Z w ≤ 2*J*m := by simpa only [Z,List.length_ofFn] using pairRange T J jp edge i j (List.ofFn w)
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
  have est := GridCoupling.spliceMoment μ Z 2 (Integrable.of_finite) bad (Set.to_countable bad).measurableSet
    (2*J*((k*h:ℕ):ℝ)+2*D) (2*J*m) (by positivity)
    (fun w hw => by simpa only [abs_of_nonneg (non w)] using good w hw)
    (fun w _ => by simpa only [abs_of_nonneg (non w)] using cap w)
  simp only [sq_abs] at est
  exact est.trans (add_le_add_left (mul_le_mul_of_nonneg_right pb (sq_nonneg _)) _)

end PairMoment

/-- A window of floor(m^0.06) trials has length O(m^0.06) and its
geometric miss probability is eventually smaller than m^(-205). -/
theorem trialWindow (h : ℕ) (q : ℝ) (hq : 0 ≤ q) (lt : q < 1) :
    ∀ᶠ m : ℕ in atTop,
      let k := ⌊(m:ℝ)^(0.06:ℝ)⌋₊
      k*h ≤ m ∧ q^k*(m:ℝ)^205 ≤ 1 := by
  let c := (1-q)/2
  have cp : 0 < c := by dsimp [c];linarith
  have power := (tendsto_rpow_atTop (by norm_num : 0 < (0.94:ℝ))).comp tendsto_natCast_atTop_atTop
  have expSmall := (bernsteinTail 205 0.06 c (by norm_num) cp).comp tendsto_natCast_atTop_atTop
  filter_upwards [power.eventually_ge_atTop (h:ℝ),expSmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),eventually_ge_atTop 1] with m big tiny hm
  let x := (m:ℝ)^(0.06:ℝ)
  let k := ⌊x⌋₊
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm
  have xp : 1 ≤ x := Real.one_le_rpow one (by norm_num)
  have kp : 1 ≤ k := Nat.floor_pos.mpr xp
  have fl : (k:ℝ) ≤ x := Nat.floor_le (by linarith)
  have half : x ≤ 2*(k:ℝ) := by
    have hk : (1:ℝ) ≤ k := by exact_mod_cast kp
    have z : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
    linarith
  change (h:ℝ) ≤ (m:ℝ)^(0.94:ℝ) at big
  change (m:ℝ)^(205:ℝ)*Real.exp (-c*x) < 1 at tiny
  have id : x*(m:ℝ)^(0.94:ℝ)=m := by dsimp [x];rw [← Real.rpow_add mp];norm_num
  have e : q ≤ Real.exp (q-1) := by linarith [Real.add_one_le_exp (q-1)]
  have qk := pow_le_pow_left₀ hq e k
  rw [← Real.exp_nat_mul] at qk
  have expLe : Real.exp ((k:ℝ)*(q-1)) ≤ Real.exp (-c*x) := by
    apply Real.exp_le_exp.mpr
    dsimp [c]
    nlinarith only [mul_le_mul_of_nonneg_right half (sub_nonneg.mpr lt.le)]
  constructor
  · have le := (mul_le_mul fl big (Nat.cast_nonneg h) (by linarith : 0 ≤ x)).trans_eq id
    exact_mod_cast le
  · have prod := mul_le_mul_of_nonneg_right (qk.trans expLe) (pow_nonneg mp.le 205)
    have bound : Real.exp (-c*x)*(m:ℝ)^205 ≤ 1 := by
      simpa only [Real.rpow_natCast,mul_comm] using (show (m:ℝ)^((205:ℕ):ℝ)*Real.exp (-c*x) ≤ 1 from tiny.le)
    exact prod.trans bound

section Uniform
variable {G I L : Type*} [NormedAddCommGroup G] [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L]

/-- A single constant works for every admissible row law, length and pair
of initial types. The splice hypotheses concern deterministic times only. -/
theorem uniformPairMaximum (T : Table G I L) (o : I) (B : Set (Rows I L)) (h : ℕ)
    (force : ∀ (s : G × I × Marks G I) (b : List (Rows I L)), b.length=h →
      (∀ r ∈ b, r ∈ B) → (run T s b).2.1=o)
    (q J : ℝ) (qp : 0 ≤ q) (ql : q < 1) (jp : 0 ≤ J)
    (edge : ∀ i l x t, T i l=some (x,t) → ‖x‖ ≤ J) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ν : Measure (Rows I L)) [IsProbabilityMeasure ν],
      ( (words ν h).real {w | ¬∀ x ∈ List.ofFn w, x ∈ B} ≤ q) →
      ∀ (m : ℕ), 1 ≤ m → (∀ s n, n ≤ m → 2 ≤ m →
        (words ν m).real (FullBad T s n m) ≤ 1/(m:ℝ)^200) →
      ∀ i j, (∫ w, pairPeak T i j (List.ofFn w)^2 ∂words ν m) ≤ D*(m:ℝ)^(0.12:ℝ) := by
  classical
  obtain ⟨N,window⟩ := eventually_atTop.1 (trialWindow h q qp ql)
  let D₁ := (2*J*(N+2:ℕ))^2
  let D₂ := (2*J*h+2)^2+20*J^2
  refine ⟨D₁+D₂,by dsimp [D₁,D₂];positivity,?_⟩
  intro ν _ miss m hm splice i j
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have weight := Real.one_le_rpow one (by norm_num : 0 ≤ (0.12:ℝ))
  have d₁ : 0 ≤ D₁ := sq_nonneg _
  have d₂ : 0 ≤ D₂ := by dsimp [D₂];positivity
  by_cases small : m ≤ N+2
  · have pt (w : Fin m → Rows I L) : pairPeak T i j (List.ofFn w)^2 ≤ D₁ := by
      have nz := (norm_nonneg _).trans (pairAt T i j (List.ofFn w) 0 (Nat.zero_le _))
      have le := pairRange T J jp edge i j (List.ofFn w)
      rw [List.length_ofFn] at le
      exact pow_le_pow_left₀ nz (le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast small) (by positivity))) 2
    have v := integral_mono (μ := words ν m) Integrable.of_finite (integrable_const D₁) pt
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at v
    exact v.trans ((le_add_of_nonneg_right d₂).trans (le_mul_of_one_le_right (add_nonneg d₁ d₂) weight))
  let k := ⌊(m:ℝ)^(0.06:ℝ)⌋₊
  let x := (m:ℝ)^(0.06:ℝ)
  have xp : 0 ≤ x := Real.rpow_nonneg mp.le _
  obtain ⟨fit,tiny⟩ := window m (by omega)
  have est := trialMoment T ν B o h force q J qp jp miss edge m k fit i j (fun t n hn => splice t n hn (by omega))
  have cap : 2*J*((k*h:ℕ):ℝ)+2*x ≤ (2*J*h+2)*x := by
    push_cast
    have kl : (k:ℝ) ≤ x := Nat.floor_le xp
    nlinarith only [mul_le_mul_of_nonneg_right kl (show 0 ≤ 2*J*h by positivity)]
  have c2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2*J*((k*h:ℕ):ℝ)+2*x) cap 2
  have id : x^2=(m:ℝ)^(0.12:ℝ) := by
    dsimp [x];rw [← Real.rpow_natCast _ 2,← Real.rpow_mul mp.le];norm_num
  rw [mul_pow,id] at c2
  have geom : q^k*(m:ℝ)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide : 2 ≤ 205)) (pow_nonneg qp k)).trans tiny
  have rare : (1/(m:ℝ)^200)*(m:ℝ)^3 ≤ 1 := by
    rw [one_div,← div_eq_inv_mul,div_le_one (pow_pos mp _)]
    exact pow_le_pow_right₀ one (by decide : 3 ≤ 200)
  have pf : 0 ≤ 1/(m:ℝ)^200 := by positivity
  have sum : (((m+1:ℕ):ℝ)*(2*(1/(m:ℝ)^200)))*(m:ℝ)^2 ≤ 4 := by
    push_cast
    nlinarith only [rare,mul_le_mul_of_nonneg_right (show (m:ℝ)+1 ≤ 2*m by linarith)
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) pf) (sq_nonneg (m:ℝ)))]
  have tail : (q^k+(m+1:ℕ)*(2*(1/(m:ℝ)^200)))*(2*J*m)^2 ≤ 20*J^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right geom (sq_nonneg J),mul_le_mul_of_nonneg_right sum (sq_nonneg J)]
  have num := add_le_add c2 tail
  change _ ≤ (2*J*((k*h:ℕ):ℝ)+2*x)^2+_ at est
  refine (est.trans num).trans ?_
  dsimp only [D₂]
  nlinarith only [mul_nonneg d₁ (Real.rpow_nonneg mp.le (0.12:ℝ)),
    mul_le_mul_of_nonneg_left weight (show 0 ≤ 20*J^2 by positivity)]

/-- Actual Bernoulli proposal coins and uniform labels on a parent tree.
The constant is chosen before the reinforcement parameter and the horizon. -/
theorem proposalPairMaximum [Nonempty L] (T : Table G I L) (o : I) (p : I → I) (l : I → L)
    (h : ℕ) (fixes : p o=o) (height : ∀ i, p^[h] i=o) (hold : T o (l o)=none)
    (parentEdge : ∀ i, i ≠ o → ∃ d, T i (l i)=some (d,p i))
    (J : ℝ) (jp : 0 ≤ J) (edge : ∀ i k x t, T i k=some (x,t) → ‖x‖ ≤ J) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
      ∀ (m : ℕ), 1 ≤ m → (∀ s n, n ≤ m → 2 ≤ m →
        (words (tickLaw I L a ha) m).real (FullBad T s n m) ≤ 1/(m:ℝ)^200) →
      ∀ i j, (∫ w, pairPeak T i j (List.ofFn w)^2 ∂words (tickLaw I L a ha) m) ≤ D*(m:ℝ)^(0.12:ℝ) := by
  classical
  let B := forcingRows l
  let c := (((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h
  let E := Set.pi Set.univ (fun _ : Fin h => B)
  have force (s : G × I × Marks G I) (b : List (Rows I L)) (len : b.length=h) (good : ∀ r ∈ b, r ∈ B) :
      (run T s b).2.1=o := by
    rw [forcedBlockType T o p fixes s b (fun r hr => forcingRowsWork T o p l hold parentEdge r (good r hr)),len,height]
  have lb := forcingUniformLower l 1 le_rfl (by norm_num) h
  have c₁ : c ≤ 1 := lb.2.trans (prob_le_one)
  have cp : 0 < c.toReal := ENNReal.toReal_pos (ne_of_gt lb.1) ((lt_of_le_of_lt c₁ ENNReal.one_lt_top).ne)
  have cl : c.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top c₁
  obtain ⟨D,hD,all⟩ := uniformPairMaximum T o B h force (1-c.toReal) J (by linarith) (by linarith) jp edge
  refine ⟨D,hD,?_⟩
  intro a ha weak
  apply all (tickLaw I L a ha)
  have eqn : {w : Fin h → Rows I L | ¬∀ x ∈ List.ofFn w, x ∈ B}=Eᶜ := by
    ext w
    simp [E,Set.mem_pi,List.mem_ofFn]
  have low : c ≤ (words (tickLaw I L a ha) h) E := (forcingUniformLower l a ha weak h).2
  rw [eqn,measureReal_compl (Set.to_countable E).measurableSet]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one]
  exact sub_le_sub_left (ENNReal.toReal_mono (measure_ne_top _ _) low) 1

end Uniform

section Affine
variable {E I L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A symmetry of the periodic labelled edge table. The permutations of
proposal labels include the unused (holding) labels. -/
structure TableSymmetry (T : Table E I L) where
  A : E ≃L[ℝ] E
  b : I → E
  φ : Equiv.Perm I
  ρ : I → Equiv.Perm L
  table : ∀ i l, T (φ i) (ρ i l) =
    (T i l).map (fun z => (A z.1+b z.2-b i,φ z.2))

namespace TableSymmetry
variable {T : Table E I L} (g : TableSymmetry T)
def rel (i : I) (v : E × I) : E × I := (g.A v.1+g.b v.2-g.b i,g.φ v.2)
def row (r : Rows I L) (j : I) : L × Bool :=
  (g.ρ (g.φ.symm j) (r (g.φ.symm j)).1,(r (g.φ.symm j)).2)

noncomputable def state (s : E × I × Marks E I) : E × I × Marks E I := by
  classical
  exact (g.A s.1+g.b s.2.1,g.φ s.2.1,s.2.2.image (Sym2.map (g.rel s.2.1)))

private theorem rel_inj (i : I) : Function.Injective (g.rel i) := by
  rintro ⟨x,j⟩ ⟨y,k⟩ e
  have t : j=k := g.φ.injective (congrArg Prod.snd e)
  subst k
  have h : g.A x+g.b j-g.b i=g.A y+g.b j-g.b i := congrArg Prod.fst e
  exact Prod.ext (g.A.injective (add_right_cancel (sub_left_inj.mp h))) rfl

theorem tickEquivariant (r : Rows I L) (s : E × I × Marks E I) :
    tick T (g.row r) (g.state s)=g.state (tick T r s) := by
  classical
  obtain ⟨x,i,M⟩ := s
  have atrow : g.row r (g.φ i)=(g.ρ i (r i).1,(r i).2) := by simp [row]
  cases tab : T i (r i).1 with
  | none =>
    simp [state,tick,localTick,atrow,g.table,tab]
  | some v =>
    obtain ⟨d,j⟩ := v
    let f := g.rel i
    let e : Sym2 (E × I) := s((0,i),(d,j))
    let d' := g.A d+g.b j-g.b i
    let e' : Sym2 (E × I) := s((0,g.φ i),(d',g.φ j))
    have em : Sym2.map f e=e' := by simp [f,e,e',d',rel]
    have mem : e' ∈ M.image (Sym2.map f) ↔ e ∈ M := by
      rw [← em,Finset.mem_image]
      exact ⟨fun ⟨u,hu,eqn⟩ => (Sym2.map.injective (g.rel_inj i) eqn) ▸ hu,
        fun he => ⟨e,he,rfl⟩⟩
    let shift := fun (z : E) (v : E × I) => (v.1-z,v.2)
    have commute : Sym2.map (shift d') ∘ Sym2.map f = Sym2.map (g.rel j) ∘ Sym2.map (shift d) := by
      funext u
      simp only [Function.comp_apply,Sym2.map_map]
      congr 1
      funext v
      apply Prod.ext
      · dsimp [shift,f,rel,d']
        rw [map_sub];abel
      · rfl
    have marks : (insert e' (M.image (Sym2.map f))).image (Sym2.map (shift d')) =
        ((insert e M).image (Sym2.map (shift d))).image (Sym2.map (g.rel j)) := by
      rw [← em,← Finset.image_insert,Finset.image_image,Finset.image_image]
      exact congrArg (fun k => (insert e M).image k) commute
    have base : g.A x+g.b i+d'=g.A (x+d)+g.b j := by dsimp [d'];rw [map_add];abel
    by_cases pass : e ∈ M ∨ (r i).2=true
    · have pass' : e' ∈ M.image (Sym2.map f) ∨ (r i).2=true := pass.imp mem.mpr id
      simp only [state,tick,localTick,atrow,g.table,tab,Option.map_some,Function.comp_apply]
      change (let u := if e' ∈ M.image (Sym2.map f) ∨ (r i).2=true then
          (d',g.φ j,(insert e' (M.image (Sym2.map f))).image (Sym2.map (shift d')))
          else (0,g.φ i,M.image (Sym2.map f)); (g.A x+g.b i+u.1,u.2)) = _
      simp only [if_pos pass',base,marks]
      simp only [e,shift] at pass ⊢
      rw [if_pos pass]
    · have pass' : ¬(e' ∈ M.image (Sym2.map f) ∨ (r i).2=true) := fun v => pass (v.imp mem.mp id)
      simp only [state,tick,localTick,atrow,g.table,tab,Option.map_some]
      change (let u := if e' ∈ M.image (Sym2.map f) ∨ (r i).2=true then
          (d',g.φ j,(insert e' (M.image (Sym2.map f))).image (Sym2.map (shift d')))
          else (0,g.φ i,M.image (Sym2.map f)); (g.A x+g.b i+u.1,u.2)) = _
      simp only [if_neg pass',add_zero]
      simp only [e] at pass
      simp [pass,f]

theorem runEquivariant (s : E × I × Marks E I) (w : List (Rows I L)) :
    run T (g.state s) (w.map g.row)=g.state (run T s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons r w ih =>
    change run T (tick T (g.row r) (g.state s)) (w.map g.row)=g.state (run T (tick T r s) w)
    rw [g.tickEquivariant,ih]

theorem transformedEndpoint (i : I) (w : List (Rows I L)) :
    (run T (0,g.φ i,∅) (w.map g.row)).1 =
    g.A (run T (0,i,∅) w).1+g.b (run T (0,i,∅) w).2.1-g.b i := by
  classical
  have hs : g.state (0,i,∅)=translate (g.b i) (0,g.φ i,∅) := by simp [state,translate]
  have eqn := congrArg Prod.fst (g.runEquivariant (0,i,∅) w)
  rw [hs,translatedRun] at eqn
  change g.b i+_ = _+_ at eqn
  exact eq_sub_of_add_eq (by simpa [add_comm] using eqn)
end TableSymmetry
end Affine

section SymmetryLaw
variable {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L]
variable {d : ℕ} {T : Table (Cell d) I L}

private theorem uniformLabelPermutation (p : Equiv.Perm L) :
    MeasurePreserving p (PMF.uniformOfFintype L).toMeasure (PMF.uniformOfFintype L).toMeasure := by
  classical
  have mp : Measurable p := measurable_of_countable _
  refine ⟨mp,?_⟩
  ext s hs
  rw [Measure.map_apply mp hs,PMF.toMeasure_uniformOfFintype_apply _ (mp hs),PMF.toMeasure_uniformOfFintype_apply _ hs]
  let e : (p ⁻¹' s) ≃ s :=
    { toFun := fun x => ⟨p x.val,x.prop⟩
      invFun := fun y => ⟨p.symm y.val,by change p (p.symm y.val) ∈ s;rw [p.apply_symm_apply];exact y.prop⟩
      left_inv := fun x => Subtype.ext (p.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (p.apply_symm_apply y.val) }
  rw [Fintype.card_congr e]

theorem rowSymmetryLaw (g : TableSymmetry T) (a : ℝ≥0∞) (ha : a ≤ 1) :
    MeasurePreserving g.row (tickLaw I L a ha) (tickLaw I L a ha) := by
  let ν := (PMF.uniformOfFintype L).toMeasure.prod (PMF.bernoulli a ha).toMeasure
  let f := fun (i : I) => Prod.map (g.ρ i) (id : Bool → Bool)
  have one (i : I) : MeasurePreserving (f i) ν ν :=
    (uniformLabelPermutation (g.ρ i)).prod (MeasurePreserving.id _)
  have mp := (measurePreserving_piCongrLeft (fun _ : I => ν) g.φ).comp
    (measurePreserving_pi (fun _ : I => ν) (fun _ : I => ν) one)
  convert mp using 1
  funext r j
  obtain ⟨i,rfl⟩ := g.φ.surjective j
  simp [Function.comp_def,MeasurableEquiv.piCongrLeft_apply_apply,TableSymmetry.row,f]
  cases r i
  rfl

noncomputable def meanWord (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (s : I) (m : ℕ) :=
  ∫ w, endpoint T s w ∂words ν m

theorem affineMeanIdentity (g : TableSymmetry T) (a : ℝ≥0∞) (ha : a ≤ 1) (i : I) (m : ℕ) :
    let ν := tickLaw I L a ha
    meanWord T ν (g.φ i) m = g.A (meanWord T ν i m) +
      ∫ w, g.b (run T (0,i,∅) (List.ofFn w)).2.1-g.b i ∂words ν m := by
  intro ν
  let μ := words ν m
  let R (w : Fin m → Rows I L) := fun j => g.row (w j)
  have mp : MeasurePreserving R μ μ := measurePreserving_pi (fun _ => ν) (fun _ => ν) (fun _ => rowSymmetryLaw g a ha)
  have law := integral_map (μ := μ) mp.measurable.aemeasurable
    (measurable_of_countable (endpoint T (g.φ i) (m:=m))).aestronglyMeasurable
  rw [mp.map_eq] at law
  have equiv (w : Fin m → Rows I L) : endpoint T (g.φ i) (R w) =
      g.A (endpoint T i w)+(g.b (run T (0,i,∅) (List.ofFn w)).2.1-g.b i) := by
    have eqn := g.transformedEndpoint i (List.ofFn w)
    rw [List.map_ofFn] at eqn
    change (run T (0,g.φ i,∅) (List.ofFn _)).1=_
    simpa only [endpoint,add_sub_assoc] using eqn
  change (∫ w, endpoint T (g.φ i) w ∂μ)=_
  rw [law]
  simp_rw [equiv]
  rw [integral_add Integrable.of_finite Integrable.of_finite,g.A.integral_comp_comm]
  rfl

omit [Nonempty L] in
theorem endpointComparison {ν : Measure (Rows I L)} [IsProbabilityMeasure ν] (s t : I) (m : ℕ) :
    (∫ w, ‖endpoint T s w-endpoint T t w‖^2 ∂words ν m) ≤
      ∫ w, pairPeak T s t (List.ofFn w)^2 ∂words ν m := by
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro w
  have h := pairAt T s t (List.ofFn w) (List.ofFn w).length le_rfl
  simp only [pos,List.take_length] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

omit [Nonempty L] in
private theorem meanDist {ν : Measure (Rows I L)} [IsProbabilityMeasure ν] (s t : I) (m : ℕ) :
    ‖meanWord T ν s m-meanWord T ν t m‖ ≤
      Real.sqrt (∫ w, pairPeak T s t (List.ofFn w)^2 ∂words ν m) := by
  let μ := words ν m
  let F := fun (w : Fin m → Rows I L) => endpoint T s w-endpoint T t w
  let f := fun w => ‖F w‖
  have mem : MemLp f 2 μ := ⟨(measurable_of_countable _).aestronglyMeasurable,eLpNorm_lt_top_of_finite⟩
  have var := variance_def' mem
  change variance f μ=(∫ w, (f w)^2 ∂μ)-(∫ w, f w ∂μ)^2 at var
  have v : (∫ w, f w ∂μ)^2 ≤ ∫ w, (f w)^2 ∂μ := by linarith [variance_nonneg f μ]
  have pos : 0 ≤ ∫ w, f w ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  have cs := Real.sqrt_le_sqrt (v.trans (endpointComparison (T:=T) s t m))
  rw [Real.sqrt_sq pos] at cs
  rw [meanWord,meanWord,← integral_sub Integrable.of_finite Integrable.of_finite]
  exact (norm_integral_le_integral_norm F).trans cs

/-- The finite family has no common fixed direction in the whitened cell
coordinates. The constant is chosen independently of a, m and the horizon. -/
theorem meanFromSymmetries {F : Type*} [Fintype F] (g : F → TableSymmetry T)
    (fixed : ∀ x : Cell d, (∀ k, (g k).A x=x) → x=0) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1) (m : ℕ), 1 ≤ m →
      (∀ s t, (∫ w, pairPeak T s t (List.ofFn w)^2 ∂words (tickLaw I L a ha) m) ≤ D*(m:ℝ)^(0.12:ℝ)) →
      ∀ i, ‖meanWord T (tickLaw I L a ha) i m‖ ≤ C*(m:ℝ)^(0.06:ℝ) := by
  classical
  let Lf : Cell d →ₗ[ℝ] (F → Cell d) := LinearMap.pi (fun k => (g k).A.toLinearMap-LinearMap.id)
  have ker : LinearMap.ker Lf=⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    apply fixed x
    intro k
    have eq := congrFun (show Lf x=0 from hx) k
    exact sub_eq_zero.mp eq
  obtain ⟨K,_,anti⟩ := Lf.exists_antilipschitzWith ker
  let B := ∑ k : F, ∑ i : I, ‖(g k).b i‖
  have bp : 0 ≤ B := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have offset (k : F) (i : I) : ‖(g k).b i‖ ≤ B := by
    exact (Finset.single_le_sum (fun j _ => norm_nonneg ((g k).b j)) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun t _ => norm_nonneg ((g j).b t))) (Finset.mem_univ k))
  refine ⟨(K:ℝ)*(Real.sqrt D+2*B),by positivity,?_⟩
  intro a ha m hm pair i
  let ν := tickLaw I L a ha
  let x := (m:ℝ)^(0.06:ℝ)
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm
  have xp : 1 ≤ x := Real.one_le_rpow one (by norm_num)
  have id : x^2=(m:ℝ)^(0.12:ℝ) := by
    dsimp [x];rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (Nat.cast_nonneg m)];norm_num
  have dist (s t : I) : ‖meanWord T ν s m-meanWord T ν t m‖ ≤ Real.sqrt D*x := by
    have h := (meanDist (T:=T) (ν:=ν) s t m).trans (Real.sqrt_le_sqrt (pair s t))
    rwa [← id,Real.sqrt_mul hD,Real.sqrt_sq (by linarith : 0 ≤ x)] at h
  let v := meanWord T ν i m
  have bound (k : F) : ‖Lf v k‖ ≤ (Real.sqrt D+2*B)*x := by
    let err (w : Fin m → Rows I L) := (g k).b (run T (0,i,∅) (List.ofFn w)).2.1-(g k).b i
    have eo (w) : ‖err w‖ ≤ 2*B := (norm_sub_le _ _).trans (by linarith [offset k (run T (0,i,∅) (List.ofFn w)).2.1,offset k i])
    have ie := integral_mono (μ:=words ν m) Integrable.of_finite (integrable_const (2*B)) eo
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at ie
    have be := (norm_integral_le_integral_norm err).trans ie
    have eqn : meanWord T ν ((g k).φ i) m=(g k).A v+∫ w, err w ∂words ν m := affineMeanIdentity (g k) a ha i m
    have form : Lf v k = (meanWord T ν ((g k).φ i) m-v)-(∫ w, err w ∂words ν m) := by
      change (g k).A v-v=_;rw [eqn];abel
    rw [form]
    refine (norm_sub_le _ _).trans ?_
    have dc := dist ((g k).φ i) i
    change ‖meanWord T ν ((g k).φ i) m-v‖ ≤ _ at dc
    nlinarith only [dc,be,mul_le_mul_of_nonneg_left xp (show 0 ≤ 2*B by linarith)]
  have lb := anti.le_mul_dist v 0
  simp only [map_zero,dist_zero_right] at lb
  have ub := (pi_norm_le_iff_of_nonneg (show 0 ≤ (Real.sqrt D+2*B)*x by positivity)).2 bound
  exact lb.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ub K.coe_nonneg)

end SymmetryLaw

section Covariance
variable {G I L : Type*} [NormedAddCommGroup G] [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L]

private theorem finiteL2 {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (P : Measure X) [IsProbabilityMeasure P] (f : X → ℝ) : MemLp f 2 P :=
  ⟨(measurable_of_countable _).aestronglyMeasurable,eLpNorm_lt_top_of_finite⟩

private theorem transportVariance {X Y : Type*} [Finite X] [Finite Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] (P : Measure X) (Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (f : X → ℝ) (g : Y → ℝ)
    (law : ∀ u : ℝ → ℝ, (∫ x, u (f x) ∂P)=∫ y, u (g y) ∂Q) : variance f P=variance g Q := by
  rw [variance_def' (finiteL2 P f),variance_def' (finiteL2 Q g)]
  change (∫ x, (f x)^2 ∂P)-(∫ x, f x ∂P)^2=(∫ y, (g y)^2 ∂Q)-(∫ y, g y ∂Q)^2
  rw [law (fun v => v^2),law (fun v => v)]

noncomputable def rootVariance (T : Table G I L) (ν : Measure (Rows I L))
    (o : I) (γ : G →+ ℝ) (m : ℕ) := variance
    (fun w : Fin m → Rows I L => γ (run T (0,o,∅) (List.ofFn w)).1) (words ν m)

/-- The full root word carries its marks across the cut. Only the suffix
used for comparison is refreshed. All three variances use the actual iid
word laws of their respective lengths. -/
theorem rootVarianceSplice (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (γ : G →+ ℝ) (contract : ∀ v, |γ v| ≤ ‖v‖)
    (J D : ℝ) (jp : 0 ≤ J) (dp : 0 ≤ D)
    (edge : ∀ i l x t, T i l=some (x,t) → ‖x‖ ≤ J)
    (i j : ℕ) (ip : 1 ≤ i) (jp' : 1 ≤ j)
    (splice : (words ν (i+j)).real (FullBad T o i (i+j)) ≤ 1/((i+j:ℕ):ℝ)^200)
    (types : ∀ s, (∫ w, pairPeak T s o (List.ofFn w)^2 ∂words ν j) ≤ D*(j:ℝ)^(0.12:ℝ)) :
    let V := rootVariance T ν o γ
    |Real.sqrt (V (i+j))-Real.sqrt (V i+V j)| ≤ (1+2*J+Real.sqrt D)*((i+j:ℕ):ℝ)^(0.06:ℝ) := by
  intro V
  classical
  let n := i+j
  let m : ℝ := n
  let x := m^(0.06:ℝ)
  have one : (1:ℝ) ≤ m := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show 1 ≤ n by dsimp [n];omega)
  have xp : 1 ≤ x := Real.one_le_rpow one (by norm_num)
  let P := words ν i
  let Q := words ν j
  let μ := P.prod Q
  let obs (s : I) (w : List (Rows I L)) := γ (run T (0,s,∅) w).1
  let left (w : Fin i → Rows I L) := obs o (List.ofFn w)
  let right (w : Fin j → Rows I L) := obs o (List.ofFn w)
  let U := fun z : (Fin i → Rows I L) × (Fin j → Rows I L) => left z.1
  let W := fun z : (Fin i → Rows I L) × (Fin j → Rows I L) => right z.2
  let X := fun z : (Fin i → Rows I L) × (Fin j → Rows I L) => obs o (List.ofFn z.1++List.ofFn z.2)
  let ty (w : Fin i → Rows I L) := (run T (0,o,∅) (List.ofFn w)).2.1
  let F := fun z : (Fin i → Rows I L) × (Fin j → Rows I L) => U z+obs (ty z.1) (List.ofFn z.2)
  have indep : IndepFun U W μ := by
    have h : IndepFun (Prod.fst : (Fin i → Rows I L) × (Fin j → Rows I L) → _) Prod.snd μ := by
      apply (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable).2
      change (P.prod Q).map id=_
      simp [μ]
    exact h.comp (measurable_of_countable left) (measurable_of_countable right)
  have vx : V n=variance X μ := transportVariance _ _ _ _ (fun u => wordIntegral ν i j (fun w => u (obs o w)))
  have vu : variance U μ=V i := by
    apply transportVariance
    intro u
    simpa [Measure.real] using (integral_fun_fst (μ:=P) (ν:=Q) (fun w => u (left w)))
  have vw : variance W μ=V j := by
    apply transportVariance
    intro u
    simpa [Measure.real] using (integral_fun_snd (μ:=P) (ν:=Q) (fun w => u (right w)))
  let bad := BadCut T o i j
  have good (z) (hz : z ∉ bad) : |X z-F z| ≤ x := by
    let u := List.ofFn z.1
    let v := List.ofFn z.2
    let s := run T (0,o,∅) u
    let diff := (run T s v).1-s.1-(run T (0,s.2.1,∅) v).1
    have yes : SpliceOK T o u v x := Classical.not_not.mp hz
    have b := yes v.length le_rfl
    simp only [pos,List.take_length] at b
    have vec : ‖diff‖ ≤ x := b
    have eqn : X z-F z=γ diff := by
      simp only [X,F,U,left,obs,ty,diff,s,u,v,run,List.foldl_append,map_sub]
      abel
    rw [eqn]
    exact (contract _).trans vec
  have cap (s : I) (w : List (Rows I L)) : |obs s w| ≤ J*w.length := by
    exact (contract _).trans (by simpa using runRange T J jp edge (0,s,∅) w)
  have worst (z) (_ : z ∈ bad) : |X z-F z| ≤ 2*J*m := by
    have a := cap o (List.ofFn z.1++List.ofFn z.2)
    have b := cap o (List.ofFn z.1)
    have c := cap (ty z.1) (List.ofFn z.2)
    simp only [List.length_append,List.length_ofFn,Nat.cast_add] at a b c
    change |X z-(U z+obs (ty z.1) (List.ofFn z.2))| ≤ _
    have aa : |X z| ≤ J*((i:ℝ)+j) := a
    have bb : |U z| ≤ J*i := b
    dsimp only [m,n];push_cast
    linarith only [abs_sub (X z) (U z+obs (ty z.1) (List.ofFn z.2)),abs_add_le (U z) (obs (ty z.1) (List.ofFn z.2)),aa,bb,c]
  have start := spliceSecondMoment ((finiteL2 μ X).sub (finiteL2 μ F)) bad
    (Set.to_countable bad).measurableSet x (2*J*m) good worst
  have pb : μ.real bad ≤ 1/m^200 := (badCutLaw T ν o i j).le.trans splice
  have p2 : μ.real bad*m^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right pb (sq_nonneg _)).trans ?_
    rw [one_div,← div_eq_inv_mul,div_le_one (by positivity : 0 < m^200)]
    exact pow_le_pow_right₀ one (by decide)
  have rr : Real.sqrt (∫ z, (X z-F z)^2 ∂μ) ≤ (1+2*J)*x := by
    have cost : μ.real bad*(2*J*m)^2 ≤ 4*J^2 := by nlinarith only [mul_le_mul_of_nonneg_right p2 (sq_nonneg J)]
    have sq1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) xp 2
    have bound : (∫ z, (X z-F z)^2 ∂μ) ≤ ((1+2*J)*x)^2 := by
      nlinarith only [start,cost,mul_le_mul_of_nonneg_left sq1 (show 0 ≤ 4*J^2 by positivity),
        mul_nonneg jp (sq_nonneg x)]
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (1+2*J)*x)] using Real.sqrt_le_sqrt bound
  have each (s : I) (w : Fin j → Rows I L) :
      (obs s (List.ofFn w)-right w)^2 ≤ pairPeak T s o (List.ofFn w)^2 := by
    have h := pairAt T s o (List.ofFn w) (List.ofFn w).length le_rfl
    simp only [pos,List.take_length] at h
    have cc := (contract _).trans h
    rw [map_sub] at cc
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) cc 2
  have within (w : Fin i → Rows I L) : (∫ z, (F (w,z)-(U (w,z)+W (w,z)))^2 ∂Q) ≤ D*(j:ℝ)^(0.12:ℝ) := by
    refine (integral_mono (μ:=Q) Integrable.of_finite Integrable.of_finite (fun z => ?_)).trans (types (ty w))
    simpa only [F,W,add_sub_add_left_eq_sub] using each (ty w) z
  have changeType : Real.sqrt (∫ z, (F z-(U z+W z))^2 ∂μ) ≤ Real.sqrt D*x := by
    change Real.sqrt (∫ z, _ ∂P.prod Q) ≤ _
    rw [integral_prod _ Integrable.of_finite]
    have bound := integral_mono (μ:=P) Integrable.of_finite (integrable_const _) within
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at bound
    have jm : (j:ℝ) ≤ m := by
      change (j:ℝ) ≤ (n:ℝ)
      exact_mod_cast (show j ≤ n by dsimp [n];omega)
    have id : x^2=m^(0.12:ℝ) := by dsimp [x];rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (by linarith : 0 ≤ m)];norm_num
    have upper := bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg j) jm (by norm_num : 0 ≤ (0.12:ℝ))) dp)
    rw [← id] at upper
    simpa only [Real.sqrt_mul dp,Real.sqrt_sq (by linarith : 0 ≤ x)] using Real.sqrt_le_sqrt upper
  have dev := rootRestartVariance (finiteL2 μ X) (finiteL2 μ F) (finiteL2 μ U) (finiteL2 μ W) indep _ _ rr changeType
  rw [← vx,vu,vw] at dev
  calc
    _ ≤ _ := dev
    _ = _ := by ring

/-- Balanced subdivision proves linear growth of the covariance from
the restart inequality alone; the calibration at a=1 is unnecessary here. -/
theorem linearVarianceBound (J C : ℝ) (jp : 0 ≤ J) (cp : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (V : ℕ → ℝ) (N : ℕ),
      (∀ n, 0 ≤ V n) → (∀ n, n ≤ 2 → V n ≤ (J*n)^2) →
      (∀ i j, 1 ≤ i → 1 ≤ j → i+j ≤ N →
        |Real.sqrt (V (i+j))-Real.sqrt (V i+V j)| ≤ C*((i+j:ℕ):ℝ)^(0.06:ℝ)) →
      ∀ n, 1 ≤ n → n ≤ N → V n ≤ A*n := by
  obtain ⟨K,kp,budget⟩ := spectralBudgetExists C cp
  let B := 2*J+K
  have bp : 0 ≤ B := by dsimp [B];positivity
  refine ⟨B^2,sq_nonneg _,?_⟩
  intro V N pos leaf split
  let s (n : ℕ) := Real.sqrt (V n/n)
  have sp (n : ℕ) : 0 ≤ s n := Real.sqrt_nonneg _
  have normalize (n : ℕ) (h : 0 < (n:ℝ)) : (n:ℝ)*s n^2=V n := by
    dsimp [s];rw [Real.sq_sqrt (div_nonneg (pos _) h.le)];field_simp
  have term (n : ℕ) (_ : n ≤ N) (low : 2 ≤ 2*n) (high : n ≤ 2) :
      |(1+s n)-1| ≤ B-K*(n:ℝ)^(-(0.44:ℝ)) := by
    have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have small : (n:ℝ) ≤ 2 := by exact_mod_cast high
    have scale : (n:ℝ)^(-(0.44:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one (by norm_num)
    have sn : s n ≤ 2*J := by
      have a : V n/(n:ℝ) ≤ (J*n)^2 := (div_le_self (pos n) one).trans (leaf n high)
      have b := Real.sqrt_le_sqrt a
      rw [Real.sqrt_sq (by positivity)] at b
      exact b.trans (by linarith only [mul_le_mul_of_nonneg_left small jp])
    rw [add_sub_cancel_left,abs_of_nonneg (sp n)]
    dsimp [B];linarith only [sn,mul_le_mul_of_nonneg_left scale kp]
  have step (n : ℕ) (hn : n ≤ N) (large : 2 < n) :
      |(1+s n)-1| ≤ max |(1+s (n/2))-1| |(1+s (n-n/2))-1|+C*(n:ℝ)^(-(0.44:ℝ)) := by
    simp only [add_sub_cancel_left,abs_of_nonneg (sp _)]
    let i := n/2
    let j := n-n/2
    have eqn : i+j=n := by dsimp [i,j];omega
    have hi : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by dsimp [i];omega)
    have hj : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by dsimp [j];omega)
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have sum : (i:ℝ)+j=n := by exact_mod_cast eqn
    have e := split i j (by dsimp [i];omega) (by dsimp [j];omega) (eqn ▸ hn)
    rw [eqn] at e
    have err := (abs_le.mp (normalizeSpliceVariance _ _ _ _ (pos _) (add_nonneg (pos i) (pos j)) hp e)).2
    have between := (sqrtWeightedBetween (i:ℝ) (j:ℝ) (s i) (s j) hi hj (sp _) (sp _)).2
    rw [normalize i hi,normalize j hj,sum] at between
    change s n ≤ max (s i) (s j)+_
    change s n-_ ≤ _ at err
    linarith
  intro n hn hN
  have bound := balancedSpectralWindow (fun n => 1+s n) 2 N le_rfl K C B kp budget term step n hN (by omega)
  rw [add_sub_cancel_left,abs_of_nonneg (sp n)] at bound
  have bs : s n ≤ B := bound.trans (sub_le_self _ (mul_nonneg kp (Real.rpow_nonneg (Nat.cast_nonneg n) _)))
  have eqn := normalize n (by exact_mod_cast (show 0 < n by omega))
  nlinarith only [eqn,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sp n) bs 2) (Nat.cast_nonneg n)]

theorem rootVarianceRange (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (γ : G →+ ℝ) (contract : ∀ v, |γ v| ≤ ‖v‖) (J : ℝ) (jp : 0 ≤ J)
    (edge : ∀ i l x t, T i l=some (x,t) → ‖x‖ ≤ J) (m : ℕ) :
    rootVariance T ν o γ m ≤ (J*m)^2 := by
  let f := fun (w : Fin m → Rows I L) => γ (run T (0,o,∅) (List.ofFn w)).1
  have pt (w) : (f w)^2 ≤ (J*m)^2 := by
    have cap := (contract _).trans (runRange T J jp edge (0,o,∅) (List.ofFn w))
    simp only [norm_zero,zero_add,List.length_ofFn] at cap
    simpa only [f,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) cap 2
  have h := integral_mono (μ:=words ν m) Integrable.of_finite (integrable_const _) pt
  exact (variance_le_expectation_sq (finiteL2 (words ν m) f).aestronglyMeasurable).trans (by simpa [Measure.real] using h)

end Covariance

section Application
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L]

/-- The path-maximum estimate on the periodic-lattice proposal clock.
All probabilistic input about the reinforced paths is the deterministic-cut
splice hypothesis S. The parent tree and affine symmetries are graph data. -/
theorem proposalPathMaximum (T : Table (Cell d) I L) (o : I) (p : I → I) (l : I → L)
    (h : ℕ) (fixes : p o=o) (height : ∀ i, p^[h] i=o) (hold : T o (l o)=none)
    (parentEdge : ∀ i, i ≠ o → ∃ v, T i (l i)=some (v,p i))
    (g : F → TableSymmetry T) (fixed : ∀ x : Cell d, (∀ k, (g k).A x=x) → x=0)
    (J : ℝ) (jp : 0 ≤ J) (edge : ∀ i k x t, T i k=some (x,t) → ‖x‖ ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ N : ℕ,
      (∀ s m i, i ≤ m → 2 ≤ m → m ≤ N →
        (words (tickLaw I L a ha) m).real (FullBad T s i m) ≤ 1/(m:ℝ)^200) →
      ∀ m ≤ N, ∀ s, peakMoment T (tickLaw I L a ha) s m ≤ C*(m:ℝ)^150 := by
  obtain ⟨D,dp,pair⟩ := proposalPairMaximum T o p l h fixes height hold parentEdge J jp edge
  obtain ⟨B,bp,mean⟩ := meanFromSymmetries g fixed D dp
  obtain ⟨A,ap,cov⟩ := linearVarianceBound J (1+2*J+Real.sqrt D) jp (by positivity)
  obtain ⟨C,cp,all⟩ := uniformFreshPathMaximumForLaws T J (2*((d:ℝ)*(A+B^2)+D)) jp (by positivity) edge
  refine ⟨C,cp,?_⟩
  intro a ha weak N splice
  let ν := tickLaw I L a ha
  have types (m : ℕ) (hm : 1 ≤ m) (hN : m ≤ N) := pair a ha weak m hm (fun s i hi hh => splice s m i hi hh hN)
  have proj (k : Fin d) (v : Cell d) : |v k| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v k
  apply all ν N
  · intro s m hN
    cases m with
    | zero => simp [endpointSecond,run]
    | succ n =>
      let m := n+1
      have hm : 1 ≤ m := Nat.succ_pos _
      apply endpointFromRoot T ν o s m hm A B D dp
      · intro k
        let γ := (EuclideanSpace.proj (𝕜:=ℝ) k : Cell d →L[ℝ] ℝ).toLinearMap.toAddMonoidHom
        have cγ (v : Cell d) : |γ v| ≤ ‖v‖ := proj k v
        apply cov (rootVariance T ν o γ) N (fun _ => variance_nonneg _ _)
          (fun t _ => rootVarianceRange T ν o γ cγ J jp edge t) _ m hm hN
        intro i j hi hj hN'
        apply rootVarianceSplice T ν o γ cγ J D jp dp edge i j hi hj
        · exact splice o (i+j) i (by omega) (by omega) hN'
        · exact fun t => types j hj (by omega) t o
      · intro k
        have mb := mean a ha m hm (types m hm hN) o
        have cb := (proj k (meanWord T ν o m)).trans mb
        let ev := (EuclideanSpace.proj (𝕜:=ℝ) k : Cell d →L[ℝ] ℝ)
        have eqn := ev.integral_comp_comm (μ:=words ν m) (φ:=endpoint T o) Integrable.of_finite
        change (∫ w, endpoint T o w k ∂words ν m)=(meanWord T ν o m) k at eqn
        rw [eqn];exact cb
      · exact (endpointComparison (T:=T) (ν:=ν) s o m).trans (types m hm hN s o)
  · intro s i j hm hN
    exact (badCutLaw T ν s i j).le.trans (splice s (i+j) i (by omega) hm hN)
end Application

#print axioms findBlock
#print axioms eventAppend
#print axioms avoidProbability
#print axioms pairAt
#print axioms pairRange
#print axioms peakAtCommonCut
#print axioms forcingGivesCut
#print axioms trialMoment
#print axioms trialWindow
#print axioms uniformPairMaximum
#print axioms proposalPairMaximum
#print axioms TableSymmetry.tickEquivariant
#print axioms TableSymmetry.runEquivariant
#print axioms TableSymmetry.transformedEndpoint
#print axioms rowSymmetryLaw
#print axioms affineMeanIdentity
#print axioms endpointComparison
#print axioms meanFromSymmetries
#print axioms rootVarianceSplice
#print axioms linearVarianceBound
#print axioms rootVarianceRange
#print axioms proposalPathMaximum
end TypeSynchronization

end ORRW.Theorem11
