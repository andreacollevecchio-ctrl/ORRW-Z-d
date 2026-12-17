import GaussianComparison
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Martingale.OptionalStopping

/-! # Gaussian coupling of independent ORRW proposal blocks -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators InnerProductSpace ProbabilityTheory

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

/-- The sole path estimate used below. It tests both the starting type and
the cut on the original word of proposals, for each available length. -/
def Splices {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (N : ℕ) : Prop :=
  ∀ s m i, i ≤ m → 2 ≤ m → m ≤ N → (words ν m).real (FullBad T s i m) ≤ 1/(m:ℝ)^200

/-- Graph data already specified in the periodic lattice construction. -/
structure Geometry {d : ℕ} {I L : Type*} (F : Type*) (T : Table (Cell d) I L) where
  root : I
  parent : I → I
  label : I → L
  height : ℕ
  fixes : parent root=root
  reaches : ∀ i, parent^[height] i=root
  hold : T root (label root)=none
  parentEdge : ∀ i, i ≠ root → ∃ v, T i (label i)=some (v,parent i)
  symmetry : F → TableSymmetry T
  fixed : ∀ v, (∀ f, (symmetry f).A v=v) → v=0
  step : ℝ
  step_nonneg : 0 ≤ step
  edge : ∀ i l x t, T i l=some (x,t) → ‖x‖ ≤ step

section Root
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T)

include G in
theorem maximumOnWords :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ N,
      Splices T (tickLaw I L a ha) N → ∀ m ≤ N, ∀ s,
      peakMoment T (tickLaw I L a ha) s m ≤ C*(m:ℝ)^150 :=
  proposalPathMaximum T G.root G.parent G.label G.height G.fixes G.reaches G.hold
    G.parentEdge G.symmetry G.fixed G.step G.step_nonneg G.edge

omit [Fintype F] in
/-- A uniform covariance comparison for the concrete reinforced words. In a
unit projection, the target is exactly the variance at N divided by N. -/
theorem covarianceOfWords :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ N,
      Splices T (tickLaw I L a ha) N → ∀ (γ : Cell d →+ ℝ), (∀ v, |γ v| ≤ ‖v‖) →
      let V := rootVariance T (tickLaw I L a ha) G.root γ
      (∀ n ≤ N, V n ≤ A*n) ∧ ∀ n, 1 ≤ n → n ≤ N →
        |V n/n - V N/N| ≤ C*(n:ℝ)^(-(0.44:ℝ)) := by
  obtain ⟨D,dp,pair⟩ := proposalPairMaximum T G.root G.parent G.label G.height G.fixes G.reaches
    G.hold G.parentEdge G.step G.step_nonneg G.edge
  let K := 1+2*G.step+Real.sqrt D
  have kp : 0 ≤ K := by dsimp [K]; linarith [G.step_nonneg,Real.sqrt_nonneg D]
  obtain ⟨A,ap,upper⟩ := linearVarianceBound G.step K G.step_nonneg kp
  let C := 2*(K*(2*Real.sqrt A))*(2:ℝ)^(0.56:ℝ)/(2-(2:ℝ)^(0.56:ℝ))
  have den : (2:ℝ)^(0.56:ℝ) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) (by norm_num : (0.56:ℝ)<1)
  have cp : 0 ≤ C := by dsimp [C]; exact div_nonneg (by positivity) (by linarith)
  refine ⟨A,C,ap,cp,?_⟩
  intro a ha weak N splice γ contraction V
  let ν := tickLaw I L a ha
  have non (n : ℕ) : 0 ≤ V n := variance_nonneg _ _
  have zero : V 0=0 := by simp [V,rootVariance,run,variance,evariance,centralMoment]
  have split (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hN : i+j ≤ N) :
      |Real.sqrt (V (i+j))-Real.sqrt (V i+V j)| ≤ K*((i+j:ℕ):ℝ)^(0.06:ℝ) := by
    apply rootVarianceSplice T ν G.root γ contraction G.step D G.step_nonneg dp G.edge i j hi hj
    · exact splice G.root (i+j) i (by omega) (by omega) hN
    · exact fun s => pair a ha weak j hj (fun t k hk h₂ => splice t j k hk h₂ (by omega)) s G.root
  have lin (n : ℕ) (hN : n ≤ N) : V n ≤ A*n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [zero]
    · exact upper V N non (fun t _ => rootVarianceRange T ν G.root γ contraction G.step G.step_nonneg G.edge t) split n hn hN
  refine ⟨lin,?_⟩
  intro n hn hN
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have Np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := commonProjectedCovariance (fun _ : Unit => V) N (by omega) K (Real.sqrt A) kp
    (Real.sqrt_nonneg _) (fun _ => zero) (fun _ => non)
    (fun _ t ht => by simpa only [Real.sq_sqrt ap] using lin t ht)
    (fun _ i j h hi hj => split i j hi hj h) () n hN
  have eqn : V n/(n:ℝ)-V N/(N:ℝ)=(V n-((n:ℝ)/N)*V N)/n := by
    rw [sub_div];congr 1;field_simp [np.ne',Np.ne'];ring_nf
  rw [eqn,abs_div,abs_of_pos np,div_le_iff₀ np]
  have power : (n:ℝ)^(-(0.44:ℝ))*(n:ℝ)=(n:ℝ)^(0.56:ℝ) := by
    conv_lhs => rhs;rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add np];norm_num
  rw [mul_assoc,power];exact h

end Root
end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open scoped Classical
open ProposalArrays PathMaximum TypeSynchronization GridCoupling
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

noncomputable def rawWord (T : Table (Cell d) I L) (o : I) (n : ℕ) (w : Fin n → Rows I L) :=
  (Real.sqrt (n:ℝ))⁻¹ • endpoint T o w

noncomputable def centeredWord (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (o : I) (n : ℕ) (w : Fin n → Rows I L) :=
  rawWord T o n w-∫ z, rawWord T o n z ∂words ν n

private noncomputable def direction (x : Cell d) := (innerSL ℝ x).toLinearMap.toAddMonoidHom

theorem wordMean (T : Table (Cell d) I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (o : I) (n : ℕ) (x : Cell d) :
    (∫ w, ⟪x,centeredWord T ν o n w⟫_ℝ ∂words ν n)=0 := by
  rw [integral_inner Integrable.of_finite]
  simp only [centeredWord,integral_sub Integrable.of_finite (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,sub_self,inner_zero_right]

theorem wordSecond (T : Table (Cell d) I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (o : I) (n : ℕ) (x : Cell d) :
    (∫ w, ⟪x,centeredWord T ν o n w⟫_ℝ^2 ∂words ν n)=rootVariance T ν o (direction x) n/n := by
  let P := words ν n
  let f := fun w : Fin n → Rows I L => ⟪x,endpoint T o w⟫_ℝ
  let g := fun w : Fin n → Rows I L => ⟪x,rawWord T o n w⟫_ℝ
  have v := variance_eq_integral (μ:=P) (X:=g) (measurable_of_countable _).aemeasurable
  have eqn (w : Fin n → Rows I L) : ⟪x,centeredWord T ν o n w⟫_ℝ=g w-∫ w, g w ∂P := by
    simp only [centeredWord,inner_sub_right,g,integral_inner (μ:=P) Integrable.of_finite];rfl
  simp_rw [eqn];rw [← v]
  have gf : g=fun w => (Real.sqrt (n:ℝ))⁻¹*f w := by funext w;exact real_inner_smul_right .. 
  rw [gf,variance_mul,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  change (n:ℝ)⁻¹*variance f P=variance f P/n
  ring

private theorem rawMoment (T : Table (Cell d) I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (n : ℕ) (hn : 1 ≤ n) (H : ℝ) (h : peakMoment T ν o n ≤ H*(n:ℝ)^150) :
    (∫ w, ‖rawWord T o n w‖^300 ∂words ν n) ≤ H := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have b (w : Fin n → Rows I L) : ‖endpoint T o w‖ ≤ peak T o (List.ofFn w) := by
    have b := at_le_peak T o (List.ofFn w) (List.ofFn w).length le_rfl
    simpa only [pos,List.take_length,endpoint] using b
  have z := integral_mono (μ:=words ν n) Integrable.of_finite Integrable.of_finite
    (fun w => pow_le_pow_left₀ (norm_nonneg _) (b w) 300)
  change (∫ w, ‖endpoint T o w‖^300 ∂words ν n) ≤ peakMoment T ν o n at z
  have sq : (Real.sqrt (n:ℝ))^300=(n:ℝ)^150 := by rw [show 300=2*150 by decide,pow_mul,Real.sq_sqrt np.le]
  simp only [rawWord,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (n:ℝ))),mul_pow,integral_const_mul,inv_pow,sq]
  rw [← div_eq_inv_mul,div_le_iff₀ (pow_pos np _)]
  exact z.trans h

theorem centeredThird (T : Table (Cell d) I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (n : ℕ) (hn : 1 ≤ n) (H : ℝ) (h : peakMoment T ν o n ≤ H*(n:ℝ)^150) :
    (∫ w, ‖centeredWord T ν o n w‖^3 ∂words ν n) ≤ 8*(1+H+(1+H)^3) := by
  let P := words ν n
  let Z := rawWord T o n
  have raw := rawMoment T ν o n hn H h
  have lower (p : ℕ) (hp : p ≤ 300) : (∫ w, ‖Z w‖^p ∂P) ≤ 1+H := by
    have h := lowerMoment P (fun w => ‖Z w‖) p 300 hp Integrable.of_finite Integrable.of_finite
    simp only [abs_of_nonneg (norm_nonneg _)] at h
    exact ((le_abs_self _).trans h).trans (add_le_add_left raw 1)
  have mean : ‖∫ w, Z w ∂P‖ ≤ 1+H := by
    apply (norm_integral_le_integral_norm Z).trans;simpa using lower 1 (by decide)
  have pt (w) : ‖centeredWord T ν o n w‖^3 ≤ 8*(‖Z w‖^3+(1+H)^3) := by
    have h₁ := (norm_sub_le (Z w) (∫ w, Z w ∂P)).trans (add_le_add_left mean _)
    change ‖Z w-∫ w, Z w ∂P‖^3 ≤ _
    rcases le_total ‖Z w‖ (1+H) with hb|hb
    · have hh := pow_le_pow_left₀ (norm_nonneg _) (h₁.trans (show ‖Z w‖+(1+H) ≤ 2*(1+H) by linarith)) 3
      nlinarith only [hh,pow_nonneg (norm_nonneg (Z w)) 3]
    · have hh := pow_le_pow_left₀ (norm_nonneg _) (h₁.trans (show ‖Z w‖+(1+H) ≤ 2*‖Z w‖ by linarith)) 3
      nlinarith only [hh,pow_nonneg ((norm_nonneg _).trans mean) 3]
  have hi := integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite pt
  rw [integral_const_mul,integral_add Integrable.of_finite (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at hi
  linarith only [hi,lower 3 (by decide)]

/-- The two increments compared below are the normalized, centred root
word at length n and a Gaussian constructed from the word law at N. -/
theorem wordAndHorizonGaussian {F : Type*} [Nonempty L] {T : Table (Cell d) I L}
    (G : Geometry F T) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ a ha, 2⁻¹ ≤ a → ∀ N, Splices T (tickLaw I L a ha) N →
    ∀ n, 1 ≤ n → n ≤ N →
    let ν := tickLaw I L a ha
    let P := words ν n
    let P₀ := words ν N
    let X := centeredWord T ν G.root n
    let Y := gaussianCopy P₀ (centeredWord T ν G.root N)
    let Q := standardNormals (Fin N → Rows I L)
    (∀ x, (∫ w, ⟪x,X w⟫_ℝ ∂P)=∫ z, ⟪x,Y z⟫_ℝ ∂Q) ∧
    (∀ x, |(∫ w, ⟪x,X w⟫_ℝ^2 ∂P)-(∫ z, ⟪x,Y z⟫_ℝ^2 ∂Q)| ≤ C*(n:ℝ)^(-(0.44:ℝ))*‖x‖^2) ∧
    (∀ x, (∫ z, ⟪x,Y z⟫_ℝ^2 ∂Q) ≤ A*‖x‖^2) := by
  obtain ⟨A,C,ap,cp,h⟩ := covarianceOfWords G
  refine ⟨A,C,ap,cp,?_⟩
  intro a ha weak N splice n hn hN ν P P₀ X Y Q
  have Ymom (u : Cell d) := gaussianMoments Q _ (projectionOfCopy P₀ (centeredWord T ν G.root N) u)
  have mean (x : Cell d) := wordMean T ν G.root n x
  refine ⟨fun x => (mean x).trans (Ymom x).1.symm,?_⟩
  let V := fun u => rootVariance T ν G.root (direction u)
  have reduce (x : Cell d) : ∃ u : Cell d, ‖u‖ ≤ 1 ∧ x=‖x‖ • u := by
    by_cases hx : x=0
    · exact ⟨0,by simp,by simp [hx]⟩
    · refine ⟨‖x‖⁻¹ • x,?_,?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  have scale (c : ℝ) (u : Cell d) (j : ℕ) : V (c • u) j=c^2*V u j := by
    change variance (fun w => ⟪c • u,endpoint T G.root w⟫_ℝ) (words ν j)=_
    simp_rw [real_inner_smul_left];exact variance_mul .. 
  have all (x : Cell d) : |V x n/n-V x N/N| ≤ C*(n:ℝ)^(-(0.44:ℝ))*‖x‖^2 ∧ V x N/N ≤ A*‖x‖^2 := by
    obtain ⟨u,hu,eqn⟩ := reduce x
    have bound := h a ha weak N splice (direction u) (fun z => (abs_real_inner_le_norm u z).trans
      (by simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg z)))
    have np : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have b := bound.2 n hn hN
    have lin := (div_le_iff₀ np).mpr (bound.1 N le_rfl)
    have ex (j : ℕ) : V x j=‖x‖^2*V u j := by conv_lhs => rw [eqn];exact scale .. 
    rw [ex n,ex N,mul_div_assoc,mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact ⟨(mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq (mul_comm ..),
      (mul_le_mul_of_nonneg_left lin (sq_nonneg _)).trans_eq (mul_comm ..)⟩
  have ys (x : Cell d) : (∫ z, ⟪x,Y z⟫_ℝ^2 ∂Q)=V x N/N :=
    (Ymom x).2.trans (wordSecond T ν G.root N x)
  exact ⟨fun x => by rw [ys x,show (∫ w, ⟪x,X w⟫_ℝ^2 ∂P)=V x n/n from wordSecond ..];exact (all x).1,
    fun x => by rw [ys x];exact (all x).2⟩

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

/-- The integer choice of the piece length implies l ≥ k³ even before
taking any asymptotic limit. -/
theorem gridPieceLower (m : ℕ) (hm : 1 ≤ m) :
    let k := ⌊(m:ℝ)^(0.20:ℝ)⌋₊
    k^3 ≤ m/k^2 := by
  intro k
  have kp := (pieceDimensions m hm).1
  apply (Nat.le_div_iff_mul_le (pow_pos kp 2)).2
  rw [← pow_add]
  have f := pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) (0.20:ℝ))) 5
  have eqn : ((m:ℝ)^(0.20:ℝ))^5=m := by rw [← Real.rpow_natCast _ 5,← Real.rpow_mul (Nat.cast_nonneg m)];norm_num
  rw [eqn] at f;exact_mod_cast f

private theorem traceFromDirections {d : ℕ} {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    (P : Measure Ω) (Q : Measure W) (X : Ω → Cell d) (Y : W → Cell d)
    (ix : ∀ u, Integrable (fun w => ⟪u,X w⟫_ℝ^2) P) (iy : ∀ u, Integrable (fun w => ⟪u,Y w⟫_ℝ^2) Q)
    (v : ℝ) (cmp : ∀ u, |(∫ w, ⟪u,X w⟫_ℝ^2 ∂P)-(∫ w, ⟪u,Y w⟫_ℝ^2 ∂Q)| ≤ v*‖u‖^2) :
    |(∫ w, ‖X w‖^2 ∂P)-(∫ w, ‖Y w‖^2 ∂Q)| ≤ v*d := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have ex (z : Cell d) : ‖z‖^2=∑ i, ⟪b i,z⟫_ℝ^2 := by
    simpa [Real.norm_eq_abs] using (b.sum_sq_norm_inner z).symm
  simp_rw [ex]
  rw [integral_finset_sum _ (fun i _ => ix (b i)),integral_finset_sum _ (fun i _ => iy (b i)),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa [b.norm_eq_one,mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cmp (b i))

/-- Uniform, setwise Gaussian comparison applied to independent, centred
ORRW root pieces. All spatial variables are in smoothing units: the
piece multiplier k^(-.40) is k^(-1/2) divided by epsilon=k^(-.10).
The comparator is built from the horizon N, not from the piece length. -/
theorem actualSmoothedBlocks {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a ha, 2⁻¹ ≤ a → ∀ N, Splices T (tickLaw I L a ha) N →
    ∀ k l : ℕ, 1 ≤ k → k^3 ≤ l → l ≤ N →
    let ν := tickLaw I L a ha
    let P := words ν l
    let X := centeredWord T ν G.root l
    let Y := gaussianCopy (words ν N) (centeredWord T ν G.root N)
    let Q := standardNormals (Fin N → Rows I L)
    let s := (k:ℝ)^(-0.40:ℝ)
    ∀ S : Set (Cell d),
      |(∫ w, setTest S (total (fun z => s • X z) w) ∂iid P k)-
       (∫ w, setTest S (total (fun z => s • Y z) w) ∂iid Q k)| ≤ K*(k:ℝ)^(-0.20:ℝ) := by
  obtain ⟨H,hp,peak⟩ := maximumOnWords G
  obtain ⟨A,D,ap,dp,compare⟩ := wordAndHorizonGaussian G
  obtain ⟨C,cp,taylor⟩ := gaussianL1Taylor (E:=Cell d)
  let M := 8*(1+H+(1+H)^3)+vectorNormalMoment d 3*(Real.sqrt A)^3
  let J := ∫ x : Cell d, secondEnvelope d x
  have jp : 0 ≤ J := integral_nonneg (fun x => by dsimp [secondEnvelope,shape];positivity)
  have normPos : 0 ≤ normalMoment 3 := integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
  have mp : 0 ≤ M := by dsimp [M,vectorNormalMoment];positivity
  refine ⟨C*M+D*J,by positivity,?_⟩
  intro a ha weak N splice k l hk kl lN ν P X Y Q s S
  have ko : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have kp : 0 < (k:ℝ) := by linarith
  have lo : 1 ≤ l := (pow_pos (by omega : 0<k) 3).trans_le kl
  have sp : 0 ≤ s := Real.rpow_nonneg kp.le _
  have ⟨mean,cmp,cap⟩ := compare a ha weak N splice l lo lN
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let var (x : Cell d) : ℝ≥0 := ⟨∫ w, ⟪x,centeredWord T ν G.root N w⟫_ℝ^2 ∂words ν N,integral_nonneg (fun _ => sq_nonneg _)⟩
  have law (x : Cell d) : Q.map (fun w => ⟪x,Y w⟫_ℝ)=gaussianReal 0 (var x) := projectionOfCopy .. 
  have vcap (i : Fin d) : (var (b i):ℝ) ≤ A := by
    rw [← (gaussianMoments Q _ (law (b i))).2]
    simpa only [b.norm_eq_one,one_pow,mul_one] using cap (b i)
  have gm := gaussianVectorMoment Q Y (measurableCopy ..) b 3 (by decide) (fun i => var (b i)) A (fun i => law _) vcap
  have iy (x : Cell d) : Integrable (fun w => ⟪x,Y w⟫_ℝ^2) Q := by
    simpa only [sq_abs] using (gaussianAbsMoment Q _ (law x) 2).1
  have tr := traceFromDirections P Q X Y (fun _ => Integrable.of_finite) iy _ cmp
  let e := D*(l:ℝ)^(-(0.44:ℝ))
  have scaled (u : Cell d) : |(∫ w, ⟪u,s • X w⟫_ℝ^2 ∂P)-(∫ w, ⟪u,s • Y w⟫_ℝ^2 ∂Q)| ≤ (s^2*e)*‖u‖^2 := by
    simp only [real_inner_smul_right,mul_pow,integral_const_mul,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg s)]
    simpa only [e,mul_assoc] using mul_le_mul_of_nonneg_left (cmp u) (sq_nonneg s)
  have isY : Integrable (fun w => ‖s • Y w‖^3) Q := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg sp,mul_pow] using gm.1.const_mul (s^3)
  have bnd := testedIndependentSums P Q (fun w => s • X w) (fun w => s • Y w) d (measurable_of_countable _)
    (measurable_const.smul (measurableCopy ..)) Integrable.of_finite isY C taylor (s^2*e)
    (fun x => by simpa only [real_inner_smul_right,integral_const_mul] using congrArg (fun z => s*z) (mean x))
    scaled (by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg sp,mul_pow,integral_const_mul,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg s)]
      simpa only [e,mul_assoc] using mul_le_mul_of_nonneg_left tr (sq_nonneg s)) k S
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg sp,mul_pow,integral_const_mul] at bnd
  have moments : (∫ w, ‖X w‖^3 ∂P)+(∫ z, ‖Y z‖^3 ∂Q) ≤ M :=
    add_le_add (centeredThird T ν G.root l lo H (peak a ha weak N splice l lN G.root)) (by simpa only [Fintype.card_fin] using gm.2)
  have ej : (l:ℝ)^(-(0.44:ℝ)) ≤ (k:ℝ)^(-(1.32:ℝ)) := by
    have pr : (0:ℝ)<(k:ℝ)^3 := pow_pos kp _
    have v := Real.rpow_le_rpow_of_nonpos pr (show (k:ℝ)^3 ≤ (l:ℝ) by exact_mod_cast kl) (by norm_num : -(0.44:ℝ) ≤ 0)
    simpa only [← Real.rpow_natCast (k:ℝ) 3,← Real.rpow_mul kp.le,Nat.cast_ofNat,show (3:ℝ)* -(0.44:ℝ)= -(1.32:ℝ) by norm_num] using v
  have idp (n : ℕ) : s^n=(k:ℝ)^((-0.40:ℝ)*n) := by dsimp [s];rw [Real.rpow_mul kp.le,Real.rpow_natCast]
  have r₃ : (k:ℝ)*s^3=(k:ℝ)^(-0.20:ℝ) := by
    rw [idp];nth_rw 1 [← Real.rpow_one (k:ℝ)]
    rw [← Real.rpow_add kp];norm_num
  have r₂ : (k:ℝ)*s^2*(l:ℝ)^(-(0.44:ℝ)) ≤ (k:ℝ)^(-0.20:ℝ) := by
    calc
      _ ≤ (k:ℝ)*s^2*(k:ℝ)^(-(1.32:ℝ)) := mul_le_mul_of_nonneg_left ej (by positivity)
      _ = (k:ℝ)^(-(1.12:ℝ)) := by
        rw [idp];nth_rw 1 [← Real.rpow_one (k:ℝ)]
        rw [← Real.rpow_add kp,← Real.rpow_add kp];norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ko (by norm_num)
  refine bnd.trans ?_
  calc
    _ = ((k:ℝ)*s^3)*C*((∫ w, ‖X w‖^3 ∂P)+(∫ w, ‖Y w‖^3 ∂Q))+((k:ℝ)*s^2*(l:ℝ)^(-(0.44:ℝ)))*(D*J) := by dsimp only [e,J];ring
    _ ≤ (k:ℝ)^(-0.20:ℝ)*C*M+(k:ℝ)^(-0.20:ℝ)*(D*J) := by
      rw [r₃];exact add_le_add (mul_le_mul_of_nonneg_left moments (by positivity)) (mul_le_mul_of_nonneg_right r₂ (mul_nonneg dp jp))
    _ = _ := by ring

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

variable {d : ℕ}
noncomputable def groupValue {A E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : A → E) (k : ℕ) (w : Fin k → A) := (Real.sqrt (k:ℝ))⁻¹ • total f w

theorem measurableGroup {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : Ω → E} (mf : Measurable f) (k : ℕ) :
    Measurable (groupValue f k) := measurable_const.smul (measurableTotal mf k)

/-- Projection of the normalized sum has the same Gaussian law as the
projection of one piece. This checks the covariance of the group itself. -/
theorem groupedProjection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → Cell d) (my : Measurable Y) (u : Cell d) (v : ℝ≥0)
    (law : P.map (fun z => ⟪u,Y z⟫_ℝ)=gaussianReal 0 v) (k : ℕ) (hk : 0<k) :
    (iid P k).map (fun w => ⟪u,groupValue Y k w⟫_ℝ)=gaussianReal 0 v := by
  let f := fun z => ⟪u,Y z⟫_ℝ
  let t := (Real.sqrt (k:ℝ))⁻¹
  let g := fun z : Fin k → ℝ => t*∑ i, z i
  have mg : Measurable g := measurable_const.mul (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  have proj : MeasurePreserving f P (gaussianReal 0 v) := ⟨(continuous_const.inner continuous_id).measurable.comp my,law⟩
  have p := measurePreserving_pi (fun _ : Fin k => P) (fun _ => gaussianReal 0 v) (fun _ => proj)
  let s := Real.sqrt (v:ℝ)
  have std : MeasurePreserving (fun x : ℝ => s*x) (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨measurable_const.mul measurable_id,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero,mul_one];congr 1;ext;exact Real.sq_sqrt v.2
  have r := measurePreserving_pi (fun _ : Fin k => gaussianReal 0 1) (fun _ => gaussianReal 0 v) (fun _ => std)
  have m := Measure.map_map (μ:=iid P k) mg p.measurable
  rw [p.map_eq] at m
  have v₀ := Measure.map_map (μ:=standardNormals (Fin k)) mg r.measurable
  rw [r.map_eq] at v₀
  have eq₁ : (fun w => ⟪u,groupValue Y k w⟫_ℝ)=g ∘ (fun w i => f (w i)) := by
    funext w;simp only [Function.comp_apply,g,groupValue,real_inner_smul_right,inner_sum,total,t,f]
  have eq₂ : g ∘ (fun w i => s*w i)=fun w : Fin k → ℝ => ∑ i, (t*s)*w i := by
    funext w;dsimp [g];rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
  rw [eq₁,← m,v₀,eq₂,gaussianLinearForm]
  congr 1;ext
  change (∑ _ : Fin k, (t*s)^2)=(v:ℝ)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,t,s,mul_pow,inv_pow,
    Real.sq_sqrt v.2,Real.sq_sqrt (Nat.cast_nonneg k)]
  field_simp [show (k:ℝ) ≠ 0 by exact_mod_cast hk.ne']

/-- Moment bound uniform over the underlying finite alphabets, the number
of pieces and their distribution. -/
theorem finiteGroupMoment (d : ℕ) (H : ℝ) (hp : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type*) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure A) [IsProbabilityMeasure P] (X : A → Cell d), (∀ u, (∫ w, ⟪u,X w⟫_ℝ ∂P)=0) →
    (∫ w, ‖X w‖^300 ∂P) ≤ H → ∀ k, 0<k → (∫ w, ‖groupValue X k w‖^300 ∂iid P k) ≤ C := by
  obtain ⟨K,kp,h⟩ := finiteSumEvenMoment H hp 300 150 (by decide)
  let c := (d:ℝ)^((300:ℝ)-1)*d*K
  refine ⟨c,by dsimp [c];positivity,?_⟩
  intro A _ _ _ P _ X mean high k hk
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have coord (i : Fin d) : Integrable (fun w => |⟪b i,groupValue X k w⟫_ℝ|^300) (iid P k) ∧
      (∫ w, |⟪b i,groupValue X k w⟫_ℝ|^300 ∂iid P k) ≤ K := by
    refine ⟨Integrable.of_finite,?_⟩
    let f := fun w => ⟪b i,X w⟫_ℝ
    have bd : (∫ w, |f w|^300 ∂P) ≤ H := by
      refine (integral_mono Integrable.of_finite Integrable.of_finite (fun w =>
        pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm (b i) (X w)).trans_eq (by rw [b.norm_eq_one,one_mul])) 300)).trans high
    have raw := h A P f (mean (b i)) bd k
    have eqn (w : Fin k → A) : ⟪b i,groupValue X k w⟫_ℝ=(Real.sqrt (k:ℝ))⁻¹*total f w := by
      simp only [groupValue,real_inner_smul_right,total,inner_sum,f]
    simp only [eqn,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (k:ℝ))),mul_pow,integral_const_mul,inv_pow,
      show (Real.sqrt (k:ℝ))^300=(k:ℝ)^150 by rw [show 300=2*150 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg k)]]
    rw [← div_eq_inv_mul,div_le_iff₀ (pow_pos (show 0 < (k:ℝ) by exact_mod_cast hk) _)]
    exact raw
  simpa only [Fintype.card_fin,c] using (normMomentFromProjections (iid P k) (groupValue X k) (measurable_of_countable _) b 300 (by decide) K coord).2

theorem addPowBound {E : Type*} [NormedAddCommGroup E] (x y : E) (p : ℕ) :
    ‖x+y‖^p ≤ 2^p*(‖x‖^p+‖y‖^p) := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · have bd := pow_le_pow_left₀ (norm_nonneg (x+y)) ((norm_add_le x y).trans (by linarith : ‖x‖+‖y‖ ≤ 2*‖y‖)) p
    rw [mul_pow] at bd
    exact bd.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)) (by positivity))
  · have bd := pow_le_pow_left₀ (norm_nonneg (x+y)) ((norm_add_le x y).trans (by linarith : ‖x‖+‖y‖ ≤ 2*‖x‖)) p
    rw [mul_pow] at bd
    exact bd.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)) (by positivity))


theorem centeredWordMoment {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (o : I) (n : ℕ) (hn : 1 ≤ n)
    (H : ℝ) (mx : peakMoment T ν o n ≤ H*(n:ℝ)^150) :
    (∫ w, ‖centeredWord T ν o n w‖^300 ∂words ν n) ≤ 2^300*(H+(1+H)^300) := by
  let P := words ν n
  let X := rawWord T o n
  have raw := rawMoment T ν o n hn H mx
  have mean : ‖∫ w, X w ∂P‖ ≤ 1+H := by
    have h := lowerMoment P (fun w => ‖X w‖) 1 300 (by decide) Integrable.of_finite Integrable.of_finite
    simp only [pow_one,abs_of_nonneg (norm_nonneg _)] at h
    exact (norm_integral_le_integral_norm _).trans (((le_abs_self _).trans h).trans (add_le_add_left raw 1))
  have pt (w) := addPowBound (X w) (-(∫ z, X z ∂P)) 300
  simp only [norm_neg,← sub_eq_add_neg] at pt
  have z := integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite pt
  rw [integral_const_mul,integral_add Integrable.of_finite (integrable_const _)] at z
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at z
  exact z.trans (mul_le_mul_of_nonneg_left (add_le_add raw (pow_le_pow_left₀ (norm_nonneg _) mean _)) (by positivity))

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def noisePower (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (p : ℕ) := ∫ z : E, ‖z‖^p ∂noise E

/-- Both the noise cost and the high moment used on a mismatch are
computed on the original product experiment, before disintegration. -/
theorem experimentCosts (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → E) (mf : Measurable f)
    (ε : ℝ) (ep : 0 ≤ ε) (eu : ε ≤ 1) (H : ℝ)
    (int : Integrable (fun w => ‖ε • f w‖^300) P) (high : (∫ w, ‖ε • f w‖^300 ∂P) ≤ H) :
    let V := experiment P f ε
    Integrable (fun z : E × E => dist z.1 z.2^2) V ∧
    (∫ z : E × E, dist z.1 z.2^2 ∂V)=ε^2*noisePower E 2 ∧
    Integrable (fun x : E => ‖x‖^300) V.snd ∧
    (∫ x : E, ‖x‖^300 ∂V.snd) ≤ 2^300*(H+noisePower E 300) := by
  intro V
  let U := P.prod (noise E)
  let right := fun z : Ω × E => ε • (f z.1+z.2)
  let left := fun z : Ω × E => ε • f z.1
  have mr : Measurable right := measurable_const.smul ((mf.comp measurable_fst).add measurable_snd)
  have ml : Measurable left := measurable_const.smul (mf.comp measurable_fst)
  have join : MeasurePreserving (fun z => (left z,right z)) U V := ⟨ml.prodMk mr,rfl⟩
  have obs : MeasurePreserving right U V.snd := ⟨mr,(Measure.snd_map_prodMk (μ:=U) (X:=left) (Y:=right) ml).symm⟩
  have pl : MeasurePreserving Prod.fst U P := ⟨measurable_fst,Measure.fst_prod⟩
  have pr : MeasurePreserving Prod.snd U (noise E) := ⟨measurable_snd,Measure.snd_prod⟩
  have noiseI (p : ℕ) : Integrable (fun z : Ω × E => ‖z.2‖^p) U :=
    (pr.integrable_comp ((measurable_id.norm.pow_const p).aestronglyMeasurable)).2 (noiseMoment p)
  let cost := fun z : E × E => dist z.1 z.2^2
  have mc : Measurable cost := (measurable_fst.dist measurable_snd).pow_const 2
  have eff (z : Ω × E) : cost (left z,right z)=ε^2*‖z.2‖^2 := by
    dsimp [cost,left,right];rw [smul_add,dist_eq_norm];simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ep,mul_pow]
  have iC : Integrable cost V := (join.integrable_comp mc.aestronglyMeasurable).1 (by
    change Integrable (fun z => cost (left z,right z)) U
    simp_rw [eff];exact (noiseI 2).const_mul _)
  have cval : (∫ z, cost z ∂V)=ε^2*noisePower E 2 := by
    rw [← join.map_eq,integral_map join.measurable.aemeasurable mc.aestronglyMeasurable]
    change (∫ z, cost (left z,right z) ∂U)=_
    simp_rw [eff];dsimp only [U];rw [integral_const_mul,integral_fun_snd (fun w : E => ‖w‖^2)];simp [noisePower]
  let D := fun z : Ω × E => (2:ℝ)^300*(‖left z‖^300+‖z.2‖^300)
  have iL : Integrable (fun z => ‖left z‖^300) U := (pl.integrable_comp
    (((measurable_const.smul mf).norm.pow_const 300).aestronglyMeasurable)).2 int
  have iD : Integrable D U := (iL.add (noiseI 300)).const_mul _
  have pt (z : Ω × E) : ‖right z‖^300 ≤ D z := by
    dsimp [D,right,left];rw [smul_add]
    refine (addPowBound _ _ _).trans ?_
    gcongr
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ep]
    exact mul_le_of_le_one_left (norm_nonneg _) eu
  have iR : Integrable (fun z => ‖right z‖^300) U := iD.mono' (mr.norm.pow_const 300).aestronglyMeasurable (by
    filter_upwards with z;simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using pt z)
  have g (p : ℕ) : Measurable (fun x : E => ‖x‖^p) := measurable_id.norm.pow_const _
  refine ⟨iC,cval,(obs.integrable_comp (g 300).aestronglyMeasurable).1 iR,?_⟩
  rw [← obs.map_eq, integral_map obs.measurable.aemeasurable (g 300).aestronglyMeasurable]
  refine (integral_mono iR iD pt).trans ?_
  simp only [D,integral_const_mul,integral_add iL (noiseI 300)]
  change 2^300*((∫ z, ‖ε • f z.1‖^300 ∂P.prod (noise E))+
    ∫ z : Ω × E, ‖z.2‖^300 ∂P.prod (noise E)) ≤ _
  rw [integral_fun_fst (fun w => ‖ε • f w‖^300),integral_fun_snd (fun w : E => ‖w‖^300)]
  simpa only [measureReal_univ_eq_one,one_smul,noisePower] using mul_le_mul_of_nonneg_left
    (add_le_add_right high (noisePower E 300)) (by positivity : (0:ℝ) ≤ 2^300)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A finite block sum is rescaled back from smoothing units to its
original central-limit normalization. -/
theorem scaleGroup {A : Type*} (f : A → E) (k : ℕ) (hk : 0<k) (z : Fin k → A) :
    (k:ℝ)^(-0.10:ℝ) • total (fun w => (k:ℝ)^(-0.40:ℝ) • f w) z=groupValue f k z := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [total,groupValue,← Finset.smul_sum,smul_smul,← Real.rpow_add kp]
  rw [show (-0.10:ℝ)+(-0.40)= -(1/2) by norm_num,Real.rpow_neg kp.le,← Real.sqrt_eq_rpow]

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

private theorem iidProbability {A : Type*} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P] (k : ℕ) :
    IsProbabilityMeasure (iid P k) := inferInstance

private theorem densityOfPair {Z : Type*} [MeasurableSpace Z] (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (P+Q).withDensity (P.rnDeriv (P+Q))=P ∧ (P+Q).withDensity (Q.rnDeriv (P+Q))=Q :=
  ⟨Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (show P ≤ P+Q from fun S => by simp)),
   Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (show Q ≤ P+Q from fun S => by simp))⟩

/-- Independent group endpoints of the actual proposal words are coupled
to Gaussian endpoints of the common horizon covariance. Distances are
measured in units of sqrt(k*l); the mean square cost is per group. -/
theorem actualEndpointGrid {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ha, 2⁻¹ ≤ a → ∀ N, Splices T (tickLaw I L a ha) N →
    ∀ k l : ℕ, 1 ≤ k → k^3 ≤ l → l ≤ N →
    let ν := tickLaw I L a ha
    let P := words ν l
    let R := words ν N
    let X := centeredWord T ν G.root l
    let Y := gaussianCopy R (centeredWord T ν G.root N)
    let Q := standardNormals (Fin N → Rows I L)
    ∃ η : Measure (Cell d × Cell d), η.fst=(iid P k).map (groupValue X k) ∧ η.snd=(iid Q k).map (groupValue Y k) ∧
      (∀ u, η.snd.map (fun x => ⟪u,x⟫_ℝ)=gaussianReal 0
        ⟨∫ w, ⟪u,centeredWord T ν G.root N w⟫_ℝ^2 ∂R,integral_nonneg (fun _ => sq_nonneg _)⟩) ∧
      (∫ z, dist z.1 z.2^2 ∂η) ≤ C*(k:ℝ)^(-0.19:ℝ) ∧
      (iid η k).map (fun w i => (w i).1)=iid η.fst k ∧ (iid η k).map (fun w i => (w i).2)=iid η.snd k := by
  obtain ⟨T₀,t₀,smooth⟩ := actualSmoothedBlocks G
  obtain ⟨H,hp,peak⟩ := maximumOnWords G
  obtain ⟨A,D,ap,_,cov⟩ := wordAndHorizonGaussian G
  let H₀ := 2^300*(H+(1+H)^300)
  obtain ⟨K,kp,group⟩ := finiteGroupMoment d H₀ (by dsimp [H₀];positivity)
  let V := vectorNormalMoment d 300*(Real.sqrt A)^300
  let Hmax := max K V
  let U := 2^300*(Hmax+noisePower (Cell d) 300)
  let J := T₀/(kernelMass (Cell d))
  let B := 2*noisePower (Cell d) 2
  have hpMax : 0 ≤ Hmax := le_trans kp (le_max_left ..)
  have np (p : ℕ) : 0 ≤ noisePower (Cell d) p := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
  have jp : 0 ≤ J := div_nonneg t₀ kernelMass_pos.le
  have bp : 0 ≤ B := mul_nonneg (by norm_num) (np 2)
  have up : 0 ≤ U := mul_nonneg (by positivity) (add_nonneg hpMax (np _))
  refine ⟨3*(J+2^300*(U+U)+B),by positivity,?_⟩
  intro a ha weak N splice k l hk kl lN ν P R X Y Q
  haveI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (standardNormals (Fin N → Rows I L)))
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (words (tickLaw I L a ha) l))
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have kpos : 0 < (k:ℝ) := by linarith
  have lpos : 1 ≤ l := (pow_pos (by omega : 0<k) 3).trans_le kl
  let s := (k:ℝ)^(-0.40:ℝ)
  let ε := (k:ℝ)^(-0.10:ℝ)
  let f := total (fun z => s • X z) (n:=k)
  let g := total (fun z => s • Y z) (n:=k)
  let Pk := iid P k
  let Qk := iid Q k
  haveI : IsProbabilityMeasure Pk := inferInstanceAs (IsProbabilityMeasure (iid P k))
  haveI : IsProbabilityMeasure Qk := iidProbability Q k
  let L₁ := experiment Pk f ε
  let L₂ := experiment Qk g ε
  have ep : 0 ≤ ε := Real.rpow_nonneg kpos.le _
  have eu : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos k1 (by norm_num)
  have mf : Measurable f := measurable_of_countable _
  have my : Measurable Y := measurableCopy ..
  have mg : Measurable g := measurableTotal (measurable_const.smul my) _
  haveI : Fact (Measurable f) := ⟨mf⟩
  haveI : Fact (Measurable g) := ⟨mg⟩
  haveI : IsProbabilityMeasure L₁ := experimentProb Pk f ε
  haveI : IsProbabilityMeasure L₂ := experimentProb Qk g ε
  have mx := centeredWordMoment T ν G.root l lpos H (peak a ha weak N splice l lN G.root)
  have hX := group (Fin l → Rows I L) P X (wordMean T ν G.root l) mx k hk
  have gx (w) : ε • f w=groupValue X k w := scaleGroup X k hk w
  have gy (w) : ε • g w=groupValue Y k w := scaleGroup Y k hk w
  have mean := (cov a ha weak N splice l lpos lN).2.2
  let v (u : Cell d) : ℝ≥0 := ⟨∫ w, ⟪u,centeredWord T ν G.root N w⟫_ℝ^2 ∂R,integral_nonneg (fun _ => sq_nonneg _)⟩
  have raw (u : Cell d) : Q.map (fun z => ⟪u,Y z⟫_ℝ)=gaussianReal 0 (v u) := projectionOfCopy ..
  have normal (u : Cell d) := groupedProjection Q Y my u (v u) (raw u) k hk
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hG := gaussianVectorMoment Qk (groupValue Y k) (measurableGroup my _) b 300 (by decide) (fun i => v (b i)) A
    (fun i => normal _) (fun i => by rw [← (gaussianMoments Q _ (raw (b i))).2];simpa only [b.norm_eq_one,one_pow,mul_one] using mean (b i))
  have costs₁ := experimentCosts Pk f mf ε ep eu Hmax Integrable.of_finite (by
    simp_rw [gx];exact hX.trans (le_max_left ..))
  have costs₂ := experimentCosts Qk g mg ε ep eu Hmax (by simp_rw [gy];exact hG.1) (by
    simp_rw [gy];exact (show (∫ w, ‖groupValue Y k w‖^300 ∂Qk) ≤ V from by simpa only [V,Fintype.card_fin] using hG.2).trans (le_max_right ..))
  let Z := L₁.snd+L₂.snd
  haveI : IsFiniteMeasure Z := inferInstanceAs (IsFiniteMeasure (L₁.snd+L₂.snd))
  let ρ := L₁.snd.rnDeriv Z
  let σ := L₂.snd.rnDeriv Z
  have pρ : Z.withDensity ρ=L₁.snd := (densityOfPair L₁.snd L₂.snd).1
  have pσ : Z.withDensity σ=L₂.snd := (densityOfPair L₁.snd L₂.snd).2
  haveI : IsProbabilityMeasure (Z.withDensity ρ) := pρ ▸ inferInstance
  haveI : IsProbabilityMeasure (Z.withDensity σ) := pσ ▸ inferInstance
  have mρ := Measure.measurable_rnDeriv L₁.snd Z
  have mσ := Measure.measurable_rnDeriv L₂.snd Z
  let S := {x | σ x < ρ x}
  have ms : MeasurableSet S := measurableSet_lt mσ mρ
  have tv : Z.withDensity ρ S ≤ Z.withDensity σ S+ENNReal.ofReal (J*(k:ℝ)^(-0.20:ℝ)) := by
    rw [pρ,pσ,experimentalMass Pk f mf ε S ms,experimentalMass Qk g mg ε S ms]
    let S' := (fun x : Cell d => ε • x) ⁻¹' S
    have bb := smooth a ha weak N splice k l hk kl lN S'
    have h := (le_abs_self _).trans bb
    have cp := inv_nonneg.mpr (kernelMass_pos (E:=Cell d)).le
    change (∫ w, setTest S' (f w) ∂Pk)-(∫ w, setTest S' (g w) ∂Qk) ≤ T₀*(k:ℝ)^(-0.20:ℝ) at h
    have z := mul_le_mul_of_nonneg_left h cp
    have non : 0 ≤ (kernelMass (Cell d))⁻¹*∫ w, setTest S' (g w) ∂Qk := mul_nonneg cp (integral_nonneg (fun _ => integral_nonneg (fun _ => (Real.exp_pos _).le)))
    rw [← ENNReal.ofReal_add non (mul_nonneg jp (Real.rpow_nonneg kpos.le (-0.20:ℝ)))]
    apply ENNReal.ofReal_le_ofReal
    change (kernelMass (Cell d))⁻¹*(_ : ℝ) ≤ (kernelMass (Cell d))⁻¹*(_ : ℝ)+J*_
    change (kernelMass (Cell d))⁻¹*(∫ w, setTest S' (f w) ∂Pk) ≤ (kernelMass (Cell d))⁻¹*(∫ w, setTest S' (g w) ∂Qk)+J*(k:ℝ)^(-0.20:ℝ)
    dsimp only [J];rw [div_eq_mul_inv];linarith only [z]
  have ncost : (∫ z : Cell d × Cell d, dist z.1 z.2^2 ∂L₁)+(∫ z : Cell d × Cell d, dist z.1 z.2^2 ∂L₂) ≤ B*(k:ℝ)^(-0.19:ℝ) := by
    rw [costs₁.2.1,costs₂.2.1]
    have e2 : ε^2=(k:ℝ)^(-0.20:ℝ) := by dsimp [ε];rw [← Real.rpow_natCast _ 2,← Real.rpow_mul kpos.le];norm_num
    rw [e2];dsimp [B]
    have t := Real.rpow_le_rpow_of_exponent_le k1 (by norm_num : (-0.20:ℝ) ≤ -0.19)
    nlinarith only [mul_le_mul_of_nonneg_right t (np 2)]
  obtain ⟨η,el,er,err,grid⟩ := constructEndpointGrid Z ρ σ mρ mσ k k1 J U B jp up tv
    (pρ ▸ costs₁.2.2.1) (pσ ▸ costs₂.2.2.1) (pρ ▸ costs₁.2.2.2) (pσ ▸ costs₂.2.2.2)
    L₁ L₂ pρ.symm pσ.symm costs₁.1 costs₂.1 ncost
  have l₁ : η.fst=Pk.map (groupValue X k) := by rw [el,experimentalFirst Pk f mf];simp_rw [gx]
  have l₂ : η.snd=Qk.map (groupValue Y k) := by rw [er,experimentalFirst Qk g mg];simp_rw [gy]
  refine ⟨η,l₁,l₂,?_,err,by simpa only [el,er] using grid.1,by simpa only [el,er] using grid.2⟩
  intro u
  rw [l₂,Measure.map_map (g:=fun x : Cell d => ⟪u,x⟫_ℝ) (f:=groupValue Y k) (continuous_const.inner continuous_id).measurable (measurableGroup my k)]
  exact normal u

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms covarianceOfWords
#print axioms wordAndHorizonGaussian
#print axioms actualSmoothedBlocks
#print axioms groupedProjection
#print axioms actualEndpointGrid
end ORRW.Theorem11.Coupling
