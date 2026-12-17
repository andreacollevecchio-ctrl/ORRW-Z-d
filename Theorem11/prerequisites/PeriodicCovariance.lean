import BrownianCoupling
import PositiveCovariance

/-! # Spectral bounds for the finite-horizon periodic ORRW coupling -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

section Perturbation

variable {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L]

private def acceptAll (r : Rows I L) : Rows I L :=
  accepted (fun i => (r i).1)

omit [MeasurableSingletonClass L] in
private theorem acceptAllLaw (a : ℝ≥0∞) (ha : a ≤ 1) :
    MeasurePreserving (acceptAll (I := I) (L := L)) (tickLaw I L a ha) (tickLaw I L 1 le_rfl) := by
  have row : MeasurePreserving (Prod.fst : L × Bool → L)
      ((PMF.uniformOfFintype L).toMeasure.prod (PMF.bernoulli a ha).toMeasure)
      (PMF.uniformOfFintype L).toMeasure :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact acceptedRowLaw.comp (measurePreserving_pi _ _ (fun _ : I => row))

omit [MeasurableSingletonClass L] in
private theorem rejectionProbability (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ) (j : Fin n) (i : I) :
    (words (tickLaw I L a ha) n).real {w | (w j i).2 = false} = 1-a.toReal := by
  let ν := tickLaw I L a ha
  let μ := (PMF.uniformOfFintype L).toMeasure
  let β := (PMF.bernoulli a ha).toMeasure
  have row : MeasurePreserving (Prod.snd : L × Bool → Bool) (μ.prod β) β :=
    ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have mp := row.comp ((coordinateLaw (μ.prod β) i).comp (coordinateLaw ν j))
  have h : (words ν n) {w | (w j i).2 = false} = β {false} := by
    rw [← mp.map_eq, Measure.map_apply mp.measurable (measurableSet_singleton _)]
    rfl
  unfold Measure.real
  rw [h, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bernoulli_apply,
    Bool.cond_false, ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top, ENNReal.toReal_one]

omit [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem normEndpoint {d : ℕ} (T : Table (Cell d) I L)
    (J : ℝ) (hJ : 0 ≤ J) (edge : ∀ i l x t, T i l = some (x,t) → ‖x‖ ≤ J)
    (o : I) (n : ℕ) (w : Fin n → Rows I L) :
    ‖endpoint T o w‖ ≤ J*n := by
  simpa only [endpoint, norm_zero, zero_add, List.length_ofFn] using
    runRange T J hJ edge (0,o,∅) (List.ofFn w)

open private ORRW.Theorem11.TypeSynchronization.finiteL2 ORRW.Theorem11.TypeSynchronization.transportVariance from Theorem11

/-- Couple both actual laws by using the same labels, and accept every
proposal on the unreinforced side. Charging all rows keeps the estimate
uniform in the starting type and in the projected direction. -/
theorem fixedWordVariancePerturbation {d : ℕ} (T : Table (Cell d) I L)
    (J : ℝ) (hJ : 0 ≤ J) (edge : ∀ i l x t, T i l = some (x,t) → ‖x‖ ≤ J)
    (o : I) (n : ℕ) (hn : 0 < n) (a : ℝ≥0∞) (ha : a ≤ 1)
    (p : Cell d →+ ℝ) (contract : ∀ v, |p v| ≤ ‖v‖) :
    |rootVariance T (tickLaw I L a ha) o p n/n -
      rootVariance T (tickLaw I L 1 le_rfl) o p n/n| ≤
        (4*(J*n)^2*Real.sqrt (Fintype.card I : ℝ))*Real.sqrt (1-a.toReal) := by
  classical
  let ν := tickLaw I L a ha
  let ν₁ := tickLaw I L 1 le_rfl
  let P := words ν n
  let Q := words ν₁ n
  let force := fun (w : Fin n → Rows I L) j => acceptAll (w j)
  let X := fun (w : Fin n → Rows I L) => p (endpoint T o w)
  let Y := X ∘ force
  have mp : MeasurePreserving force P Q :=
    measurePreserving_pi _ _ (fun _ => acceptAllLaw a ha)
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (words ν n))
  have same : variance Y P = variance X Q := by
    apply ORRW.Theorem11.TypeSynchronization.transportVariance
    intro f
    have h := integral_map (μ := P) mp.measurable.aemeasurable
      (f := f ∘ X) (measurable_of_countable _).aestronglyMeasurable
    rw [mp.map_eq] at h
    exact h.symm
  let coin := fun j : Fin n => ⋃ i : I, {w : Fin n → Rows I L | (w j i).2 = false}
  let b := 1-(Fintype.card I : ℝ)*(1-a.toReal)
  have a1 : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have b1 : b ≤ 1 := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr a1))
  have mass (j : Fin n) : P.real (coin j) ≤ 1-b := by
    refine (measureReal_iUnion_fintype_le (μ := P) _).trans ?_
    simp_rw [show ∀ i : I, P.real {w | (w j i).2 = false} = 1-a.toReal from
      rejectionProbability a ha n j]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, b]
    linarith
  have agree (w : Fin n → Rows I L) (hw : ∀ j, w ∉ coin j) : X w = Y w := by
    have h : force w = w := by
      funext j i
      apply Prod.ext (show (force w j i).1 = (w j i).1 from rfl)
      change true = (w j i).2
      cases he : (w j i).2 with
      | false => exact False.elim (hw j (mem_iUnion_of_mem i he))
      | true => rfl
    change X w = X (force w)
    rw [h]
  have range (w : Fin n → Rows I L) : |X w| ≤ J*n :=
    (contract _).trans (normEndpoint T J hJ edge o n w)
  have diff (w : Fin n → Rows I L) : |X w-Y w| ≤ 2*J*n := by
    change |X w-X (force w)| ≤ _
    exact (abs_sub ..).trans (by linarith only [range w, range (force w)])
  have sd := finiteWindowPerturbation (μ := P) n hn J b hJ b1 X Y
    (ORRW.Theorem11.TypeSynchronization.finiteL2 P X) (ORRW.Theorem11.TypeSynchronization.finiteL2 P Y)
    coin (fun _ => (Set.to_countable _).measurableSet) mass agree diff
  rw [same] at sd
  have beq : 1-b = (Fintype.card I : ℝ)*(1-a.toReal) := by dsimp [b]; ring
  rw [beq, Real.sqrt_mul (Nat.cast_nonneg _)] at sd
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have cap (θ : ℝ≥0∞) (hθ : θ ≤ 1) :
      Real.sqrt (rootVariance T (tickLaw I L θ hθ) o p n/n) ≤ J*n := by
    have r := rootVarianceRange T (tickLaw I L θ hθ) o p contract J hJ edge n
    refine (Real.sqrt_le_sqrt ((div_le_self (variance_nonneg _ _) (by exact_mod_cast hn)).trans r)).trans_eq ?_
    exact Real.sqrt_sq (by positivity)
  let U := rootVariance T ν o p n/n
  let V := rootVariance T ν₁ o p n/n
  change |Real.sqrt U-Real.sqrt V| ≤ _ at sd
  change |U-V| ≤ _
  have hu : 0 ≤ U := div_nonneg (variance_nonneg _ _) pn.le
  have hv : 0 ≤ V := div_nonneg (variance_nonneg _ _) pn.le
  rw [← Real.sq_sqrt hu, ← Real.sq_sqrt hv, sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have caps : Real.sqrt U+Real.sqrt V ≤ 2*J*n := by
    linarith only [cap a ha, cap 1 le_rfl]
  rw [mul_comm (Real.sqrt U+Real.sqrt V)]
  refine (mul_le_mul sd caps (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)).trans_eq ?_
  ring

end Perturbation

end ORRW.Theorem11.Coupling

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

noncomputable def matrixForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Cell d) : ℝ :=
  dotProduct (fun j => u j) (A.mulVec (fun j => u j))

theorem matrixForm_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Cell d) :
    matrixForm A u = ∑ j, ∑ k, u j * u k * A j k := by
  simp only [matrixForm, Matrix.mulVec, dotProduct, Finset.mul_sum]
  congr 1
  ext j
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem matrixForm_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u : Cell d) :
    matrixForm A (c • u) = c^2 * matrixForm A u := by
  simp only [matrixForm_sum, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  ext j
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem matrixForm_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (u : Cell d) :
    matrixForm (A-B) u = matrixForm A u - matrixForm B u := by
  simp only [matrixForm_sum, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem formPolarization {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (sym : A.IsHermitian) (j k : Fin d) :
    2*A j k = matrixForm A (EuclideanSpace.single j 1 + EuclideanSpace.single k 1) -
      matrixForm A (EuclideanSpace.single j 1) - matrixForm A (EuclideanSpace.single k 1) := by
  have symjk : A k j = A j k := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun sym.eq j) k
  have e (i : Fin d) : (fun l => (EuclideanSpace.single i (1:ℝ)) l) = Pi.single i 1 := rfl
  simp only [matrixForm, PiLp.add_apply, ← Pi.add_def, e,
    Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single_one, single_dotProduct,
    Matrix.transpose_apply, one_mul, symjk]
  ring

/-- The covariance of the centred displacement divided by the tick count.
Its quadratic form is the very integrand used for the Brownian comparator. -/
noncomputable def horizonMatrix {d : ℕ} {I L : Type*} [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (ν : Measure (Rows I L)) (o : I) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => ∫ w, centeredWord T ν o n w j * centeredWord T ν o n w k ∂words ν n

theorem horizonMatrix_hermitian {d : ℕ} {I L : Type*} [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (ν : Measure (Rows I L)) (o : I) (n : ℕ) :
    (horizonMatrix T ν o n).IsHermitian := by
  ext j k
  simp [horizonMatrix, Matrix.conjTranspose_apply, mul_comm]

theorem horizonMatrix_form {d : ℕ} {I L : Type*} [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (o : I) (n : ℕ) (u : Cell d) :
    matrixForm (horizonMatrix T ν o n) u = (horizonForm T ν o n u : ℝ) := by
  let X := centeredWord T ν o n
  rw [matrixForm_sum]
  change (∑ j, ∑ k, u j * u k * ∫ w, X w j * X w k ∂words ν n) = ∫ w, ⟪u,X w⟫_ℝ^2 ∂words ν n
  let f (j k : Fin d) (w : Fin n → Rows I L) := u j * u k * (X w j * X w k)
  simp_rw [← integral_const_mul]
  change (∑ j, ∑ k, ∫ w, f j k w ∂words ν n) = _
  have hs : (∫ w, (∑ j, ∑ k, f j k w) ∂words ν n) = ∑ j, ∑ k, ∫ w, f j k w ∂words ν n := by
    rw [integral_finset_sum Finset.univ (fun _ _ => Integrable.of_finite)]
    apply Finset.sum_congr rfl
    intro j _
    exact integral_finset_sum Finset.univ (fun _ _ => Integrable.of_finite)
  rw [← hs]
  apply integral_congr_ae
  filter_upwards with w
  simp only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.equiv_pi_apply, star_trivial, dotProduct, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  ext j
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem horizonMatrix_variance {d : ℕ} {I L : Type*} [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (o : I) (n : ℕ) (u : Cell d) :
    matrixForm (horizonMatrix T ν o n) u = rootVariance T ν o (directionalProjection u) n / n := by
  exact (horizonMatrix_form T ν o n u).trans (wordSecond T ν o n u)

theorem coordinate_le_norm {d : ℕ} (u : Cell d) (j : Fin d) : |u j| ≤ ‖u‖ := by
  simpa [EuclideanSpace.inner_single_left] using
    (abs_real_inner_le_norm (EuclideanSpace.single j (1 : ℝ)) u)

/-- The convergence of the finitely many basis and pair-sum variances gives
a single error constant on the whole unit sphere. -/
theorem uniformQuadraticRate {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (sa : ∀ n, (A n).IsHermitian) (sb : B.IsHermitian)
    (rate : ∀ u, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |matrixForm (A n) u - matrixForm B u| ≤ C / Real.sqrt n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ u : Cell d,
      |matrixForm (A n) u - matrixForm B u| ≤ (C / Real.sqrt n) * ‖u‖^2 := by
  classical
  choose K k0 kbd using rate
  let e := fun j : Fin d => EuclideanSpace.single j (1 : ℝ)
  let M (j k : Fin d) := K (e j+e k)+K (e j)+K (e k)
  let H := ∑ j, ∑ k, M j k
  have m0 j k : 0 ≤ M j k := add_nonneg (add_nonneg (k0 _) (k0 _)) (k0 _)
  have h0 : 0 ≤ H := Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => m0 j k))
  have mh j k : M j k ≤ H := by
    refine (Finset.single_le_sum (s := Finset.univ) (f := M j) (fun l _ => m0 j l) (Finset.mem_univ k)).trans ?_
    exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun l _ => m0 i l)) (Finset.mem_univ j)
  refine ⟨(d:ℝ)^2*H, by positivity, ?_⟩
  intro n hn u
  have np : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  let Δ := A n-B
  have sh : Δ.IsHermitian := (sa n).sub sb
  have entries (j k : Fin d) : |Δ j k| ≤ H/Real.sqrt n := by
    have x := kbd (e j+e k) n hn
    have y := kbd (e j) n hn
    have z := kbd (e k) n hn
    simp only [← matrixForm_sub] at x y z
    have p : 2*Δ j k = matrixForm Δ (e j+e k) - matrixForm Δ (e j) - matrixForm Δ (e k) :=
      formPolarization sh j k
    have t := (abs_sub (matrixForm Δ (e j+e k) - matrixForm Δ (e j)) (matrixForm Δ (e k))).trans
      (add_le_add_right (abs_sub ..) _)
    rw [← p, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at t
    have q := div_le_div_of_nonneg_right (mh j k) np.le
    simp only [M, add_div] at q
    nlinarith only [t, x, y, z, q, abs_nonneg (Δ j k)]
  rw [← matrixForm_sub, matrixForm_sum]
  have term (j k : Fin d) : |u j*u k*Δ j k| ≤ (H/Real.sqrt n)*‖u‖^2 := by
    rw [abs_mul, abs_mul, pow_two]
    have b := mul_le_mul (coordinate_le_norm u j) (coordinate_le_norm u k) (abs_nonneg _) (norm_nonneg _)
    have h := mul_le_mul b (entries j k) (abs_nonneg _) (by positivity : 0 ≤ ‖u‖*‖u‖)
    simpa only [mul_comm (H/Real.sqrt n)] using h
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ j : Fin d, ∑ k : Fin d, (H/Real.sqrt n)*‖u‖^2 := Finset.sum_le_sum
      (fun j _ => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun k _ => term j k)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end ORRW.Theorem11.Coupling

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

/-- Extend a bound on unit vectors to a homogeneous quadratic bound. -/
theorem absMatrixForm_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (bound : ∀ u, ‖u‖ = 1 → |matrixForm A u| ≤ ε) :
    ∀ u, |matrixForm A u| ≤ ε * ‖u‖^2 := by
  intro u
  by_cases hz : u = 0
  · simp [hz, matrixForm_sum]
  let v := ‖u‖⁻¹ • u
  have p : 0 < ‖u‖ := norm_pos_iff.mpr hz
  have nv : ‖v‖ = 1 := by
    rw [show v=‖u‖⁻¹ • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr p.le), inv_mul_cancel₀ p.ne']
  have ev : u = ‖u‖ • v := by
    simp [v, smul_smul, mul_inv_cancel₀ p.ne']
  calc
    |matrixForm A u| = ‖u‖^2 * |matrixForm A v| := by
      conv_lhs => rw [ev]
      rw [matrixForm_smul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ _ := by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left (bound v nv) (sq_nonneg _)

/-- Use a single fixed length to identify the common-horizon covariance.
The reinforcement threshold and the length are chosen before the horizon. -/
theorem horizonQuadraticStability {d : ℕ} {I L F : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (B : Matrix (Fin d) (Fin d) ℝ)
    (C : ℝ) (lim : ∀ n : ℕ, 1 ≤ n → ∀ u : Cell d,
      |matrixForm (horizonMatrix T (tickLaw I L 1 le_rfl) G.root n) u - matrixForm B u| ≤
        (C/Real.sqrt n)*‖u‖^2) (ε : ℝ) (hp : 0 < ε) :
    ∃ (a₀ : ℝ≥0∞) (N₀ : ℕ), 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ 1 ≤ N₀ ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a → ∀ N ≥ N₀, Splices T (tickLaw I L a ha) N →
      ∀ u : Cell d, |matrixForm (horizonMatrix T (tickLaw I L a ha) G.root N) u - matrixForm B u| ≤ ε*‖u‖^2 := by
  obtain ⟨_, H, _, _, compare⟩ := covarianceOfWords G
  have t (p : ℝ) (pos : 0<p) (A : ℝ) :
      Tendsto (fun n : ℕ => A*(n:ℝ)^(-p)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop pos).comp tendsto_natCast_atTop_atTop).const_mul A
  have e := (t 0.44 (by norm_num) H).eventually (gt_mem_nhds (show 0<ε/3 by positivity))
  have f := (t (1/2) (by norm_num) C).eventually (gt_mem_nhds (show 0<ε/3 by positivity))
  obtain ⟨l, hl, he, hf⟩ := (eventually_ge_atTop (1:ℕ)).and (e.and f) |>.exists
  have eqn : C/Real.sqrt (l:ℝ) = C*(l:ℝ)^(-(1/2:ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  have hc : C/Real.sqrt (l:ℝ) ≤ ε/3 := by rw [eqn]; exact hf.le
  let D := 4*(G.step*l)^2*Real.sqrt (Fintype.card I : ℝ)
  have dn : 0 ≤ D := by dsimp [D]; positivity
  let r := min (1/2:ℝ) (ε/(3*(D+1)))
  have rp : 0<r := by dsimp [r]; exact lt_min (by norm_num) (by positivity)
  have rhalf : r ≤ 1/2 := min_le_left .. 
  have rpos : 0≤1-r^2 := by nlinarith only [sq_nonneg r, mul_nonneg rp.le (sub_nonneg.mpr rhalf),
    mul_le_mul_of_nonneg_right rhalf (by norm_num : (0:ℝ) ≤ 1/2)]
  have budget : D*r ≤ ε/3 := by
    have h : r ≤ ε/(3*(D+1)) := min_le_right ..
    have z := (le_div_iff₀ (by positivity : (0:ℝ)<3*(D+1))).1 h
    nlinarith only [z,rp.le]
  let a₀ := ENNReal.ofReal (1-r^2)
  have a₀strict : a₀ < 1 := by
    calc
      a₀ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by
        nlinarith [sq_pos_of_pos rp])
      _ = 1 := ENNReal.ofReal_one
  have a₀half : (2:ℝ≥0∞)⁻¹ ≤ a₀ := by
    have w : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    rw [w]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr rhalf),
      mul_le_mul_of_nonneg_right rhalf (by norm_num : (0:ℝ) ≤ 1/2)]
  refine ⟨a₀, l, a₀half, a₀strict, hl, ?_⟩
  intro a ha aa N hN splice
  let ν := tickLaw I L a ha
  let Q := horizonMatrix T ν G.root N
  let A := horizonMatrix T ν G.root l
  let A₁ := horizonMatrix T (tickLaw I L 1 le_rfl) G.root l
  have aReal : 1-r^2 ≤ a.toReal := by
    have h := ENNReal.toReal_mono (ne_of_lt (ha.trans_lt ENNReal.one_lt_top)) aa
    rwa [ENNReal.toReal_ofReal rpos] at h
  have close : Real.sqrt (1-a.toReal) ≤ r := by
    rw [Real.sqrt_le_left rp.le]
    linarith
  intro u
  rw [← matrixForm_sub]
  apply absMatrixForm_le (Q-B) ε _ u
  intro v unit
  have contraction (x : Cell d) : |directionalProjection v x| ≤ ‖x‖ := by
    change |⟪v,x⟫_ℝ| ≤ ‖x‖
    simpa only [unit, one_mul] using abs_real_inner_le_norm v x
  have sp := (compare a ha (a₀half.trans aa) N splice (directionalProjection v) contraction).2 l hl hN
  have p : |matrixForm Q v - matrixForm A v| ≤ ε/3 := by
    rw [horizonMatrix_variance, horizonMatrix_variance, abs_sub_comm]
    exact sp.trans he.le
  have q : |matrixForm A v - matrixForm A₁ v| ≤ ε/3 := by
    rw [horizonMatrix_variance, horizonMatrix_variance]
    exact (fixedWordVariancePerturbation T G.step G.step_nonneg G.edge G.root l (by omega) a ha
      (directionalProjection v) contraction).trans ((mul_le_mul_of_nonneg_left close dn).trans budget)
  have w : |matrixForm A₁ v - matrixForm B v| ≤ ε/3 := by
    simpa only [unit, one_pow, mul_one] using (lim l hl v).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  rw [matrixForm_sub]
  rw [show matrixForm Q v - matrixForm B v =
    (matrixForm Q v-matrixForm A v)+(matrixForm A v-matrixForm A₁ v)+(matrixForm A₁ v-matrixForm B v) by ring]
  linarith only [p, q, w, abs_add_le (matrixForm Q v-matrixForm A v) (matrixForm A v-matrixForm A₁ v),
    abs_add_le ((matrixForm Q v-matrixForm A v)+(matrixForm A v-matrixForm A₁ v)) (matrixForm A₁ v-matrixForm B v)]

end ORRW.Theorem11.Coupling

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

theorem matrixForm_one {d : ℕ} (u : Cell d) :
    matrixForm (1 : Matrix (Fin d) (Fin d) ℝ) u = ‖u‖^2 := by
  simpa only [matrixForm, Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
    real_inner_self_eq_norm_sq u

/-- The coordinate map is the inverse of the positive semidefinite square
root. Congruence by this symmetric matrix sends the covariance to the identity. -/
theorem whiteningMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (pos : A.PosDef) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, W = pos.posSemidef.sqrt⁻¹ ∧
      IsUnit W.det ∧ W.IsHermitian ∧ W*A*W = 1 := by
  let S := pos.posSemidef.sqrt
  have hs : S*S=A := pos.posSemidef.sqrt_mul_self
  have ds : IsUnit S.det := by
    have h : IsUnit ((S*S).det) := by rw [hs]; exact Matrix.isUnit_iff_isUnit_det _ |>.mp pos.isUnit
    rw [Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  refine ⟨S⁻¹, rfl, Matrix.isUnit_nonsing_inv_det_iff.mpr ds, pos.posSemidef.posSemidef_sqrt.1.inv, ?_⟩
  rw [← hs, ← mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul _ ds, one_mul, Matrix.mul_nonsing_inv _ ds]

theorem formAfterWhitening {d : ℕ} (A W : Matrix (Fin d) (Fin d) ℝ) (sym : W.IsHermitian)
    (white : W*A*W=1) (u : Cell d) :
    matrixForm A (Matrix.toEuclideanLin W u) = ‖u‖^2 := by
  rw [← matrixForm_one]
  let x := fun j => u j
  change dotProduct (W.mulVec x) (A.mulVec (W.mulVec x)) = dotProduct x ((1 : Matrix _ _ ℝ).mulVec x)
  have hh : Wᵀ = W := (Matrix.conjTranspose_eq_transpose_of_trivial W).symm.trans sym.eq
  have ident : (W*A*W).mulVec x = W.mulVec (A.mulVec (W.mulVec x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [← white, ident, Matrix.dotProduct_mulVec x W, ← Matrix.mulVec_transpose, hh]

theorem whiteningProjection {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (sym : W.IsHermitian)
    (u x : Cell d) :
    directionalProjection u (Matrix.toEuclideanLin W x) =
      directionalProjection (Matrix.toEuclideanLin W u) x := by
  change ⟪u, Matrix.toEuclideanLin W x⟫_ℝ = ⟪Matrix.toEuclideanLin W u, x⟫_ℝ
  have hh : Wᵀ = W := (Matrix.conjTranspose_eq_transpose_of_trivial W).symm.trans sym.eq
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.piLp_equiv_toEuclideanLin_apply]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hh, dotProduct_comm]

/-- Express each labelled displacement in the new cell coordinates. The
labels, unused labels and destination types are retained. -/
noncomputable def changeCoordinates {d : ℕ} {I L : Type*} (W : Matrix (Fin d) (Fin d) ℝ)
    (T : Table (Cell d) I L) : Table (Cell d) I L :=
  fun i l => (T i l).map (fun p => (Matrix.toEuclideanLin W p.1, p.2))

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

private theorem matrixCellComp {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (v : Cell d) :
    Matrix.toEuclideanLin (A*B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  simp only [Matrix.toEuclideanLin_apply, Equiv.apply_symm_apply, Matrix.mulVec_mulVec]

private theorem matrixCellOne {d : ℕ} (v : Cell d) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  simp only [Matrix.toEuclideanLin_apply, Matrix.one_mulVec, Equiv.symm_apply_apply]

noncomputable def matrixCellEquiv {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (invertible : IsUnit W.det) : Cell d ≃L[ℝ] Cell d :=
  ({ __ := Matrix.toEuclideanLin W
     invFun := Matrix.toEuclideanLin W⁻¹
     left_inv := fun x => by
       change Matrix.toEuclideanLin W⁻¹ (Matrix.toEuclideanLin W x) = x
       rw [← matrixCellComp, Matrix.nonsing_inv_mul _ invertible, matrixCellOne]
     right_inv := fun x => by
       change Matrix.toEuclideanLin W (Matrix.toEuclideanLin W⁻¹ x) = x
       rw [← matrixCellComp, Matrix.mul_nonsing_inv _ invertible, matrixCellOne] } :
      Cell d ≃ₗ[ℝ] Cell d).toContinuousLinearEquiv

private noncomputable def symmetryInNewCoordinates {d : ℕ} {I L : Type*}
    {T : Table (Cell d) I L} (W : Matrix (Fin d) (Fin d) ℝ) (invertible : IsUnit W.det)
    (g : TableSymmetry T) : TableSymmetry (changeCoordinates W T) where
  A := let e := matrixCellEquiv W invertible; e.symm.trans (g.A.trans e)
  b := fun i => Matrix.toEuclideanLin W (g.b i)
  φ := g.φ
  ρ := g.ρ
  table := by
    intro i l
    have se (v : Cell d) : (matrixCellEquiv W invertible).symm (Matrix.toEuclideanLin W v) = v :=
      (matrixCellEquiv W invertible).symm_apply_apply v
    simp only [changeCoordinates, g.table]
    cases h : T i l with
    | none => rfl
    | some z =>
      change some (Matrix.toEuclideanLin W (g.A z.1+g.b z.2-g.b i), g.φ z.2) =
        some ((matrixCellEquiv W invertible)
          (g.A ((matrixCellEquiv W invertible).symm (Matrix.toEuclideanLin W z.1))) +
          Matrix.toEuclideanLin W (g.b z.2) - Matrix.toEuclideanLin W (g.b i), g.φ z.2)
      rw [se, map_sub, map_add]
      rfl

/-- Changing cell coordinates preserves the graph data used in the splice
and Gaussian comparison. The step bound is multiplied by the norm of
the linear change of coordinates. -/
noncomputable def geometryInNewCoordinates {d : ℕ} {I L F : Type*}
    {T : Table (Cell d) I L} (G : Geometry F T) (W : Matrix (Fin d) (Fin d) ℝ)
    (invertible : IsUnit W.det) : Geometry F (changeCoordinates W T) where
  root := G.root
  parent := G.parent
  label := G.label
  height := G.height
  fixes := G.fixes
  reaches := G.reaches
  hold := by simp [changeCoordinates, G.hold]
  parentEdge := by
    intro i hi
    obtain ⟨x,hx⟩ := G.parentEdge i hi
    exact ⟨Matrix.toEuclideanLin W x, by simp [changeCoordinates, hx]⟩
  symmetry := fun f => symmetryInNewCoordinates W invertible (G.symmetry f)
  fixed := by
    intro u hu
    let e := matrixCellEquiv W invertible
    have q (f : F) : (G.symmetry f).A (e.symm u) = e.symm u := by
      apply e.injective
      exact (hu f).trans (e.apply_symm_apply u).symm
    exact e.symm.injective ((G.fixed (e.symm u) q).trans (map_zero e.symm).symm)
  step := ‖(matrixCellEquiv W invertible : Cell d →L[ℝ] Cell d)‖*G.step
  step_nonneg := mul_nonneg (norm_nonneg _) G.step_nonneg
  edge := by
    intro i l x t ht
    cases h : T i l with
    | none => simp [changeCoordinates, h] at ht
    | some y =>
      have eq : (Matrix.toEuclideanLin W y.1,y.2) = (x,t) := by simpa [changeCoordinates, h] using ht
      have ex : Matrix.toEuclideanLin W y.1 = x := congrArg Prod.fst eq
      rw [← ex]
      let e : Cell d →L[ℝ] Cell d := matrixCellEquiv W invertible
      exact (e.le_opNorm y.1).trans (mul_le_mul_of_nonneg_left (G.edge i l y.1 y.2 h) (norm_nonneg _))


private noncomputable def vertexCoordinates {d : ℕ} {I : Type*} (W : Matrix (Fin d) (Fin d) ℝ)
    (x : Cell d × I) : Cell d × I := (Matrix.toEuclideanLin W x.1, x.2)

private noncomputable def stateCoordinates {d : ℕ} {I : Type*} (W : Matrix (Fin d) (Fin d) ℝ)
    (s : Cell d × I × Marks (Cell d) I) : Cell d × I × Marks (Cell d) I := by
  classical
  exact (Matrix.toEuclideanLin W s.1, s.2.1, s.2.2.image (Sym2.map (vertexCoordinates W)))

set_option maxHeartbeats 1200000 in
private theorem tickInNewCoordinates {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (W : Matrix (Fin d) (Fin d) ℝ) (invertible : IsUnit W.det)
    (r : Rows I L) (s : Cell d × I × Marks (Cell d) I) :
    tick (changeCoordinates W T) r (stateCoordinates W s) = stateCoordinates W (tick T r s) := by
  classical
  obtain ⟨x,i,M⟩ := s
  let f := vertexCoordinates (I:=I) W
  have fi : Function.Injective f := by
    intro p q h
    refine Prod.ext ((matrixCellEquiv W invertible).injective (congrArg Prod.fst h)) ?_
    have he := congrArg Prod.snd h
    exact he
  cases tab : T i (r i).1 with
  | none => simp [stateCoordinates, tick, localTick, changeCoordinates, tab]
  | some p =>
    obtain ⟨v,j⟩ := p
    let v' := Matrix.toEuclideanLin W v
    have tab' : changeCoordinates W T i (r i).1 = some (v',j) := by
      unfold changeCoordinates
      rw [tab]
      rfl
    let e : Sym2 (Cell d × I) := s((0,i),(v,j))
    let e' : Sym2 (Cell d × I) := s((0,i),(v',j))
    have em : Sym2.map f e = e' := by simp [f, e, e', vertexCoordinates, v']
    have mem : e' ∈ M.image (Sym2.map f) ↔ e ∈ M := by
      rw [← em, Finset.mem_image]
      exact ⟨fun ⟨p,hp,equal⟩ => (Sym2.map.injective fi equal) ▸ hp, fun h => ⟨e,h,rfl⟩⟩
    let shift (v : Cell d) (p : Cell d × I) : Cell d × I := (p.1-v,p.2)
    have commute : Sym2.map (shift v') ∘ Sym2.map f = Sym2.map f ∘ Sym2.map (shift v) := by
      funext z
      simp only [Function.comp_apply, Sym2.map_map]
      congr 1
      funext p
      simp [shift, f, vertexCoordinates, v']
    have marks : (insert e' (M.image (Sym2.map f))).image (Sym2.map (shift v')) =
        ((insert e M).image (Sym2.map (shift v))).image (Sym2.map f) := by
      rw [← em, ← Finset.image_insert, Finset.image_image, Finset.image_image]
      exact congrArg (fun k => (insert e M).image k) commute
    by_cases pass : e ∈ M ∨ (r i).2 = true
    · have pass' : e' ∈ M.image (Sym2.map f) ∨ (r i).2 = true := pass.imp mem.mpr id
      simp only [e, e', f, v', shift] at pass pass' marks
      simp only [stateCoordinates, tick, localTick, tab, tab']
      simp only [if_pos pass, if_pos pass', v', map_add]
      refine Prod.ext rfl (Prod.ext rfl (Finset.ext fun z => ?_))
      dsimp only [Prod.snd]
      have hmem := Iff.of_eq (congrArg (fun M' : Marks (Cell d) I => z ∈ M') marks)
      simp only [Finset.mem_image, Finset.mem_insert] at hmem ⊢
      exact hmem
    · have pass' : ¬ (e' ∈ M.image (Sym2.map f) ∨ (r i).2 = true) := fun h => pass (h.imp mem.mp id)
      simp only [e, e', f, v'] at pass pass'
      simp only [stateCoordinates, tick, localTick, tab, tab']
      simp only [if_neg pass, if_neg pass', v', add_zero]

private theorem runInNewCoordinates {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (W : Matrix (Fin d) (Fin d) ℝ) (invertible : IsUnit W.det)
    (w : List (Rows I L)) (s : Cell d × I × Marks (Cell d) I) :
    run (changeCoordinates W T) (stateCoordinates W s) w = stateCoordinates W (run T s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [run, List.foldl_cons]
    rw [tickInNewCoordinates T W invertible]
    exact ih _

/-- The actual marked proposal walk is transported by the coordinate change
at every reinforcement parameter. This identifies its finite-horizon variance
in the original and normalized coordinates. -/
theorem varianceInNewCoordinates {d : ℕ} {I L : Type*} [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (W : Matrix (Fin d) (Fin d) ℝ) (invertible : IsUnit W.det) (sym : W.IsHermitian)
    (ν : Measure (Rows I L)) (i : I) (n : ℕ) (u : Cell d) :
    rootVariance (changeCoordinates W T) ν i (directionalProjection u) n =
      rootVariance T ν i (directionalProjection (Matrix.toEuclideanLin W u)) n := by
  unfold rootVariance
  congr 1
  funext w
  have r := runInNewCoordinates T W invertible (List.ofFn w) (0,i,∅)
  have zero : stateCoordinates W (0,i,∅) = (0,i,∅) := by simp [stateCoordinates]
  rw [zero] at r
  rw [r]
  exact whiteningProjection W sym u _

end ORRW.Theorem11.Coupling

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

universe uPath

/-- The exact common-horizon covariance of the ORRW proposal walk is
between (0.9I) and (1.1I) after normalization. In the original
coordinates the same comparison is relative to the unreinforced limit. -/
theorem periodicHorizonSpectrum {d : ℕ} {I L F : Type*}
    [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (connected : LatticeConnected T)
    (rev : I × L ≃ I × L) (rt : ∀ p : I × L, (rev p).1=(move T p.1 p.2).2)
    (rd : ∀ p : I × L, (move T (rev p).1 (rev p).2).1 = -(move T p.1 p.2).1) :
    ∃ (Γ : Matrix (Fin d) (Fin d) ℝ) (pos : Γ.PosDef) (W : Matrix (Fin d) (Fin d) ℝ)
      (_invertible : IsUnit W.det) (a₀ : ℝ≥0∞) (N₀ : ℕ),
      W = pos.posSemidef.sqrt⁻¹ ∧ W.IsHermitian ∧ W*Γ*W=1 ∧
      2⁻¹ ≤ a₀ ∧ a₀<1 ∧ 1≤N₀ ∧
      let S := changeCoordinates W T
      ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a → ∀ N≥N₀, Splices S (tickLaw I L a ha) N →
      let ν := tickLaw I L a ha
      (∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤ (horizonForm S ν G.root N u : ℝ) ∧
        (horizonForm S ν G.root N u : ℝ) ≤ (1.1:ℝ)*‖u‖^2) ∧
      ∀ u : Cell d, (0.9:ℝ)*matrixForm Γ u ≤ (horizonForm T ν G.root N u : ℝ) ∧
        (horizonForm T ν G.root N u : ℝ) ≤ (1.1:ℝ)*matrixForm Γ u := by
  letI : Nonempty I := ⟨G.root⟩
  have pe (i : I) : ∃ l, (move T i l).2=G.parent i := by
    by_cases hi : i=G.root
    · subst i
      exact ⟨G.label G.root, by simp [move, G.hold, G.fixes]⟩
    · obtain ⟨v,hv⟩ := G.parentEdge i hi
      exact ⟨G.label i, by simp [move, hv]⟩
  obtain ⟨Γ, pos, rate⟩ := unreinforcedPositiveCovariance T connected rev rt rd G.root G.parent G.height pe G.reaches
  obtain ⟨W, root, inv, sym, white⟩ := whiteningMatrix Γ pos
  let S := changeCoordinates W T
  let Gw := geometryInNewCoordinates G W inv
  let ν₁ := tickLaw I L 1 le_rfl
  have convergence (u : Cell d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |matrixForm (horizonMatrix S ν₁ G.root n) u - matrixForm 1 u| ≤ C/Real.sqrt n := by
    obtain ⟨C, cp, cu⟩ := rate (Matrix.toEuclideanLin W u)
    refine ⟨C, cp, ?_⟩
    intro n hn
    rw [horizonMatrix_variance, varianceInNewCoordinates T W inv sym,
      matrixForm_one, ← formAfterWhitening Γ W sym white]
    exact cu n hn G.root ∅
  have herm : (1 : Matrix (Fin d) (Fin d) ℝ).IsHermitian := by simp [Matrix.IsHermitian]
  obtain ⟨C, _, uniform⟩ := uniformQuadraticRate _ 1 (fun n => horizonMatrix_hermitian S ν₁ G.root n) herm convergence
  obtain ⟨a₀, N₀, ahalf, alt, Npos, estimate⟩ :=
    horizonQuadraticStability Gw 1 C uniform (1/10) (by norm_num)
  refine ⟨Γ,pos,W,inv,a₀,N₀,root,sym,white,ahalf,alt,Npos,?_⟩
  intro _ a ha aa N hn splice ν
  have window (u : Cell d) : (0.9:ℝ)*‖u‖^2 ≤ (horizonForm S ν G.root N u : ℝ) ∧
      (horizonForm S ν G.root N u : ℝ) ≤ (1.1:ℝ)*‖u‖^2 := by
    have h := estimate a ha aa N hn splice u
    change |matrixForm (horizonMatrix S ν G.root N) u - matrixForm 1 u| ≤ _ at h
    rw [horizonMatrix_form, matrixForm_one] at h
    obtain ⟨hl,hu⟩ := abs_le.mp h
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  refine ⟨window,?_⟩
  intro u
  let E := matrixCellEquiv W inv
  let v := E.symm u
  have ev : Matrix.toEuclideanLin W v=u := E.apply_symm_apply u
  have eqn : (horizonForm S ν G.root N v:ℝ) = (horizonForm T ν G.root N u:ℝ) := by
    rw [← horizonMatrix_form, ← horizonMatrix_form, horizonMatrix_variance, horizonMatrix_variance,
      varianceInNewCoordinates T W inv sym, ev]
  have norm : matrixForm Γ u = ‖v‖^2 := by
    rw [← ev, formAfterWhitening Γ W sym white]
  rw [norm, ← eqn]
  exact window v

#print axioms periodicHorizonSpectrum
end ORRW.Theorem11.Coupling
