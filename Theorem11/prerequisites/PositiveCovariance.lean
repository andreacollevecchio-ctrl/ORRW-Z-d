import ProposalBlocks
import Mathlib.LinearAlgebra.Matrix.PosDef

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum

/-- The real cell coordinate of a vertex in the manuscript's integer lattice. -/
noncomputable def latticePoint {d : ℕ} (x : Fin d → ℤ) : Cell d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j => (x j : ℝ))

@[simp] theorem latticePoint_zero (d : ℕ) : latticePoint (0 : Fin d → ℤ) = 0 := by
  ext j
  simp [latticePoint]

@[simp] theorem latticePoint_single {d : ℕ} (j : Fin d) :
    latticePoint (Pi.single j (1 : ℤ)) = EuclideanSpace.single j 1 := by
  ext k
  simp only [latticePoint, WithLp.equiv_symm_pi_apply, EuclideanSpace.single_apply, Pi.single_apply]
  split <;> simp_all

/-- A genuine labelled edge of the lifted graph. At a different cell the
same label produces the same displacement and destination type. -/
def latticeAdj {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (x y : (Fin d → ℤ) × I) : Prop :=
  ∃ l, T x.2 l = some (latticePoint y.1 - latticePoint x.1, y.2)

abbrev LatticeConnected {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) : Prop :=
  ∀ x y, Relation.ReflTransGen (latticeAdj T) x y

noncomputable def directionalProjection {d : ℕ} (u : Cell d) : Cell d →+ ℝ :=
  (innerSL ℝ u).toLinearMap.toAddMonoidHom

/-- A path in the lifted graph gives a finite word of proposal labels with
the correct projected displacement and terminal type. The initial coordinate
is kept in the induction so translations telescope. -/
theorem labelWordOfPath {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (p : Cell d →+ ℝ) {x y : (Fin d → ℤ) × I}
    (path : Relation.ReflTransGen (latticeAdj T) x y) :
    ∃ (n : ℕ) (w : Fin n → L),
      labelEndpoint (fun i l => (move T i l).2) (fun i l => p (move T i l).1) n w
        (p (latticePoint x.1)) x.2 = (p (latticePoint y.1), y.2) := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨0, Fin.elim0, rfl⟩
  | @head x z edge _ ih =>
    obtain ⟨l, hl⟩ := edge
    obtain ⟨n, w, hw⟩ := ih
    have hmove : move T x.2 l = (latticePoint z.1 - latticePoint x.1, z.2) := by
      simp [move, hl]
    have shift : p (latticePoint x.1) + p (latticePoint z.1 - latticePoint x.1) =
        p (latticePoint z.1) := by rw [map_sub]; ring
    refine ⟨n+1, Fin.cons l w, ?_⟩
    simpa only [labelEndpoint, Fin.cons_zero, Fin.tail_cons, hmove, shift] using hw

/-- Connectedness in the whole lattice supplies the witness for
`positiveDirectionalRate`. A path from the root to a unit translate
returns to the root type and has a nonzero projected displacement. -/
theorem translatingLabelWord {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (connected : LatticeConnected T) (root : I) (u : Cell d) (hu : u ≠ 0) :
    ∃ (n : ℕ) (w : Fin n → L),
      let z := labelEndpoint (fun i l => (move T i l).2)
        (fun i l => directionalProjection u (move T i l).1) n w 0 root
      z.2 = root ∧ z.1 ≠ 0 := by
  classical
  have coord : ∃ j, u j ≠ 0 := by
    by_contra! vanishes
    exact hu (by ext j; exact vanishes j)
  obtain ⟨j, hj⟩ := coord
  obtain ⟨n,w,hw⟩ := labelWordOfPath T (directionalProjection u)
    (connected (0,root) (Pi.single j 1,root))
  have e : directionalProjection u (EuclideanSpace.single j 1) = u j := by
    change ⟪u, EuclideanSpace.single j 1⟫_ℝ = u j
    simp [EuclideanSpace.inner_single_right]
  simp only [latticePoint_zero, map_zero, latticePoint_single, e] at hw
  exact ⟨n, w, by rw [hw]; exact ⟨rfl, hj⟩⟩


section Covariance

variable {d : ℕ} {I L : Type*} [Fintype I] [Nonempty I] [Fintype L] [Nonempty L]

private theorem meanInner {A : Type*} [Fintype A] (u : Cell d) (v : A → Cell d) :
    avg (fun i => ⟪u,v i⟫_ℝ) =
      ⟪u, (Fintype.card A : ℝ)⁻¹ • ∑ i, v i⟫_ℝ := by
  simp only [avg, real_inner_smul_right, inner_sum, div_eq_inv_mul]

/-- One vector-valued corrector works simultaneously in every direction. -/
theorem cellCorrector (T : Table (Cell d) I L)
    (rev : I × L ≃ I × L) (reverseType : ∀ p : I × L, (rev p).1 = (move T p.1 p.2).2)
    (reverseStep : ∀ p : I × L, (move T (rev p).1 (rev p).2).1 = -(move T p.1 p.2).1)
    (root : I) (parent : I → I) (height : ℕ)
    (edge : ∀ i, ∃ l, (move T i l).2 = parent i) (reaches : ∀ i, parent^[height] i = root) :
    ∃ χ : I → Cell d, ∀ i, ∑ l, ((move T i l).1 + χ (move T i l).2 - χ i) = 0 := by
  classical
  let next := fun i l => (move T i l).2
  let jump := fun i l => (move T i l).1
  have coord (j : Fin d) : ∃ χ : I → ℝ, ∀ i,
      avg (fun l => jump i l j + χ (next i l) - χ i) = 0 := by
    obtain ⟨χ, _, _, _, drift, _, _⟩ := periodicCorrectors next (fun i l => jump i l j) rev
      reverseType (fun p => congrArg (fun v : Cell d => v j) (reverseStep p))
      root parent height edge reaches
    exact ⟨χ,drift⟩
  choose χ hχ using coord
  refine ⟨fun i => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j => χ j i), ?_⟩
  intro i
  ext j
  have h := hχ j i
  unfold avg at h
  have hc : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have sum := (div_eq_zero_iff.mp h).resolve_right hc
  change (PiLp.projₗ (𝕜 := ℝ) 2 (β := fun _ : Fin d => ℝ) j) (∑ l, _) = _
  rw [map_sum]
  exact sum

private noncomputable def covarianceRate (v : I → L → Cell d) (u : Cell d) : ℝ :=
  avg (fun i => avg (fun l => ⟪u,v i l⟫_ℝ^2))

private noncomputable def covarianceMatrix (v : I → L → Cell d) : Matrix (Fin d) (Fin d) ℝ :=
  let A : Matrix (I × L) (Fin d) ℝ := fun p j => v p.1 p.2 j
  ((Fintype.card I : ℝ) * Fintype.card L)⁻¹ • (Aᴴ * A)

omit [Nonempty I] [Nonempty L] in
private theorem covarianceMatrixForm (v : I → L → Cell d) (u : Fin d → ℝ) :
    dotProduct u ((covarianceMatrix v).mulVec u) =
      covarianceRate v ((WithLp.equiv 2 (Fin d → ℝ)).symm u) := by
  let A : Matrix (I × L) (Fin d) ℝ := fun p j => v p.1 p.2 j
  unfold covarianceMatrix covarianceRate
  change dotProduct u (((((Fintype.card I : ℝ) * Fintype.card L)⁻¹) • (Aᴴ * A)).mulVec u) = _
  rw [Matrix.smul_mulVec_assoc, dotProduct_smul, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Equiv.apply_symm_apply, star_trivial,
    Matrix.mulVec, WithLp.equiv_pi_apply, avg, dotProduct, Fintype.sum_prod_type, A, mul_inv_rev,
    pow_two, ← Finset.sum_div, div_eq_mul_inv]
  let w (i : I) := ∑ l : L, (∑ j, v i l j * u j) * (∑ j, v i l j * u j)
  change (Fintype.card L : ℝ)⁻¹ * (Fintype.card I : ℝ)⁻¹ * (∑ i, w i) =
    (∑ i, w i * (Fintype.card L : ℝ)⁻¹) * (Fintype.card I : ℝ)⁻¹
  rw [← Finset.sum_mul]
  ring

private theorem varianceRateOfCorrector [DecidableEq I] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (p : Cell d →+ ℝ)
    (rev : I × L ≃ I × L) (reverseType : ∀ q : I × L, (rev q).1 = (move T q.1 q.2).2)
    (root : I) (parent : I → I) (height : ℕ)
    (edge : ∀ i, ∃ l, (move T i l).2 = parent i) (reaches : ∀ i, parent^[height] i = root)
    (χ : I → ℝ) (drift : ∀ i, avg (fun l => p (move T i l).1 + χ (move T i l).2 - χ i) = 0) :
    let γ := avg (fun i => avg (fun l => (p (move T i l).1 + χ (move T i l).2 - χ i)^2))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (i : I) (marks : Marks (Cell d) I),
      |variance (fun w : Fin n → Rows I L => p (run T (0,i,marks) (List.ofFn w)).1)
        (words (tickLaw I L 1 le_rfl) n) / n - γ| ≤ C / Real.sqrt n := by
  classical
  intro γ
  let next := fun i l => (move T i l).2
  let jump := fun i l => p (move T i l).1
  let v := fun i => avg (fun l => (jump i l + χ (next i l) - χ i)^2)
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have zeroSum : ∑ i, (v i - γ) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ i, v i) - (Fintype.card I : ℝ) * ((∑ i, v i) / Fintype.card I) = 0
    field_simp
  obtain ⟨h, hh⟩ := solvePoisson next (stationaryCounting next rev reverseType) root
    (harmonicConstant next root parent height edge reaches) _ zeroSum
  have bracket i : v i + transition next h i = h i + γ := by linarith only [hh i]
  let B := ∑ i, |h i|
  let D := ∑ i, |χ i|
  have hb i : |h i| ≤ B := Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i)
  have hd i : |χ i| ≤ D := Finset.single_le_sum (fun j _ => abs_nonneg (χ j)) (Finset.mem_univ i)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hγ : 0 ≤ γ := by unfold γ avg; positivity
  have shift (j i : I) : |χ j - χ i| ≤ 2*D := (abs_sub ..).trans (by linarith only [hd j,hd i])
  refine ⟨γ+4*B+3*(2*D)^2,by positivity,?_⟩
  intro n hn i marks
  have cm := correctedMoments next jump χ h γ B drift bracket hb n i
  have result := rawVarianceRate next jump χ γ B (2*D) hB shift n hn i cm.1 cm.2
  have one := unreinforcedArrayExpectation T p n (0,i,marks) (fun x _ => x)
  have two := unreinforcedArrayExpectation T p n (0,i,marks) (fun x _ => x^2)
  dsimp only at one two
  simp only [map_zero] at one two
  rw [tickLawOneVariance, finiteVariance]
  simp only [List.map_ofFn, Function.comp_def] at one two
  rw [one,two]
  exact result

/-- The unreinforced proposal walk on a connected periodic lattice has one
positive-definite limiting covariance matrix. The directional estimate is
uniform in the initial type and in the initial marks. -/
theorem unreinforcedPositiveCovariance [DecidableEq I] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (connected : LatticeConnected T)
    (rev : I × L ≃ I × L) (reverseType : ∀ p : I × L, (rev p).1 = (move T p.1 p.2).2)
    (reverseStep : ∀ p : I × L, (move T (rev p).1 (rev p).2).1 = -(move T p.1 p.2).1)
    (root : I) (parent : I → I) (height : ℕ)
    (edge : ∀ i, ∃ l, (move T i l).2 = parent i) (reaches : ∀ i, parent^[height] i = root) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosDef ∧ ∀ u : Cell d, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ (i : I) (marks : Marks (Cell d) I),
        |variance (fun w : Fin n → Rows I L => directionalProjection u (run T (0,i,marks) (List.ofFn w)).1)
          (words (tickLaw I L 1 le_rfl) n) / n -
            dotProduct (fun j => u j) (Q.mulVec (fun j => u j))| ≤ C / Real.sqrt n := by
  obtain ⟨χ, drift⟩ := cellCorrector T rev reverseType reverseStep root parent height edge reaches
  let v := fun i l => (move T i l).1 + χ (move T i l).2 - χ i
  have form (u : Cell d) : dotProduct (fun j => u j) ((covarianceMatrix v).mulVec (fun j => u j)) =
      covarianceRate v u := covarianceMatrixForm v ((WithLp.equiv 2 (Fin d → ℝ)) u)
  have eqn (u : Cell d) (i : I) (l : L) :
      directionalProjection u (move T i l).1 + ⟪u,χ (move T i l).2⟫_ℝ - ⟪u,χ i⟫_ℝ =
        ⟪u,v i l⟫_ℝ := by
    change ⟪u,(move T i l).1⟫_ℝ + _ - _ = _
    simp only [v, inner_sub_right, inner_add_right]
  refine ⟨covarianceMatrix v,⟨?_,?_⟩,?_⟩
  · unfold covarianceMatrix
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (Matrix.isHermitian_transpose_mul_self _).eq]
  · intro x hx
    let u := (WithLp.equiv 2 (Fin d → ℝ)).symm x
    have hu : u ≠ 0 := fun h => hx (by simpa only [u, Equiv.apply_symm_apply] using congrArg (WithLp.equiv 2 (Fin d → ℝ)) h)
    obtain ⟨n, w, hw⟩ := translatingLabelWord T connected root u hu
    have strict := positiveDirectionalRate (fun i l => (move T i l).2)
      (fun i l => directionalProjection u (move T i l).1) (fun i => ⟪u,χ i⟫_ℝ)
      ⟨n, w, root, hw⟩
    simp only [eqn] at strict
    rw [star_trivial, covarianceMatrixForm]
    exact strict
  · intro u
    have hd i : avg (fun l => directionalProjection u (move T i l).1 + ⟪u,χ (move T i l).2⟫_ℝ - ⟪u,χ i⟫_ℝ) = 0 := by
      simp only [eqn, meanInner, show ∑ l, v i l = 0 from drift i, smul_zero, inner_zero_right]
    rw [form]
    simpa only [eqn, covarianceRate] using
      varianceRateOfCorrector T (directionalProjection u) rev reverseType root parent height edge reaches (fun i => ⟪u,χ i⟫_ℝ) hd

end Covariance

#print axioms translatingLabelWord
#print axioms unreinforcedPositiveCovariance

end ORRW.Theorem11.Coupling
