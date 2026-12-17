import OriginalProposalCoordinates

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology Matrix InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
open private stateCoordinates runInNewCoordinates from PeriodicCovariance
open private matrixForm_limit from SpliceCovarianceLimit
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L}

private theorem form_congruence (W B : Matrix (Fin d) (Fin d) ℝ) (u : Cell d) :
    matrixForm (W*B*Wᵀ) u = matrixForm B (Matrix.toEuclideanLin Wᵀ u) := by
  let x := fun j => u j
  change dotProduct x ((W*B*Wᵀ) *ᵥ x) = dotProduct (Wᵀ *ᵥ x) (B *ᵥ (Wᵀ *ᵥ x))
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec x W,← Matrix.mulVec_transpose]

omit [Fintype I] [Fintype L] [Nonempty L] [MeasurableSingletonClass L] in
private theorem variance_congruence (T : Table (Cell d) I L) (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (ν : Measure (Rows I L)) (i : I) (n : ℕ) (u : Cell d) :
    rootVariance (changeCoordinates W T) ν i (directionalProjection u) n =
    rootVariance T ν i (directionalProjection (Matrix.toEuclideanLin Wᵀ u)) n := by
  unfold rootVariance
  congr 1
  funext w
  have r := runInNewCoordinates T W inv (List.ofFn w) (0,i,∅)
  rw [show stateCoordinates W (0,i,∅) = (0,i,∅) by simp [stateCoordinates]] at r
  rw [r]
  change ⟪u, Matrix.toEuclideanLin W _⟫_ℝ = ⟪Matrix.toEuclideanLin Wᵀ u, _⟫_ℝ
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,Matrix.piLp_equiv_toEuclideanLin_apply]
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,dotProduct_comm]

private theorem positive_form_lower (B : Matrix (Fin d) (Fin d) ℝ) (pos : B.PosDef) :
    ∃ c : ℝ, 0<c ∧ ∀ u : Cell d, c*‖u‖^2 ≤ matrixForm B u := by
  obtain ⟨W,_,inv,sym,white⟩ := whiteningMatrix B pos
  let e := matrixCellEquiv W inv
  let b := 1+‖e.toContinuousLinearMap‖
  have bp : 0<b := by dsimp [b]; positivity
  refine ⟨(b^2)⁻¹,by positivity,?_⟩
  intro u
  let v := e.symm u
  have eq : Matrix.toEuclideanLin W v = u := e.apply_symm_apply _
  have bd : ‖u‖ ≤ b*‖v‖ := by
    calc ‖u‖ = ‖e.toContinuousLinearMap v‖ := congrArg norm eq.symm
         _ ≤ ‖e.toContinuousLinearMap‖*‖v‖ := e.toContinuousLinearMap.le_opNorm _
         _ ≤ b*‖v‖ := mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (norm_nonneg _)
  rw [← eq,formAfterWhitening B W sym white,eq,inv_mul_le_iff₀ (sq_pos_of_pos bp)]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) bd 2

/-- The spectral lower bound also holds when the splice induction selected
its own invertible coordinate change. The cutoff may depend on that matrix
and is fixed before the reinforcement, the limiting matrix, and the stages. -/
theorem positive_proposal_covariance_near_one [DecidableEq I] (G : Geometry F T)
    (connected : LatticeConnected T) (rev : I × L ≃ I × L)
    (rt : ∀ p : I × L, (rev p).1=(move T p.1 p.2).2)
    (rd : ∀ p : I × L, (move T (rev p).1 (rev p).2).1 = -(move T p.1 p.2).1)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) :
    ∃ a₁ : ℝ≥0∞, a₁<1 ∧ ∀ a (ha : a≤1), a₁≤a →
      let S := changeCoordinates W T
      let ν := tickLaw I L a ha
      (∀ m, SpliceStage S ν m) → ∀ Q : Matrix (Fin d) (Fin d) ℝ,
      Q.PosSemidef → Tendsto (horizonMatrix S ν G.root) atTop (𝓝 Q) → Q.PosDef := by
  letI : Nonempty I := ⟨G.root⟩
  have pe (i : I) : ∃ l, (move T i l).2=G.parent i := by
    by_cases hi : i=G.root
    · subst i; exact ⟨G.label G.root, by simp [move,G.hold,G.fixes]⟩
    · obtain ⟨v,hv⟩ := G.parentEdge i hi
      exact ⟨G.label i,by simp [move,hv]⟩
  obtain ⟨D,pD,rate⟩ := unreinforcedPositiveCovariance T connected rev rt rd G.root G.parent G.height pe G.reaches
  let B := W*D*Wᵀ
  have pB : B.PosDef := ORRW.ProposalClockInvariance.tick_covariance_posdef D W pD inv
  obtain ⟨c,cp,lower⟩ := positive_form_lower B pB
  let S := changeCoordinates W T
  let ν₁ := tickLaw I L 1 le_rfl
  have orig (u : Cell d) : ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 1≤n →
      |matrixForm (horizonMatrix S ν₁ G.root n) u - matrixForm B u| ≤ C/Real.sqrt n := by
    obtain ⟨C,hC,bd⟩ := rate (Matrix.toEuclideanLin Wᵀ u)
    refine ⟨C,hC,fun n hn => ?_⟩
    rw [horizonMatrix_variance,variance_congruence T W inv,form_congruence]
    exact bd n hn G.root ∅
  obtain ⟨C,_,bd⟩ := uniformQuadraticRate _ B (fun n => horizonMatrix_hermitian S ν₁ G.root n) pB.1 orig
  obtain ⟨a₁,N,_,lt,_,stable⟩ := horizonQuadraticStability (geometryInNewCoordinates G W inv) B C bd (c/2) (by linarith)
  refine ⟨a₁,lt,?_⟩
  intro a ha aa S' ν stages Q psd conv
  refine ⟨psd.1,fun x hx => ?_⟩
  let u : Cell d := (WithLp.equiv 2 _).symm x
  have un : u ≠ 0 := fun h => hx (congrArg (WithLp.equiv 2 _) h)
  have lim := matrixForm_limit conv u
  have lb : (c/2)*‖u‖^2 ≤ matrixForm Q u := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop N] with n hn
    have est := stable a ha aa n hn (splices_of_stages S ν n fun j _ => stages j) u
    change |matrixForm (horizonMatrix S' ν G.root n) u - matrixForm B u| ≤ (c/2)*‖u‖^2 at est
    change (c/2)*‖u‖^2 ≤ matrixForm (horizonMatrix S' ν G.root n) u
    linarith only [(abs_le.mp est).1,lower u]
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr un))) lb

end ORRW.Theorem11.Coupling
