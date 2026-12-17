import ConcreteProposalLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology Matrix InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ClippedJumpClock ORRW.JumpClockTimeChange
open ORRW.BrownianCovarianceContinuity ORRW.FreshLatticeSymmetry.NN Levy ORRW.BrownianPathLaw
open private stateCoordinates runInNewCoordinates from PeriodicCovariance
open private act levyVector act_cont act_indep act_gauss from ProposalGaussianMarginal
variable {d : ℕ} {I L : Type*}
local notation "Paths" H:arg => C(Interval H, Fin d → ℝ)
local instance (H : ℝ) : MeasurableSpace (Paths H) := borel _
local instance (H : ℝ) : BorelSpace (Paths H) := ⟨rfl⟩

private def matrixPath (A : Matrix (Fin d) (Fin d) ℝ) (H : ℝ) : Paths H → Paths H :=
  ContinuousMap.comp (⟨A.mulVec,continuous_const.matrix_mulVec continuous_id⟩ : C(_, _))

private theorem matrixPath_cont (A : Matrix (Fin d) (Fin d) ℝ) (H : ℝ) : Continuous (matrixPath A H) :=
  ContinuousMap.continuous_postcomp _

theorem linearBrownianLaw_covariance {H : ℝ} (hH : 0<H) (A : Matrix (Fin d) (Fin d) ℝ) :
    linearBrownianLaw H hH A = jumpBrownianLaw H hH (A*Aᵀ) := by
  let Y := fun t (ω : Om d) => act A (levyVector t ω)
  have yc (ω) : Continuous (fun t => Y t ω) :=
    (act_cont A).comp (continuous_pi fun j => bm_cont (row ω j))
  have ym t : Measurable (Y t) :=
    (act_cont A).measurable.comp (measurable_pi_iff.2 fun j => measurable_bm_row j _)
  have yz (ω) : Y 0 ω=0 := by ext j; simp [Y,act,levyVector,Matrix.mulVec,dotProduct,bm_zero]
  have psd : (A*Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose A
  apply Subtype.ext
  exact processLaw_eq_jumpBrownianLaw (Pm d) hH Y yc ym yz (act_indep A) _ psd (fun u _ _ hs hst => act_gauss A u hs hst)

private theorem matrix_brownian {H : ℝ} (hH : 0<H) (A Q : Matrix (Fin d) (Fin d) ℝ)
    (psd : Q.PosSemidef) :
    (jumpBrownianLaw H hH Q).map (matrixPath_cont A H).measurable.aemeasurable =
    jumpBrownianLaw H hH (A*Q*Aᵀ) := by
  have sym : (rt Q)ᵀ=rt Q := by simpa [rt_of_psd psd,Matrix.conjTranspose] using psd.posSemidef_sqrt.isHermitian.eq
  have cov : (A*rt Q)*(A*rt Q)ᵀ=A*Q*Aᵀ := by
    rw [Matrix.transpose_mul,sym,← Matrix.mul_assoc,Matrix.mul_assoc A,rt_of_psd psd,psd.sqrt_mul_self]
  rw [← cov,← linearBrownianLaw_covariance]
  apply Subtype.ext
  change ((Pm d).map (linearBrownianPath H (rt Q))).map _ = (Pm d).map _
  rw [Measure.map_map (matrixPath_cont A H).measurable (measurable_linearBrownianPath H hH _)]
  congr 1
  funext ω
  apply ContinuousMap.ext
  intro t
  change A *ᵥ (rt Q *ᵥ levyVector t ω) = (A*rt Q) *ᵥ levyVector t ω
  rw [Matrix.mulVec_mulVec]

private theorem unchange_word (T : Table (Cell d) I L) (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (i : I) (H : ℝ) (n : ℕ) {m : ℕ} (w : Fin m → Rows I L) :
    matrixPath W⁻¹ H (wordPolygon (changeCoordinates W T) i H n w) = wordPolygon T i H n w := by
  have eq (k : ℕ) : pos (changeCoordinates W T) i (List.ofFn w) k =
      Matrix.toEuclideanLin W (pos T i (List.ofFn w) k) := by
    have r := runInNewCoordinates T W inv ((List.ofFn w).take k) (0,i,∅)
    rw [show stateCoordinates W (0,i,∅) = (0,i,∅) by simp [stateCoordinates]] at r
    exact congrArg Prod.fst r
  have path (s : ℝ) : proposalPath (changeCoordinates W T) i w s =
      Matrix.toEuclideanLin W (proposalPath T i w s) := by
    simp only [proposalPath,eq,map_add,map_smul]
  apply ContinuousMap.ext
  intro t
  change W⁻¹ *ᵥ (wordPolygon _ _ _ _ _ t) = _
  rw [wordPolygon_apply,wordPolygon_apply,path]
  change W⁻¹ *ᵥ (_ • (W *ᵥ _)) = _ • _
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul W inv,Matrix.one_mulVec]
  rfl

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Transfer a compact path limit from the coordinates used for the splice
estimates to the cell coordinates of the original proposal stream. -/
theorem original_proposal_limit_of_coordinate_limit (T : Table (Cell d) I L)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) (ν : Measure (Rows I L))
    [IsProbabilityMeasure ν] (i : I) {H : ℝ} (hH : 0<H) (Q : Matrix (Fin d) (Fin d) ℝ)
    (psd : Q.PosSemidef) (weak : Tendsto (proposalPolygonLaw (changeCoordinates W T) i ν H)
      atTop (𝓝 (jumpBrownianLaw H hH Q))) :
    Tendsto (proposalPolygonLaw T i ν H) atTop (𝓝 (jumpBrownianLaw H hH (W⁻¹*Q*W⁻¹ᵀ))) := by
  have mapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ weak (matrixPath_cont W⁻¹ H)
  rw [matrix_brownian hH _ _ psd] at mapped
  apply mapped.congr
  intro n
  apply Subtype.ext
  change (proposalPolygonLaw (changeCoordinates W T) i ν H n : Measure _).map (matrixPath W⁻¹ H) = (proposalPolygonLaw T i ν H n : Measure _)
  rw [← wordPolygon_law (changeCoordinates W T) i ν H n,← wordPolygon_law T i ν H n,Measure.map_map (matrixPath_cont W⁻¹ H).measurable (measurable_of_finite _)]
  congr 1
  funext w
  exact unchange_word T W inv i H n w

end ORRW.Theorem11.Coupling
