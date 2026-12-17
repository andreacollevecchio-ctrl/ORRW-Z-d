import VaryingPathCouplings
import SpliceCovarianceLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology Matrix InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.BrownianCovarianceContinuity ORRW.FreshLatticeSymmetry.NN
open ORRW.ClippedJumpClock ORRW.JumpClockTimeChange Levy
variable {d : ℕ}
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

private noncomputable def coordOperator :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap

private theorem uniform_form_bound {Qn : ℕ → Matrix (Fin d) (Fin d) ℝ} {Q}
    (conv : Tendsto Qn atTop (𝓝 Q)) (pos : ∀ n, (Qn n).PosSemidef) :
    ∃ c : ℝ, 0≤c ∧ ∀ n, Bdd c (Qn n) := by
  have ent (i j : Fin d) := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp conv i) j).abs.bddAbove_range
  choose b bound using ent
  have bd (n : ℕ) (i j : Fin d) : |Qn n i j| ≤ b i j := bound i j (Set.mem_range_self n)
  have nn (i j : Fin d) := (abs_nonneg _).trans (bd 0 i j)
  refine ⟨∑ i, ∑ j, b i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j, ?_⟩
  intro n
  refine ⟨pos n,fun v => ?_⟩
  let u : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 _).symm v
  have hu : dotProduct v v = ‖u‖^2 := real_inner_self_eq_norm_sq u
  have hj (k : Fin d) : |v k| ≤ ‖u‖ := PiLp.norm_apply_le u k
  change matrixForm (Qn n) u ≤ _
  rw [matrixForm_sum, hu,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  calc u i * u j * Qn n i j ≤ |u i * u j * Qn n i j| := le_abs_self _
    _ = |Qn n i j| * (|v i| * |v j|) := by rw [abs_mul,abs_mul,mul_comm]; rfl
    _ ≤ b i j * (‖u‖ * ‖u‖) :=
      mul_le_mul (bd n i j) (mul_le_mul (hj i) (hj j) (abs_nonneg _) (norm_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (nn i j)
    _ = _ := by rw [pow_two]

theorem jumpBrownianLaw_tendsto {H : ℝ} (hH : 0<H) {Qn : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {Q} (conv : Tendsto Qn atTop (𝓝 Q)) (pos : ∀ n, (Qn n).PosSemidef) (hQ : Q.PosSemidef) :
    Tendsto (fun n => jumpBrownianLaw H hH (Qn n)) atTop (𝓝 (jumpBrownianLaw H hH Q)) := by
  obtain ⟨c,nn,bdd⟩ := uniform_form_bound conv pos
  let W : Om d → C(Interval H, Fin d → ℝ) := linearBrownianPath H 1
  have mw : Measurable W := measurable_linearBrownianPath H hH _
  have eq (A : Matrix (Fin d) (Fin d) ℝ) :
      brownRoot H (Pm d) W coordOperator mw A = jumpBrownianLaw H hH A := by
    apply Subtype.ext
    apply congrArg (fun f => (Pm d).map f)
    funext ω
    ext t k
    change (((rt A) *ᵥ (fun j => ∑ l : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) j l * bm (row ω l) t)) k) = _
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rfl
  simpa only [eq] using rootLaw_tendsto H (Pm d) W coordOperator nn
    (LinearMap.continuous_of_finiteDimensional _) mw bdd conv hQ

theorem horizonMatrix_psd {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (ν : Measure (Rows I L))
    [IsProbabilityMeasure ν] (i : I) (n : ℕ) : (horizonMatrix T ν i n).PosSemidef := by
  refine ⟨horizonMatrix_hermitian _ _ _ _, fun v => ?_⟩
  let u : Cell d := (WithLp.equiv 2 _).symm v
  change 0 ≤ dotProduct (star v) _
  rw [star_trivial]
  change 0 ≤ matrixForm (horizonMatrix T ν i n) u
  rw [horizonMatrix_form]
  exact (horizonForm T ν i n u).coe_nonneg
end ORRW.Theorem11.Coupling
