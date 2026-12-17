import JumpBrownianMatrixLaw
import Mathlib.Data.Real.StarOrdered

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.BrownianCovarianceContinuity
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum
variable {d : ℕ} [NeZero d]
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

/-- Compact-interval law of Q^{1/2} B using the project's PSD root. -/
noncomputable def jumpBrownianLaw (T : ℝ) (hT : 0<T) (Q : Matrix (Fin d) (Fin d) ℝ) :
    ProbabilityMeasure C(Interval T, Fin d → ℝ) := linearBrownianLaw T hT (rt Q)

omit [NeZero d] in
theorem jumpBrownian_endpoint_covariance (Q : Matrix (Fin d) (Fin d) ℝ) (psd : Q.PosSemidef) (i j : Fin d) :
    (∫ p,endpoint p i * endpoint p j ∂(jumpBrownianLaw 1 zero_lt_one Q : Measure _))=Q i j := by
  have symm : psd.sqrtᵀ = psd.sqrt := by
    ext i j
    simpa using psd.posSemidef_sqrt.1.apply i j
  rw [jumpBrownianLaw,linearBrownianLaw_endpoint,rt_of_psd psd,symm,psd.sqrt_mul_self]

omit [NeZero d] in
private theorem scalar_psd (x : ℝ) (hx : 0≤x) : (x • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  have same : x • (1 : Matrix (Fin d) (Fin d) ℝ)=Matrix.diagonal (fun _ => x) := by
    ext i j; by_cases e : i=j <;> simp [Matrix.diagonal_apply, Matrix.one_apply,e]
  rw [same]
  exact Matrix.PosSemidef.diagonal (fun _ => hx)

omit [NeZero d] in
theorem scalar_brownian_root (q : ℝ) (hq : 0≤q) :
    rt (q • (1 : Matrix (Fin d) (Fin d) ℝ)) = Real.sqrt q • 1 := by
  rw [rt_of_psd (scalar_psd _ hq)]
  symm
  apply (scalar_psd _ (Real.sqrt_nonneg q)).eq_sqrt_of_sq_eq
  rw [pow_two,Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,Real.mul_self_sqrt hq]

/-- With one cutoff and one uniform rate constant, the matrix supplied by
any Brownian functional limit of the genuine jumps equals q I, where nq
approximates every finite-time coordinate second moment. -/
theorem nearest_brownian_covariance_and_rate (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (G Cv Kc : ℝ) (g0 : 0 ≤ G) (cv : 0 < Cv) (kk : 0 ≤ Kc+1) (R₀ : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    let S := changeCoordinates W Γ.table
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0≤D ∧
    ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a →
      (∀ n, GreenBound S a ha G n) → (∀ R ≥ R₀, ChildData S a ha Cv (Pstar d) Kc R) →
      ∃ q : ℝ, 0.9/d≤q ∧ q≤1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        (∀ (n : ℕ) (i : Fin d), 1≤n → |variance d a ha n i-n*q|≤D*(n:ℝ)^(0.56:ℝ)) ∧
        ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosSemidef →
          Tendsto (jumpPolygonLaw a ha) atTop (𝓝 (jumpBrownianLaw 1 zero_lt_one Q)) →
          Q=q • 1 ∧ Q.PosDef ∧ ∀ (T : ℝ) (hT : 0<T),
            jumpBrownianLaw T hT Q=linearBrownianLaw T hT (Real.sqrt q • 1) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  obtain ⟨cut,D,half,small,hD,go⟩ := variance_and_limit_of_periodic_green_and_child W inv G Cv Kc g0 cv kk R₀
  refine ⟨cut,D,half,small,hD,?_⟩
  intro a ha low green child
  obtain ⟨q,lo,hi,one,rate,moments⟩ := go a ha low green child
  refine ⟨q,lo,hi,one,rate,?_⟩
  intro Q psd conv
  have qpos : 0<q := lt_of_lt_of_le (div_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos d))) lo
  have matrixEq : Q = q • 1 := by
    ext i j
    exact (jumpBrownian_endpoint_covariance Q psd i j).symm.trans ((moments _ conv).2 i j)
  refine ⟨matrixEq,?_,?_⟩
  · rw [matrixEq]
    simpa only [inv_inv] using jump_covariance_posdef (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.PosDef.one q⁻¹ (inv_pos.mpr qpos)
  · intro T hT
    rw [jumpBrownianLaw,matrixEq,scalar_brownian_root q qpos.le]

#print axioms jumpBrownian_endpoint_covariance
#print axioms scalar_brownian_root
#print axioms nearest_brownian_covariance_and_rate
end ORRW.FreshLatticeSymmetry.NN
