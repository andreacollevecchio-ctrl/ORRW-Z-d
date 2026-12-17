import NearestBrownianVariance
import LatticeJumpClockPolygon

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.BrownianCovarianceContinuity
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ} [NeZero d]
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

noncomputable def signedProposalPolygonLaw (a : ℝ≥0∞) (ha : a≤1) (H : ℝ) (n : ℕ) :
    ProbabilityMeasure C(Interval H, Fin d → ℝ) := lawOf (law d a ha) (measurable_polygon
      (measurable_tickPos (latticeTable d) () streamRow latticeEmbedding (fun _ => 0) (fun t => measurable_pi_apply t)) H n)

/-- The actual time-changed Brownian probability measure on jump paths. -/
noncomputable def clockBrownianLaw (H θ : ℝ) (hH : 0<H) (hθ : 0<θ) (fit : 1/θ≤H)
    (V : Matrix (Fin d) (Fin d) ℝ) : ProbabilityMeasure (JumpPath d) :=
  (jumpBrownianLaw H hH V).map (continuous_timeChange (E := Fin d → ℝ) 1 H θ hθ zero_le_one fit).measurable.aemeasurable

theorem signed_jump_clock_limit (a : ℝ≥0∞) (ha : a≤1) (H θ : ℝ) (hH : 0<H) (hθ : 0<θ) (fit : 1/θ<H)
    (V : Matrix (Fin d) (Fin d) ℝ)
    (clock : ∀ᵐ ω ∂law d a ha, Tendsto (fun n : ℕ => countAt (latticeTable d) () streamRow n ω / n) atTop (𝓝 θ))
    (ticks : Tendsto (signedProposalPolygonLaw a ha H) atTop (𝓝 (jumpBrownianLaw H hH V))) :
    Tendsto (jumpPolygonLaw a ha) atTop (𝓝 (clockBrownianLaw H θ hH hθ fit.le V)) := by
  have lim := orrw_jump_limit (latticeTable d) () streamRow latticeEmbedding (fun _ => 0) (law d a ha)
    (fun k => measurable_pi_apply k) hθ zero_le_one fit clock
    (fun _ : Matrix (Fin d) (Fin d) ℝ => jumpBrownianLaw H hH V)
    (fun _ => clockBrownianLaw H θ hH hθ fit.le V) V ticks rfl
  exact lim.congr (jumpPolygonLaw_clock a ha)

omit [NeZero d] in
theorem clockBrownian_endpoint_covariance (H θ : ℝ) (hH : 0<H) (hθ : 0<θ) (fit : 1/θ≤H)
    (V : Matrix (Fin d) (Fin d) ℝ) (psd : V.PosSemidef) (i j : Fin d) :
    (∫ p,endpoint p i*endpoint p j ∂(clockBrownianLaw H θ hH hθ fit V : Measure _)) =
      (θ⁻¹ • V) i j := by
  let f := timeChange (E := Fin d → ℝ) 1 H θ hθ zero_le_one fit
  let test := fun p : JumpPath d => endpoint p i * endpoint p j
  have mt : Measurable test := ((measurable_pi_apply i).comp continuous_endpoint.measurable).mul
    ((measurable_pi_apply j).comp continuous_endpoint.measurable)
  have mf : Measurable f := (continuous_timeChange _ _ _ hθ zero_le_one fit).measurable
  change (∫ p,test p ∂(jumpBrownianLaw H hH V : Measure _).map f)=_
  rw [integral_map mf.aemeasurable mt.aestronglyMeasurable]
  let t : Interval H := ⟨1/θ,div_nonneg zero_le_one hθ.le,fit⟩
  change (∫ p : C(Interval H, Fin d → ℝ),p t i * p t j ∂(linearBrownianLaw H hH (rt V) : Measure _))=_
  rw [linearBrownianLaw_covariance_at,rt_of_psd psd]
  have symm : psd.sqrtᵀ = psd.sqrt := by ext i j; simpa using psd.posSemidef_sqrt.1.apply i j
  rw [symm,psd.sqrt_mul_self]
  simp [t,one_div]

/-- The finite-time rate identifies the proposal covariance divided by the
clock rate directly from the proposal functional limit and the clock law of
large numbers. No Gaussian endpoint or separate jump-limit premise is needed. -/
theorem nearest_variance_identifies_clock_covariance (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (G Cv Kc : ℝ) (g0 : 0 ≤ G) (cv : 0 < Cv) (kk : 0 ≤ Kc+1) (R₀ : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    let S := changeCoordinates W Γ.table
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0≤D ∧
    ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a →
      (∀ n, GreenBound S a ha G n) → (∀ R ≥ R₀, ChildData S a ha Cv (Pstar d) Kc R) →
      ∃ q : ℝ, 0.9/d≤q ∧ q≤1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        (∀ (n : ℕ) (i : Fin d), 1≤n → |variance d a ha n i-n*q|≤D*(n:ℝ)^(0.56:ℝ)) ∧
        ∀ (H θ : ℝ) (hH : 0<H) (hθ : 0<θ) (fit : 1/θ<H) (V : Matrix (Fin d) (Fin d) ℝ), V.PosSemidef →
          (∀ᵐ ω ∂law d a ha, Tendsto (fun n : ℕ => countAt (latticeTable d) () streamRow n ω/n) atTop (𝓝 θ)) →
          Tendsto (signedProposalPolygonLaw a ha H) atTop (𝓝 (jumpBrownianLaw H hH V)) →
          Tendsto (jumpPolygonLaw a ha) atTop (𝓝 (clockBrownianLaw H θ hH hθ fit.le V)) ∧ θ⁻¹ • V=q • 1 := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  obtain ⟨cut,D,half,small,hD,go⟩ := variance_and_limit_of_periodic_green_and_child W inv G Cv Kc g0 cv kk R₀
  refine ⟨cut,D,half,small,hD,?_⟩
  intro a ha low green child
  obtain ⟨q,lo,hi,one,rate,limits⟩ := go a ha low green child
  refine ⟨q,lo,hi,one,rate,?_⟩
  intro H θ hH hθ fit V psd clock ticks
  have conv := signed_jump_clock_limit a ha H θ hH hθ fit V clock ticks
  refine ⟨conv,?_⟩
  ext i j
  exact (clockBrownian_endpoint_covariance H θ hH hθ fit.le V psd i j).symm.trans ((limits _ conv).2 i j)

#print axioms signed_jump_clock_limit
#print axioms clockBrownian_endpoint_covariance
#print axioms nearest_variance_identifies_clock_covariance
end ORRW.FreshLatticeSymmetry.NN
