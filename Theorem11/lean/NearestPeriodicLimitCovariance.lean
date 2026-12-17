import JumpLimitCovariance

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Classical Topology
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum
variable {d : ℕ} [NeZero d]
local instance : MeasurableSpace (JumpPath d) := borel _
local instance : BorelSpace (JumpPath d) := ⟨rfl⟩

/-- One scalar works for every finite-time coordinate and every weak path
limit for this reinforcement. Both controller estimates use the periodic
graph in its original proposal labels. -/
theorem variance_and_limit_of_periodic_green_and_child (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (G Cv Kc : ℝ) (g0 : 0 ≤ G) (cv : 0 < Cv) (kk : 0 ≤ Kc+1) (R₀ : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    let S := changeCoordinates W Γ.table
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0≤D ∧
    ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a →
      (∀ n, GreenBound S a ha G n) → (∀ R ≥ R₀, ChildData S a ha Cv (Pstar d) Kc R) →
      ∃ q : ℝ, 0.9/d≤q ∧ q≤1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        (∀ (n : ℕ) (i : Fin d), 1≤n → |variance d a ha n i - n*q| ≤ D*(n:ℝ)^(0.56:ℝ)) ∧
        ∀ Λ : ProbabilityMeasure (JumpPath d), Tendsto (jumpPolygonLaw a ha) atTop (𝓝 Λ) →
          (∀ i : Fin d, Integrable (fun p => (endpoint p i)^2) (Λ : Measure _) ∧
            (∫ p,endpoint p i ∂(Λ : Measure _))=0) ∧
          ∀ i j : Fin d, (∫ p,endpoint p i*endpoint p j ∂(Λ : Measure _)) =
            (q • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  obtain ⟨cut,H,half,small,hH,tails⟩ := uniform_tail_of_periodic_green_and_child W inv G Cv Kc g0 cv kk R₀
  obtain ⟨a₁,D,_,lt₁,d0,rate⟩ := variance_window_of_directJumpTail (0 : Fin d) 1 H zero_le_one hH
  refine ⟨max cut a₁,D,half.trans (le_max_left ..),max_lt small lt₁,d0,?_⟩
  intro a ha low green child
  have ap : 0<a := lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2⁻¹) (half.trans ((le_max_left ..).trans low))
  have tail := tails a ha ((le_max_left ..).trans low) ⟨green,child⟩
  obtain ⟨q,lo,hi,one,r⟩ := rate a ha ((le_max_right ..).trans low) (tail 0)
  exact ⟨q,lo,hi,one,r,jump_endpoint_covariance_of_tail a ha ap q D H hH tail r⟩

#print axioms variance_and_limit_of_periodic_green_and_child
end ORRW.FreshLatticeSymmetry.NN
