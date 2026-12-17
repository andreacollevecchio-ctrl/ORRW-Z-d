import SignedProposalCompactLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.BrownianCovarianceContinuity
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ} [NeZero d]
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

/-- The outstanding child-policy induction on the nearest-neighbour table.
The controller constants and base scale are chosen for the dimension before a. -/
def nearestChildInduction (d : ℕ) [NeZero d] : Prop :=
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    ∃ (A Cv Kc : ℝ) (R0 : ℕ), 153600 ≤ A ∧ A ≤ Cv ∧ 0 ≤ Kc ∧
    ∀ W : Matrix (Fin d) (Fin d) ℝ, IsUnit W.det → ∀ C : ℝ, 0<C →
      ∃ a₁ : ℝ≥0∞, a₁<1 ∧ ∀ a (ha : a≤1), a₁≤a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw Unit (Fin (2*Γ.Δ)) a ha
        ∀ R ≥ R0, (∀ r ≥ R0, r<R → ChildData S a ha Cv (Pstar d) Kc r) →
          (∀ m≤4*R^2, SpliceStage S ν m ∧ GreenBound S a ha C m) → ChildData S a ha Cv (Pstar d) Kc R

/-- Compact-horizon nearest-neighbour conclusions with one cutoff and a uniform
second-moment error constant. V is the periodic proposal covariance, 2V the
signed proposal covariance, and q I the covariance in genuine-jump time. -/
theorem nearest_scalar_variance_and_compact_limits (hd : 4≤d) (child : nearestChildInduction d) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    ∃ (a₀ : ℝ≥0∞) (K D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0<K ∧ 0≤D ∧ ∀ a (ha : a≤1), a₀≤a →
      let ν := tickLaw Unit (Fin (2*Γ.Δ)) a ha
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × Unit) (H : Marks (Cell d) Unit) x,
        (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
          ENNReal.ofReal ((a.toReal^H.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite) ∧
      ∃ q θ : ℝ, 0<θ ∧ θ≤1 ∧ CommonJumpRate Γ.table ν (θ/2) ∧
        CommonJumpRate (latticeTable d) (tickLaw Unit (Dir d) a ha) θ ∧
        0.9/d≤q ∧ q≤1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        (∀ (n : ℕ) (i : Fin d), 1≤n → |variance d a ha n i-n*q|≤D*(n:ℝ)^(0.56:ℝ)) ∧
        ∃ V : Matrix (Fin d) (Fin d) ℝ, V.PosDef ∧
          (θ/2)⁻¹ • V = q • 1 ∧ θ⁻¹ • ((2:ℝ) • V) = q • 1 ∧
          ∀ (H : ℝ) (hH : 0<H),
            Tendsto (proposalPolygonLaw Γ.table () ν H) atTop (𝓝 (jumpBrownianLaw H hH V)) ∧
            Tendsto (signedProposalPolygonLaw a ha H) atTop (𝓝 (jumpBrownianLaw H hH ((2:ℝ) • V))) ∧
            Tendsto (genuineCellPolygonLaw Γ.table () ν H) atTop (𝓝 (linearBrownianLaw H hH (Real.sqrt q • 1))) ∧
            Tendsto (signedJumpPolygonLawOn (d := d) a ha H) atTop (𝓝 (linearBrownianLaw H hH (Real.sqrt q • 1))) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  obtain ⟨A,Cv,Kc,R0,hA,hAC,hKc,near⟩ := child
  obtain ⟨p,K,D,half,ltK,K0,D0,nn⟩ := nearest_compact_conclusions_of_child_step hd A Cv Kc hA hAC hKc R0 near
  obtain ⟨geom⟩ := direction_clock_geometry (cellEmbedding d) (cellEmbedding_injective d)
  obtain ⟨u,_,_,ltU,_,per⟩ := periodic_green_and_compact_limits_of_child_step Γ geom hd
    (direction_graph_connected d) (direction_graph_lattice d)
    (direction_graph_undirected (cellEmbedding d) (cellEmbedding_injective d)) A Cv Kc hA hAC hKc R0 near
  refine ⟨max p u,K,D,half.trans (le_max_left ..),max_lt ltK ltU,K0,D0,?_⟩
  intro a ha low ν μ
  obtain ⟨green,transient,q,θ,θ0,θ1,pclk,sclk,lo,hi,one,err,identify⟩ :=
    nn a ha ((le_max_left ..).trans low)
  obtain ⟨_,_,V,θp,pd,rate,_,lim⟩ := per a ha ((le_max_right ..).trans low)
  obtain ⟨ω,h1,h2⟩ := (rate.2.and pclk.2).exists
  have sameRate : θp=θ/2 := tendsto_nhds_unique ((h1 ()).1) ((h2 ()).1)
  have ticks := signed_proposal_limit_of_periodic a ha V pd.posSemidef (fun H hH => (lim () H hH).1)
  have scalePSD : ((2:ℝ) • V).PosSemidef := by
    rw [show (2:ℝ) • V = V+V by rw [← two_smul ℝ V]]
    exact pd.posSemidef.add pd.posSemidef
  have scalar (H : ℝ) (hH : 0<H) : θ⁻¹ • ((2:ℝ) • V) = q • 1 ∧
      Tendsto (signedJumpPolygonLawOn (d := d) a ha H) atTop (𝓝 (linearBrownianLaw H hH (Real.sqrt q • 1))) := by
    let J := max 1 H / θ + 1
    have fit : max 1 H / θ < J := lt_add_of_pos_right _ zero_lt_one
    have hJ : 0<J := (div_pos (lt_max_of_lt_left zero_lt_one) θ0).trans fit
    exact identify H J hH hJ fit _ scalePSD (ticks J hJ)
  have signedEq := (scalar 1 zero_lt_one).1
  have paddedEq : (θ/2)⁻¹ • V = q • 1 := by
    rw [← signedEq,smul_smul,inv_div,mul_comm,div_eq_mul_inv]
  refine ⟨green,transient,q,θ,θ0,θ1,pclk,sclk,lo,hi,one,err,V,pd,paddedEq,signedEq,?_⟩
  intro H hH
  obtain ⟨prop,jump⟩ := lim () H hH
  have q0 : 0≤q := le_trans (by positivity) lo
  rw [sameRate,paddedEq,jumpBrownianLaw,scalar_brownian_root q q0] at jump
  exact ⟨prop,ticks H hH,jump,(scalar H hH).2⟩

end ORRW.FreshLatticeSymmetry.NN
