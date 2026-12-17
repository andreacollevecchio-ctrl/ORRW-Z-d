import CoordinateProposalSpectrum

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology Matrix
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock ORRW.ControllerWindowPredicates
open ORRW.ClippedJumpClock ORRW.JumpClockTimeChange ORRW.FreshLatticeSymmetry.NN
local instance (H : ℝ) (d : ℕ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) (d : ℕ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

/-- Law of the interpolated, inverse-clock-sampled cell displacement of the fresh walk. -/
noncomputable def genuineCellPolygonLaw {d : ℕ} {I L : Type*} [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L) (i : I)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (H : ℝ) (n : ℕ) :
    ProbabilityMeasure C(Interval H, Fin d → ℝ) :=
  lawOf (Measure.infinitePi (fun _ : ℕ => ν)) (measurable_jumpPolygon
    (measurable_tickPos T i (fun k ω => ω k) (cellCoordinates d) (fun _ => 0) (fun k => measurable_pi_apply k))
    (countAt_measurable T i (fun k ω => ω k) (fun k => measurable_pi_apply k)) H n)

/-- A single cutoff for the marked Green bound, transience, and the compact-interval
proposal and genuine-jump limits. The child-policy induction is an explicit premise. -/
theorem periodic_green_and_compact_limits_of_child_step {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table) (lat : LatticeTable Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j)
    (A Cv Kc : ℝ) (hA : 153600 ≤ A) (hAC : A ≤ Cv) (hKc : 0 ≤ Kc) (R0 : ℕ)
    (near : ∀ (W : Matrix (Fin d) (Fin d) ℝ), IsUnit W.det → ∀ C : ℝ, 0 < C →
      ∃ a₁ : ℝ≥0∞, a₁ < 1 ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        ∀ R ≥ R0,
          (∀ r ≥ R0, r < R → ChildData S a ha Cv (Pstar d) Kc r) →
          (∀ m ≤ 4*R^2, SpliceStage S ν m ∧ GreenBound S a ha C m) →
          ChildData S a ha Cv (Pstar d) Kc R) :
    ∃ (a₀ : ℝ≥0∞) (K : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0<K ∧ ∀ a (ha : a≤1), a₀≤a →
      let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × I) (M : Marks (Cell d) I) x,
        (∑' k, μ {ω | (markedJumpVertex Γ.table v M ω k).1=x}) ≤
        ENNReal.ofReal ((a.toReal^M.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v M, ∀ᵐ ω ∂μ, ∀ z, {k | markedJumpVertex Γ.table v M ω k=z}.Finite) ∧
      ∃ (V : Matrix (Fin d) (Fin d) ℝ) (θ : ℝ), V.PosDef ∧ CommonJumpRate Γ.table ν θ ∧
        (θ⁻¹ • V).PosDef ∧ ∀ (i : I) (H : ℝ) (hH : 0<H),
        Tendsto (proposalPolygonLaw Γ.table i ν H) atTop (𝓝 (jumpBrownianLaw H hH V)) ∧
        Tendsto (genuineCellPolygonLaw Γ.table i ν H) atTop (𝓝 (jumpBrownianLaw H hH (θ⁻¹ • V))) := by
  obtain ⟨W,inv,b,assemble⟩ := periodic_marked_green_and_clock_of_child_step Γ G hd connected lat
    undirected A Cv Kc hA hAC hKc R0 near
  obtain ⟨_,K,a₁,_,hK,half,lt₁,go⟩ := assemble b le_rfl
  obtain ⟨rev,rt,rd⟩ := periodic_reverse_labels Γ undirected
  obtain ⟨a₂,lt₂,pos⟩ := positive_proposal_covariance_near_one G connected rev rt rd W inv
  refine ⟨max a₁ a₂,K,half.trans (le_max_left ..),max_lt lt₁ lt₂,hK,?_⟩
  intro a ha aa ν μ
  have low := (le_max_left ..).trans aa
  obtain ⟨st,⟨θ,_,_,clock⟩,green,transient⟩ := go a ha low
  let S := changeCoordinates W Γ.table
  have stages (n) : SpliceStage S ν n := (st n).1
  obtain ⟨Q,psd,conv,lim⟩ := proposal_polygon_limit_of_stages (geometryInNewCoordinates G W inv)
    ha (half.trans low) stages
  have pd := pos a ha ((le_max_right ..).trans aa) stages Q psd conv
  let V := W⁻¹*Q*W⁻¹ᵀ
  have vp : V.PosDef := ORRW.ProposalClockInvariance.tick_covariance_posdef Q W⁻¹ pd
    (Matrix.isUnit_nonsing_inv_det_iff.mpr inv)
  have walk (i : I) (H : ℝ) (hH : 0<H) : Tendsto (proposalPolygonLaw Γ.table i ν H) atTop
      (𝓝 (jumpBrownianLaw H hH V)) :=
    original_proposal_limit_of_coordinate_limit Γ.table W inv ν i hH Q psd (lim i H hH)
  refine ⟨green,transient,V,θ,vp,clock,jump_covariance_posdef V vp θ clock.1,?_⟩
  intro i H hH
  refine ⟨walk i H hH,?_⟩
  let J := H/θ+1
  have fit : H/θ<J := lt_add_of_pos_right _ zero_lt_one
  have hJ := (div_pos hH clock.1).trans fit
  exact compact_jump_limit_of_common_rate Γ.table i (cellCoordinates d) (fun _ => 0) ν θ clock
    H J hH fit V vp.posSemidef (walk i J hJ)

end ORRW.Theorem11.Coupling
