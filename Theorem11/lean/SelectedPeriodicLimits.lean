import SelectedHorizons
import ManuscriptPeriodicHalfLine
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology Matrix

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum JumpClock ORRW.ControllerWindowPredicates
open ORRW.ClippedJumpClock ORRW.JumpClockTimeChange ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.Coupling.Levy ORRW.BrownianCovarianceContinuity

local instance (d : ℕ) : MeasurableSpace (HalfLine.Path (Fin d → ℝ)) := borel _
local instance (d : ℕ) : BorelSpace (HalfLine.Path (Fin d → ℝ)) := ⟨rfl⟩
local instance (H : ℝ) (d : ℕ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) (d : ℕ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

theorem periodic_green_and_compact_limits_of_selected_child {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table) (lat : LatticeTable Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j)
    (child : SelectedChild Γ.table G.root) :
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
  obtain ⟨W,inv,_,K,a₁,_,hK,half,lt₁,go⟩ := selected_green_and_clock Γ G hd lat child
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

theorem periodic_vertex_green_and_compact_limit_of_selected_child {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table) (lat : LatticeTable Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j)
    (child : SelectedChild Γ.table G.root) :
    ∃ (aG K : ℝ), 0 < aG ∧ aG < 1 ∧ 0 < K ∧ ∀ a : ℝ, aG ≤ a → ∀ ha : a ≤ 1,
      let α := ENNReal.ofReal a
      let hα : α ≤ 1 := by simpa [α] using ENNReal.ofReal_le_ofReal ha
      let ν := tickLaw I (Fin (2*Γ.Δ)) α hα
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × I) (M : Marks (Cell d) I) x,
        (∑' k, μ {ω | (markedJumpVertex Γ.table v M ω k).1=x}) ≤
          ENNReal.ofReal ((a^M.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v M, ∀ᵐ ω ∂μ, ∀ z, {k | markedJumpVertex Γ.table v M ω k=z}.Finite) ∧
      ∃ Sigma : Matrix (Fin d) (Fin d) ℝ, Sigma.PosDef ∧ ∀ (v : Cell d × I) (H : ℝ) (hH : 0 < H),
        Tendsto (vertexJumpPolygonLaw Γ.table v ν H) atTop (𝓝 (jumpBrownianLaw H hH Sigma)) := by
  obtain ⟨c, K, half, lt, hK, go⟩ := periodic_green_and_compact_limits_of_selected_child
    Γ G hd connected lat undirected child
  have fin : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top lt.le
  have pos := ENNReal.toReal_pos ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le half).ne' fin
  refine ⟨c.toReal, K, pos, ?_, hK, ?_⟩
  · simpa using (ENNReal.toReal_lt_toReal fin ENNReal.one_ne_top).mpr lt
  intro a low ha α hα ν μ
  have close : c ≤ α := by
    rw [← ENNReal.ofReal_toReal fin]
    exact ENNReal.ofReal_le_ofReal low
  obtain ⟨green, transient, V, θ, _, _, pd, limits⟩ := go α hα close
  refine ⟨?_, transient, θ⁻¹ • V, pd, ?_⟩
  · simpa only [α, ENNReal.toReal_ofReal (pos.le.trans low)] using green
  · intro v H hH
    rw [funext (vertexJumpPolygonLaw_eq Γ.table v ν H)]
    exact (limits v.2 H hH).2

theorem periodic_vertex_green_and_halfLine_limit_of_selected_child {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table) (lat : LatticeTable Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j)
    (child : SelectedChild Γ.table G.root) :
    ∃ (aG K : ℝ), 0 < aG ∧ aG < 1 ∧ 0 < K ∧ ∀ a : ℝ, aG ≤ a → ∀ ha : a ≤ 1,
      let α := ENNReal.ofReal a
      let hα : α ≤ 1 := by simpa [α] using ENNReal.ofReal_le_ofReal ha
      let ν := tickLaw I (Fin (2*Γ.Δ)) α hα
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × I) (M : Marks (Cell d) I) x,
        (∑' k, μ {ω | (markedJumpVertex Γ.table v M ω k).1=x}) ≤
          ENNReal.ofReal ((a^M.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v M, ∀ᵐ ω ∂μ, ∀ z, {k | markedJumpVertex Γ.table v M ω k=z}.Finite) ∧
      ∃ Sigma : Matrix (Fin d) (Fin d) ℝ, Sigma.PosDef ∧ ∀ (v : Cell d × I),
        Tendsto (vertexJumpHalfLaw Γ.table v ν) atTop (𝓝 (jumpBrownianHalfLaw Sigma)) := by
  obtain ⟨aG, K, hpos, hlt, hK, hgo⟩ :=
    periodic_vertex_green_and_compact_limit_of_selected_child
      Γ G hd connected lat undirected child
  refine ⟨aG, K, hpos, hlt, hK, ?_⟩
  intro a low ha α hα ν μ
  obtain ⟨green, transient, Sigma, pd, limits⟩ := hgo a low ha
  refine ⟨green, transient, Sigma, pd, ?_⟩
  intro v
  apply HalfLine.tendsto_of_restriction_laws
  intro N
  have hN : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  simpa only [restrict_vertexJumpHalfLaw, restrict_jumpBrownianHalfLaw Sigma _ hN] using
    limits v (N + 1 : ℕ) hN

end ORRW.Theorem11.Coupling

namespace ORRW.ManuscriptGeometry
open ORRW.Theorem11.Coupling ORRW.Theorem11.JumpClock ORRW.Theorem11.ProposalArrays
open ORRW.Theorem11.PathMaximum ORRW.ControllerWindowPredicates ORRW.ClippedJumpClock
open ORRW.JumpClockTimeChange ORRW.FreshLatticeSymmetry.NN

variable {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

local instance : MeasurableSpace (HalfLine.Path (Fin d → ℝ)) := borel _
local instance : BorelSpace (HalfLine.Path (Fin d → ℝ)) := ⟨rfl⟩

/-- General periodic manuscript geometry, including nonorthogonal symmetries
with type-dependent shifts. Geometry and all table hypotheses are internal.
The conclusion holds even for all real cell translates, hence for each
manuscript integer starting vertex. -/
theorem manuscript_periodic_green_and_halfLine_of_selected_child [Fintype F]
    (G : ManuscriptGraph d I) (hd : 4 ≤ d) (S : SymmetryFamily G F)
    (child : let Γ := G.periodic (by omega)
             letI : NeZero (2*Γ.Δ) := ⟨G.padded_nonzero (by omega)⟩
             SelectedChild (G.periodic (by omega)).table (G.geometry (by omega) S).root) :
    let Γ := G.periodic (by omega)
    letI : NeZero (2*Γ.Δ) := ⟨G.padded_nonzero (by omega)⟩
    ∃ (aG K : ℝ), 0 < aG ∧ aG < 1 ∧ 0 < K ∧ ∀ a : ℝ, aG ≤ a → ∀ ha : a ≤ 1,
      let α := ENNReal.ofReal a
      let hα : α ≤ 1 := by simpa [α] using ENNReal.ofReal_le_ofReal ha
      let ν := tickLaw I (Fin (2*Γ.Δ)) α hα
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × I) (M : Marks (Cell d) I) x,
        (∑' k, μ {ω | (markedJumpVertex Γ.table v M ω k).1=x}) ≤
          ENNReal.ofReal ((a^M.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v M, ∀ᵐ ω ∂μ, ∀ z, {k | markedJumpVertex Γ.table v M ω k=z}.Finite) ∧
      ∃ Sigma : Matrix (Fin d) (Fin d) ℝ, Sigma.PosDef ∧ ∀ (v : Cell d × I),
        Tendsto (vertexJumpHalfLaw Γ.table v ν) atTop (𝓝 (jumpBrownianHalfLaw Sigma)) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  exact periodic_vertex_green_and_halfLine_limit_of_selected_child Γ
    (G.geometry (by omega) S) hd (G.latticeConnected (by omega))
    (G.latticeTable (by omega)) (G.reverse_nbr (by omega))
    child

end ORRW.ManuscriptGeometry
