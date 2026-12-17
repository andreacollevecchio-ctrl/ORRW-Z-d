import FirstReturnReduction
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology Matrix

namespace ORRW.ManuscriptGeometry
open ORRW.Theorem11.Coupling ORRW.Theorem11.JumpClock ORRW.Theorem11.ProposalArrays
open ORRW.Theorem11.PathMaximum ORRW.ControllerWindowPredicates ORRW.ClippedJumpClock
open ORRW.JumpClockTimeChange ORRW.FreshLatticeSymmetry.NN

variable {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

local instance : MeasurableSpace (HalfLine.Path (Fin d → ℝ)) := borel _
local instance : BorelSpace (HalfLine.Path (Fin d → ℝ)) := ⟨rfl⟩

/-- Reduction for periodic manuscript graphs. The analytic implication
in FirstReturnReduction must still be supplied at the selected parameters. -/
theorem manuscript_periodic_first_return_reduction [Fintype F]
    (G : ManuscriptGraph d I) (hd : 4 ≤ d) (S : SymmetryFamily G F) :
    let Γ := G.periodic (by omega)
    letI : NeZero (2*Γ.Δ) := ⟨G.padded_nonzero (by omega)⟩
    FirstReturnReduction (G.geometry (by omega) S) (OuterEntrance.Family.crossingScalars d hd) (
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
        Tendsto (vertexJumpHalfLaw Γ.table v ν) atTop (𝓝 (jumpBrownianHalfLaw Sigma))) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  exact reduce_to_first_returns (G.geometry (by omega) S) hd (G.latticeTable (by omega))
    (G.latticeConnected (by omega)) (periodicReversal Γ (G.reverse_nbr (by omega)))
    Γ.positiveRate (manuscript_periodic_green_and_halfLine_of_selected_child G hd S)

end ORRW.ManuscriptGeometry

namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum
open ORRW.ClippedJumpClock ORRW.JumpClockTimeChange
local instance (d : ℕ) : MeasurableSpace (HalfLine.Path (Fin d → ℝ)) := borel _
local instance (d : ℕ) : BorelSpace (HalfLine.Path (Fin d → ℝ)) := ⟨rfl⟩

/-- The scalar covariance, both genuine clocks and the uniform error term
are part of a single conditional conclusion for each dimension. -/
theorem nearest_genuine_first_return_reduction (d : ℕ) (hd : 4 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    ∃ G : Geometry Unit Γ.table, FirstReturnReduction G (OuterEntrance.Family.crossingScalars d hd) (
    ∃ (aG K D : ℝ), 0 < aG ∧ aG < 1 ∧ 0 < K ∧ 0 ≤ D ∧ ∀ a : ℝ, aG ≤ a → ∀ ha : a ≤ 1,
      let α := ENNReal.ofReal a
      let hα : α ≤ 1 := by simpa [α] using ENNReal.ofReal_le_ofReal ha
      let ν := tickLaw Unit (Fin (2*Γ.Δ)) α hα
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × Unit) (M : Marks (Cell d) Unit) x,
        (∑' k, μ {ω | (markedJumpVertex Γ.table v M ω k).1=x}) ≤
          ENNReal.ofReal ((a^M.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v M, ∀ᵐ ω ∂μ, ∀ z, {k | markedJumpVertex Γ.table v M ω k=z}.Finite) ∧
      ∃ σ : ℝ, 0 < σ ∧ 0.9/d ≤ σ^2 ∧ σ^2 ≤ 1.1/d ∧ (a=1 → σ^2=1/(d:ℝ)) ∧
        (σ^2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
        (∀ n : ℕ, 1 ≤ n → ∀ j : Fin d,
          |(∫ ω, (W d n ω j)^2 ∂law d α hα) - n*σ^2| ≤ D*(n:ℝ)^(0.56:ℝ)) ∧
        (∀ v, Tendsto (vertexJumpHalfLaw Γ.table v ν) atTop (𝓝 (jumpBrownianHalfLaw (σ^2 • 1)))) ∧
        Tendsto (signedJumpHalfLaw (d := d) α hα) atTop (𝓝 (jumpBrownianHalfLaw (σ^2 • 1)))) := by
  letI : NeZero d := ⟨by omega⟩
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  obtain ⟨G⟩ := direction_clock_geometry (cellEmbedding d) (cellEmbedding_injective d)
  refine ⟨G,reduce_to_first_returns G hd (direction_graph_lattice d) (direction_graph_connected d)
    (periodicReversal Γ (direction_graph_undirected (cellEmbedding d) (cellEmbedding_injective d)))
    Γ.positiveRate ?_⟩
  exact nearest_green_and_genuine_halfLine_of_selected_child d hd

end ORRW.FreshLatticeSymmetry.NN
