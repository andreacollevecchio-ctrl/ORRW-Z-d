import ManuscriptChildInduction
import PeriodicVertexHalfLineLimit

/-! The graph-to-geometry bridge applied to the checked periodic half-line
theorem. The outstanding child-policy induction is the only substantive
probabilistic hypothesis. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology Matrix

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
theorem manuscript_periodic_green_and_halfLine_of_child_induction [Fintype F]
    (G : ManuscriptGraph d I) (hd : 4 ≤ d) (S : SymmetryFamily G F)
    (child : manuscriptChildInduction G (by omega)) :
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
  obtain ⟨A,Cv,Kc,R0,hA,hAC,hKc,near⟩ := child
  exact periodic_vertex_green_and_halfLine_limit_of_child_step Γ
    (G.geometry (by omega) S) hd (G.latticeConnected (by omega))
    (G.latticeTable (by omega)) (G.reverse_nbr (by omega))
    A Cv Kc hA hAC hKc R0 near

end ORRW.ManuscriptGeometry
