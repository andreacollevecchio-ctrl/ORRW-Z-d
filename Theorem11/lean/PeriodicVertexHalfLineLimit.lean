import PeriodicVertexCompactLimit
import HalfLineCompactPolygon
import HalfLinePathLaw
import HalfLineBrownianRestriction

/-! The fresh genuine-jump paths and Brownian paths on the half-line. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology Matrix

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum JumpClock ORRW.ControllerWindowPredicates
open ORRW.ClippedJumpClock ORRW.JumpClockTimeChange ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.Coupling.Levy ORRW.BrownianCovarianceContinuity

variable {d : ℕ} {I L : Type*}

local instance : MeasurableSpace (HalfLine.Path (Fin d → ℝ)) := borel _
local instance : BorelSpace (HalfLine.Path (Fin d → ℝ)) := ⟨rfl⟩
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

/-- Interpolate on the entire half-line using the very same fresh genuine-jump
vertices as the compact polygon. The floor discontinuities cancel by the
checked local hat-function interpolation identity. -/
noncomputable def vertexJumpHalfPath (T : Table (Cell d) I L) (v : Cell d × I)
    (n : ℕ) (ω : ℕ → Rows I L) : HalfLine.Path (Fin d → ℝ) :=
  HalfLine.polygon (Real.sqrt n)⁻¹ n
    (fun k => cellCoordinates d ((freshJumpVertex T v ω k).1 - v.1))

theorem vertexJumpHalfPath_apply (T : Table (Cell d) I L) (v : Cell d × I)
    (n : ℕ) (ω : ℕ → Rows I L) (t : HalfLine.Time) :
    let s := (n : ℝ) * t.1
    let k := ⌊s⌋₊
    let u := s - k
    let X := fun j => cellCoordinates d ((freshJumpVertex T v ω j).1 - v.1)
    vertexJumpHalfPath T v n ω t =
      (Real.sqrt n)⁻¹ • ((1-u) • X k + u • X (k+1)) := rfl

theorem vertexJumpHalfPath_mesh (T : Table (Cell d) I L) (v : Cell d × I)
    (n : ℕ) (hn : 1 ≤ n) (ω : ℕ → Rows I L) (k : ℕ) :
    vertexJumpHalfPath T v n ω
      ⟨(k : ℝ) / n, by change 0 ≤ (k : ℝ) / n; positivity⟩ =
      (Real.sqrt n)⁻¹ • cellCoordinates d ((freshJumpVertex T v ω k).1 - v.1) :=
  HalfLine.polygon_mesh _ n hn _ k

/-- All compact restrictions coincide pathwise (no exceptional sample set). -/
theorem restrict_vertexJumpHalfPath (T : Table (Cell d) I L) (v : Cell d × I)
    (n : ℕ) (ω : ℕ → Rows I L) (H : ℝ) :
    HalfLine.restrict H (vertexJumpHalfPath T v n ω) = vertexJumpPolygon T v H n ω := by
  exact HalfLine.restrict_polygon H (Real.sqrt n)⁻¹ n
    (fun k => cellCoordinates d ((freshJumpVertex T v ω k).1 - v.1))

section WalkLaw
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

theorem measurable_vertexJumpHalfPath (T : Table (Cell d) I L) (v : Cell d × I) (n : ℕ) :
    Measurable (vertexJumpHalfPath T v n) := by
  apply HalfLine.measurable_of_restrictions
  intro H
  have eq : HalfLine.restrict (E := Fin d → ℝ) (H + 1 : ℕ) ∘ vertexJumpHalfPath T v n =
      vertexJumpPolygon T v (H + 1 : ℕ) n :=
    funext (fun ω => restrict_vertexJumpHalfPath T v n ω _)
  rw [eq]
  exact measurable_vertexJumpPolygon T v _ n

noncomputable def vertexJumpHalfLaw (T : Table (Cell d) I L) (v : Cell d × I)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (n : ℕ) :
    ProbabilityMeasure (HalfLine.Path (Fin d → ℝ)) :=
  HalfLine.pathLaw (Measure.infinitePi (fun _ : ℕ => ν))
    (vertexJumpHalfPath T v n) (measurable_vertexJumpHalfPath T v n)

theorem restrict_vertexJumpHalfLaw (T : Table (Cell d) I L) (v : Cell d × I)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (n : ℕ) (H : ℝ) :
    HalfLine.restrictLaw H (vertexJumpHalfLaw T v ν n) = vertexJumpPolygonLaw T v ν H n := by
  exact HalfLine.restrict_pathLaw (Measure.infinitePi (fun _ : ℕ => ν))
    (vertexJumpHalfPath T v n) (measurable_vertexJumpHalfPath T v n) H
    (vertexJumpPolygon T v H n) (measurable_vertexJumpPolygon T v H n)
    (fun ω => restrict_vertexJumpHalfPath T v n ω H)

end WalkLaw

theorem periodic_vertex_green_and_halfLine_limit_of_child_step {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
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
    periodic_vertex_green_and_compact_limit_of_child_step
      Γ G hd connected lat undirected A Cv Kc hA hAC hKc R0 near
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
