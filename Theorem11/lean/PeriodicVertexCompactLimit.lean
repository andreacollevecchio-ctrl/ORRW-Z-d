import PeriodicCompactPathLimits

/-! # Centered genuine-jump paths from arbitrary periodic vertices -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology Matrix
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock ORRW.ControllerWindowPredicates
open ORRW.ClippedJumpClock ORRW.JumpClockTimeChange ORRW.FreshLatticeSymmetry.NN

variable {d : ℕ} {I L : Type*}
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

/-- On the same row stream, translating a fresh start translates each jump vertex,
including its cell, while retaining its type and the genuine-jump clock. -/
theorem freshJumpVertex_translate_start (T : Table (Cell d) I L) (v : Cell d × I)
    (ω : ℕ → Rows I L) (k : ℕ) :
    freshJumpVertex T v ω k =
      (v.1 + (freshJumpVertex T (0,v.2) ω k).1, (freshJumpVertex T (0,v.2) ω k).2) := by
  let rows := fun t => List.ofFn (fun j : Fin t => ω j)
  have start : (v.1,v.2,(∅ : Marks (Cell d) I)) = translate v.1 (0,v.2,∅) := by
    simp [translate]
  have counts : (fun t => (jumpCount T (v.1,v.2,∅) (rows t) : ℝ)) =
      fun t => (jumpCount T (0,v.2,∅) (rows t) : ℝ) := by
    funext t
    rw [start, jumpCount_translate]
  change vertex (run T (v.1,v.2,∅) (rows (invClock _ k))) = _
  rw [counts, start, translatedRun]
  rfl

/-- Polygon with mesh values given by the centered, fresh genuine-jump vertices. -/
noncomputable def vertexJumpPolygon (T : Table (Cell d) I L) (v : Cell d × I)
    (H : ℝ) (n : ℕ) (ω : ℕ → Rows I L) : C(Interval H, Fin d → ℝ) :=
  polygon H (ORRW.ClippedJumpClock.scale n) n
    (fun k => cellCoordinates d ((freshJumpVertex T v ω k).1 - v.1))

theorem vertexJumpPolygon_apply (T : Table (Cell d) I L) (v : Cell d × I)
    (H : ℝ) (n : ℕ) (ω : ℕ → Rows I L) (t : Interval H) :
    let s := n * (t : ℝ)
    let k := ⌊s⌋₊
    let u := s - k
    let X := fun j => cellCoordinates d ((freshJumpVertex T v ω j).1 - v.1)
    vertexJumpPolygon T v H n ω t = (Real.sqrt n)⁻¹ • ((1-u) • X k + u • X (k+1)) := by
  dsimp only
  unfold vertexJumpPolygon polygon
  dsimp only [ContinuousMap.coe_mk]
  rw [interp_eval _ _ (mul_nonneg (Nat.cast_nonneg n) t.2.1) (grid_covers n t)]
  rfl

/-- Identify the full polygon sample by sample with the inverse-clock polygon at cell zero. -/
theorem vertexJumpPolygon_eq_inverse_clock (T : Table (Cell d) I L) (v : Cell d × I)
    (H : ℝ) (n : ℕ) (ω : ℕ → Rows I L) :
    vertexJumpPolygon T v H n ω =
      polygon H (ORRW.ClippedJumpClock.scale n) n
        (tickPos T v.2 (fun j w => w j) (cellCoordinates d) (fun _ => 0) ω ∘
          invClock (fun t => countAt T v.2 (fun j w => w j) t ω)) := by
  apply congrArg (polygon H (ORRW.ClippedJumpClock.scale n) n)
  funext k
  rw [freshJumpVertex_translate_start T v ω k]
  simp only [add_sub_cancel_left, Function.comp_apply, tickPos, position, add_zero]
  rfl

section Law
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

theorem measurable_vertexJumpPolygon (T : Table (Cell d) I L) (v : Cell d × I) (H : ℝ) (n : ℕ) :
    Measurable (vertexJumpPolygon T v H n) := by
  let row := fun (k : ℕ) (ω : ℕ → Rows I L) => ω k
  have mr (k : ℕ) : Measurable (row k) := measurable_pi_apply k
  have posMeas := measurable_tickPos T v.2 row (cellCoordinates d) (fun _ => 0) mr
  have countMeas := countAt_measurable T v.2 row mr
  have polygonMeas := measurable_jumpPolygon posMeas countMeas H n
  rw [funext (vertexJumpPolygon_eq_inverse_clock T v H n)]
  exact polygonMeas

noncomputable def vertexJumpPolygonLaw (T : Table (Cell d) I L) (v : Cell d × I)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (H : ℝ) (n : ℕ) :
    ProbabilityMeasure C(Interval H, Fin d → ℝ) :=
  lawOf (Measure.infinitePi (fun _ : ℕ => ν)) (measurable_vertexJumpPolygon T v H n)

/-- Exact equality of the finite-scale centered path laws. -/
theorem vertexJumpPolygonLaw_eq (T : Table (Cell d) I L) (v : Cell d × I)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (H : ℝ) (n : ℕ) :
    vertexJumpPolygonLaw T v ν H n = genuineCellPolygonLaw T v.2 ν H n := by
  apply Subtype.ext
  exact congrArg (fun f => Measure.map f (Measure.infinitePi (fun _ : ℕ => ν)))
    (funext (vertexJumpPolygon_eq_inverse_clock T v H n))

end Law

/-- One real cutoff and Green constant for all starts. At fixed reinforcement the
positive definite covariance works for every starting vertex and compact horizon. -/
theorem periodic_vertex_green_and_compact_limit_of_child_step {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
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
      ∃ Sigma : Matrix (Fin d) (Fin d) ℝ, Sigma.PosDef ∧ ∀ (v : Cell d × I) (H : ℝ) (hH : 0 < H),
        Tendsto (vertexJumpPolygonLaw Γ.table v ν H) atTop (𝓝 (jumpBrownianLaw H hH Sigma)) := by
  obtain ⟨c, K, half, lt, hK, go⟩ := periodic_green_and_compact_limits_of_child_step
    Γ G hd connected lat undirected A Cv Kc hA hAC hKc R0 near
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

end ORRW.Theorem11.Coupling
