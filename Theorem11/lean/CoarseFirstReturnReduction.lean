import FirstReturnReduction
import CoarseMarkedContinuation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock


/-- Direct specialization at the selected coordinates and parameters.
Only the coarse projection of trialFactor is used. -/
theorem OuterEntrance.Family.coarse_in_selected_coordinates
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (rate : PositiveRateTable T)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (f : Family d) (coord : f.e = matrixCellEquiv W inv)
    (R0 : ℕ) (b : f.WeightConstants) {q : ℝ}
    (cost : b.c₀ = (Family.crossingScalars d hd).c₀)
    (factor : b.factor = Family.trialFactor f.g (1/2) q) (par : FineEscapeParams) :
    let S := changeCoordinates W T
    let s := Family.crossingScalars d hd
    f.CoarseContinuation S G.root R0 b s.A₀ (geometryInNewCoordinates G W inv).step par := by
  intro S s
  let Gw := geometryInNewCoordinates G W inv
  have nl : ∀ i l, T i l ≠ some (0,i) :=
    fun i l h => rate.loopFree i l 0 i h rfl
  have lat : TableInLattice S f.e := by
    rw [coord]
    exact tableInLattice_changeCoordinates T hlat W inv
  have half : b.factor none = 1/2 := by rw [factor]; rfl
  exact f.coarse_continuation (by omega) Gw (noLoop_changeCoordinates T nl W inv)
    (holdHalf_changeCoordinates T W (holdHalf_of_positiveRate rate))
    (tick_step_of_edge S Gw.step Gw.step_nonneg Gw.edge) lat R0 b s.A₀ par cost half

/-- The original selection order, fixing the coarse factor to one half
and leaving only the first-return input of the fine continuation. -/
def CoarseDischargedReduction {T : Table (Cell d) I L} (G : Geometry F T) (s : Family.TrialScalars) (P : Prop) : Prop :=
    ∃ esc : ℝ, 0 < esc ∧
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∃ u n, u < 1 ∧ InitialSpectrum S G.root u n ∧
    ∀ (q : ℝ → ℝ), (∀ δ ∈ Ioc (0:ℝ) 0.001, q δ ∈ Ioc (0:ℝ) 1) →
    ∀ Qmin : ℕ, ∃ g : Mesh d, Qmin ≤ g.Q ∧ s.A₀ ≤ 4*(g.Q:ℝ)^2 ∧ 1 ≤ g.k₀ ∧ 1 ≤ g.k₁ ∧
    Family.CountsFit g s esc (1/2) (q g.δ) ∧
    ∀ (Cv Dmin : ℝ), max 153600 (Family.spendFloor g) ≤ Cv →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∃ b : f.WeightConstants,
      b.c₀ = s.c₀ ∧ b.H = s.H ∧ b.C = s.C ∧ b.c = s.c ∧
      b.escape = (fun _ => esc) ∧ b.factor = Family.trialFactor f.g (1/2) (q g.δ) ∧
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∀ (D₁ : ℝ) (Tmin : ℕ), 1 ≤ D₁ →
    ∃ par : FineEscapeParams, par.D₁ = D₁ ∧ Tmin ≤ par.T₁ ∧ Family.FineFit d f.g.k₁ par ∧
    (f.FineFirstContinuation S G.root R0 b s.A₀ (geometryInNewCoordinates G W inv).step par → P)

set_option maxHeartbeats 2200000 in
/-- Application to the existing reduction. Every existential witness from
the reduction is returned unchanged, including the fine parameters. -/
theorem FirstReturnReduction.discharge_coarse {T : Table (Cell d) I L} (G : Geometry F T)
    (hd : 4 ≤ d) (hlat : LatticeTable T) (rate : PositiveRateTable T) {P : Prop}
    (given : FirstReturnReduction G (Family.crossingScalars d hd) P) :
    CoarseDischargedReduction G (Family.crossingScalars d hd) P := by
  obtain ⟨esc,ep,W,inv,u,n,ult,spec,selectMesh⟩ := given
  refine ⟨esc,ep,W,inv,u,n,ult,spec,?_⟩
  intro q hq Qmin
  obtain ⟨g,large,size,k₀,k₁,counts,selectFamily⟩ :=
    selectMesh (1/2) q (by constructor <;> norm_num) hq Qmin
  refine ⟨g,large,size,k₀,k₁,counts,?_⟩
  intro Cv Dmin high
  obtain ⟨f,grid,coord,cv,dl,lt,b,c₀,hH,hC,hc,he,hf,R0,pr,selectFine⟩ :=
    selectFamily Cv Dmin high
  refine ⟨f,grid,coord,cv,dl,lt,b,c₀,hH,hC,hc,he,hf,R0,pr,?_⟩
  intro D₁ Tmin hD
  obtain ⟨par,hpD,hT,fits,finish⟩ := selectFine D₁ Tmin hD
  exact ⟨par,hpD,hT,fits,finish (Family.coarse_in_selected_coordinates G hd hlat rate
    W inv f coord R0 b c₀ hf par)⟩

end ORRW.Theorem11.Coupling
