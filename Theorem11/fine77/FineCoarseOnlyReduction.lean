import FineContinuationClosure
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock


/-- Only the coarse trial is still needed. Its weight and the lower
bound for Q can be selected after the coordinate change. The threshold
for the fine clearance may depend on the selected mesh. -/
def CoarseOnlyReduction {T : Table (Cell d) I L} (G : Geometry F T) (s : Family.TrialScalars) (P : Prop) : Prop :=
    ∃ esc : ℝ, 0 < esc ∧
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∃ u n, u < 1 ∧ InitialSpectrum S G.root u n ∧
    ∀ p : ℝ,
    p ∈ Ioc (0:ℝ) 1 →
    ∀ Qmin : ℕ, ∃ g : Mesh d, Qmin ≤ g.Q ∧ s.A₀ ≤ 4*(g.Q:ℝ)^2 ∧ 1 ≤ g.k₀ ∧ 1 ≤ g.k₁ ∧
    Family.CountsFit g s esc p (returnFactor d g.δ) ∧
    ∀ (Cv Dmin : ℝ), max 153600 (Family.spendFloor g) ≤ Cv →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∃ b : f.WeightConstants,
      b.c₀ = s.c₀ ∧ b.H = s.H ∧ b.C = s.C ∧ b.c = s.c ∧
      b.escape = (fun _ => esc) ∧ b.factor = Family.trialFactor f.g p (returnFactor d g.δ) ∧
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∃ Dfloor : ℝ, 500 ≤ Dfloor ∧
    ∀ (D₁ : ℝ) (Tmin : ℕ), Dfloor ≤ D₁ →
    ∃ par : FineEscapeParams, par.D₁ = D₁ ∧ max 1 Tmin ≤ par.T₁ ∧ Family.FineFit d f.g.k₁ par ∧
    (f.CoarseContinuation S G.root R0 b s.A₀ (geometryInNewCoordinates G W inv).step par → P)

set_option maxHeartbeats 1900000 in
/-- Eliminate the fine obligation from an existing reduction without
changing its conclusion or requiring estimates in every coordinate system. -/
theorem FirstReturnReduction.coarse_only {T : Table (Cell d) I L}
    {G : Geometry F T} {s : Family.TrialScalars} {P : Prop}
    (reduction : FirstReturnReduction G s P) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (rate : PositiveRateTable T) (visits : s.c₀ ≤ 1/50) :
    CoarseOnlyReduction G s P := by
  obtain ⟨esc,ep,W,inv,u,n,lt,spec,go⟩ := reduction
  let S := changeCoordinates W T
  let Gw := geometryInNewCoordinates G W inv
  have nl : ∀ i l, T i l ≠ some (0,i) :=
    fun i l h => rate.loopFree i l 0 i h rfl
  have step := tick_step_of_edge S Gw.step Gw.step_nonneg Gw.edge
  refine ⟨esc,ep,W,inv,u,n,lt,spec,?_⟩
  intro p hp Qmin
  obtain ⟨g,large,fit,k,k',counts,choose⟩ :=
    go p (returnFactor d) hp (fun δ _ => returnFactor_range d δ) Qmin
  refine ⟨g,large,fit,k,k',counts,?_⟩
  intro Cv Dmin high
  obtain ⟨f,grid,coord,hcv,dl,larger,b,h₀,hH,hC,hc,he,hf,R0,pr,params⟩ :=
    choose Cv Dmin high
  have lat : TableInLattice S f.e := by
    rw [coord]
    exact tableInLattice_changeCoordinates T hlat W inv
  have cv : 0 < f.Cv := by
    rw [hcv]
    exact (Family.spendFloor_pos g).trans_le ((le_max_right ..).trans high)
  obtain ⟨D,lo,leg⟩ := f.fine_first_continuation (I:=I) (L:=L) (F:=F) hd
  refine ⟨f,grid,coord,hcv,dl,larger,b,h₀,hH,hC,hc,he,hf,R0,pr,D,lo,?_⟩
  intro D₁ Tmin far
  obtain ⟨par,dist,time,ok,finish⟩ := params D₁ (max 1 Tmin) (by linarith)
  refine ⟨par,dist,time,ok,?_⟩
  intro coarse
  apply finish coarse
  exact leg par (by rwa [dist]) ((le_max_left ..).trans time) Gw
    (noLoop_changeCoordinates T nl W inv)
    (holdHalf_changeCoordinates T W (holdHalf_of_positiveRate rate))
    step lat cv R0 b s.A₀ (by rwa [h₀]) (fun t => by
      rw [hf]
      change returnFactor d g.δ = returnFactor d f.g.δ
      rw [grid])

theorem reduce_to_coarse_only [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) {P : Prop} (finish : SelectedChild T G.root → P) :
    CoarseOnlyReduction G (Family.crossingScalars d hd) P :=
  (reduce_to_first_returns G hd hlat connected rv rate finish).coarse_only hd hlat rate le_rfl

end ORRW.Theorem11.Coupling
