import SplitContinuationWork
import MarkedCrossingTransfer
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock


/-- The constants for tangent crossing have been fixed. Only the two
post-hit transfers remain, at common controller parameters and on the
coordinate system selected by the controller. -/
def ContinuationReduction {T : Table (Cell d) I L} (G : Geometry F T) (s : Family.TrialScalars) (P : Prop) : Prop :=
    ∃ esc : ℝ, 0 < esc ∧
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∃ u n, u < 1 ∧ InitialSpectrum S G.root u n ∧
    ∀ (p : ℝ) (q : ℝ → ℝ),
    p ∈ Ioc (0:ℝ) 1 → (∀ δ ∈ Ioc (0:ℝ) 0.001, q δ ∈ Ioc (0:ℝ) 1) →
    ∀ Qmin : ℕ, ∃ g : Mesh d, Qmin ≤ g.Q ∧ s.A₀ ≤ 4*(g.Q:ℝ)^2 ∧ 1 ≤ g.k₀ ∧ 1 ≤ g.k₁ ∧
    Family.CountsFit g s esc p (q g.δ) ∧
    ∀ (Cv Dmin : ℝ), max 153600 (Family.spendFloor g) ≤ Cv →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∃ b : f.WeightConstants,
      b.c₀ = s.c₀ ∧ b.H = s.H ∧ b.C = s.C ∧ b.c = s.c ∧
      b.escape = (fun _ => esc) ∧ b.factor = Family.trialFactor f.g p (q g.δ) ∧
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∀ (D₁ : ℝ) (Tmin : ℕ), 1 ≤ D₁ →
    ∃ par : FineEscapeParams, par.D₁ = D₁ ∧ Tmin ≤ par.T₁ ∧ Family.FineFit d f.g.k₁ par ∧
    (f.CoarseContinuation S G.root R0 b s.A₀ (geometryInNewCoordinates G W inv).step par →
      f.FineContinuation S G.root R0 b s.A₀ (geometryInNewCoordinates G W inv).step par → P)

variable {T : Table (Cell d) I L} {G : Geometry F T} {P : Prop}

theorem GateReduction.to_continuations (input : GateReduction G P) (hd : 4 ≤ d)
    (s : Family.TrialScalars) (h : Family.CrossingBudget d s.A₀ s.C s.c) :
    ContinuationReduction G s P := by
  obtain ⟨esc,ep,W,inv,u,n,ult,spec,go⟩ := input
  refine ⟨esc,ep,W,inv,u,n,ult,spec,?_⟩
  intro p q hp hq Qmin
  obtain ⟨g,large,size,k₀,k₁,fit,make⟩ := go s p q hp hq Qmin
  refine ⟨g,large,size,k₀,k₁,fit,?_⟩
  intro Cv Dmin floor
  obtain ⟨f,grid,coord,cap,dl,lt,b,h₀,hH,hC,hc,he,hf,R0,pr,choose⟩ := make Cv Dmin floor
  refine ⟨f,grid,coord,cap,dl,lt,b,h₀,hH,hC,hc,he,hf,R0,pr,?_⟩
  intro D₁ Tmin hD
  obtain ⟨par,dp,tp,fits,finish⟩ := choose D₁ Tmin hD
  refine ⟨par,dp,tp,fits,?_⟩
  intro coarse fine
  exact finish ((f.gate_work_iff_continuations _ _ _ _ _ _ _ hd (by rwa [hC,hc])).mpr
    ⟨coarse,fine⟩)

/-- A concrete choice using only the dimension. -/
theorem GateReduction.at_crossing_scalars (input : GateReduction G P) (hd : 4 ≤ d) :
    ContinuationReduction G (Family.crossingScalars d hd) P :=
  input.to_continuations hd _ (Family.crossingScalars_budget hd)

theorem reduce_to_continuations [Fintype F] [DecidableEq I] (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) (finish : SelectedChild T G.root → P) :
    ContinuationReduction G (Family.crossingScalars d hd) P :=
  (reduce_to_gate_work G hd hlat connected rv rate finish).at_crossing_scalars hd

end ORRW.Theorem11.Coupling
