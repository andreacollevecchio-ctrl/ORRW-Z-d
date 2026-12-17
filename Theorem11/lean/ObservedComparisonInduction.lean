import ObservedNetSupply
import InitialControllerInduction
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock

set_option maxHeartbeats 1800000 in
/-- A single cutoff covers both branches. The minimum radius for the weighted
construction can be raised after the family is fixed. -/
theorem controller_induction_from_observed_comparisons [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (g : Mesh d) (Cv Dmin : ℝ), 0 < Cv →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∀ (u : f.NetBudget) (Wmin : ℕ) (Cg : ℝ), 0 ≤ Cg →
    ∃ (a₁ : ℝ≥0∞) (Rmin : ℕ), 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧ max R0 Wmin ≤ Rmin ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
      let ν := tickLaw I L a ha
      let prior := fun R => ∀ j ≤ 4*R^2, SpliceStage S ν j ∧ GreenBound S a ha Cg j
      let bound := fun R => ChildPolicyBounds S a ha (Pstar d) R (f.tests R)
      ∀ R ≥ R0, prior R →
      (∀ r ≥ Rmin, r ≤ R → prior r →
        (∀ j ≥ R0, j < r → bound j) → f.ComparisonSupply S ν r u) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  obtain ⟨W,inv,step⟩ := controller_induction_from_weighted_lists G hd hlat connected rv rate
  refine ⟨W,inv,?_⟩
  intro S g Cv Dmin hv
  obtain ⟨f,grid,coord,cv,dl,lt,R0,h0,run⟩ := step g Cv Dmin hv
  refine ⟨f,grid,coord,cv,dl,lt,R0,h0,?_⟩
  intro u Wmin Cg hc
  obtain ⟨K,hK⟩ := eventually_atTop.mp (f.weightedInputs_of_comparisonSupply (I:=I) (L:=L) hd u)
  obtain ⟨a₁,Rmin,half,one,lo,go⟩ :=
    run (max Wmin K) f.g.holes (2*f.g.holes+2) (2*129^d) Cg hc
  refine ⟨a₁,Rmin,half,one,by omega,?_⟩
  intro a ha near ν prior bound R hi prev inputs
  apply go a ha near R hi prev
  intro r hr top pr earlier
  exact hK r (by omega) S ν (inputs r hr top pr earlier)
end ORRW.Theorem11.Coupling
