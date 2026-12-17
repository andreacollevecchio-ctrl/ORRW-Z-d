import CatalogueControllerStep
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock

/-- Strong induction on the parent radius. The finite initial interval and
the trial construction are separate inputs. Neither is required for a
radius above the one currently under consideration. -/
theorem controller_induction_of_blocks_and_trials [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (g : Mesh d) (a₀ κ ε : ℝ), 0 ≤ a₀ → 0 < κ → 0 < ε → κ ≤ tubeP d 2 g.ξ/2 →
    ∃ Lmin : ℝ, 500 ≤ Lmin ∧
    ∀ f : Family d, f.g = g → f.e = matrixCellEquiv W inv → f.Calibrated Lmin a₀ κ →
    ∀ (R0 Jp den : ℕ) (Cp Cg : ℝ), 0 ≤ Cg →
    ∃ (a₁ : ℝ≥0∞) (Rmin : ℕ), 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧ R0 ≤ Rmin ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
      let ν := tickLaw I L a ha
      let prior := fun R => ∀ j ≤ 4*R^2, SpliceStage S ν j ∧ GreenBound S a ha Cg j
      let bound := fun R => ChildPolicyBounds S a ha (Pstar d) R (f.tests R)
      ∀ R ≥ R0, prior R →
      (∀ r ≥ R0, r ≤ R → r < Rmin → prior r → bound r) →
      (∀ r ≥ Rmin, r ≤ R → prior r →
        (∀ j ≥ R0, j < r → bound j) → f.PolicyTrials S ν r Jp den Cp a₀ κ ε) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  obtain ⟨W,inv,step⟩ := controller_step_of_blocks_and_trials G hd hlat connected rv rate
  refine ⟨W,inv,?_⟩
  intro S g a₀ κ ε ha₀ hk he budget
  obtain ⟨Lmin,low,go⟩ := step g a₀ κ ε ha₀ hk he budget
  refine ⟨Lmin,low,?_⟩
  intro f grid coords fit R0 Jp den Cp Cg cg
  obtain ⟨a₁,half,lt,ev⟩ := go f grid coords fit R0 Jp den Cp Cg cg
  obtain ⟨M,applyR⟩ := eventually_atTop.mp ev
  refine ⟨a₁,max R0 M,half,lt,le_max_left ..,?_⟩
  intro a ha near ν prior bound R hR prev base trials
  have all (r : ℕ) (lo : R0 ≤ r) (hi : r ≤ R) : bound r := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      have localPrev : prior r := fun j hj => prev j
        (hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 2)))
      by_cases small : r < max R0 M
      · exact base r lo hi small localPrev
      have earlier : ∀ j ≥ R0, j < r → bound j :=
        fun j hj h => ih j h hj (h.le.trans hi)
      exact applyR r (by omega) a ha near earlier localPrev
        (trials r (by omega) hi localPrev earlier)
  have result := all R hR le_rfl
  exact ⟨result,childData_of_windowTest_bounds S a ha f.Cv _ f.K R f.g.k₁ f.lattice result⟩

end ORRW.Theorem11.Coupling
