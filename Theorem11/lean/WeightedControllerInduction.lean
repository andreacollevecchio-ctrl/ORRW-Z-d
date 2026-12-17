import CanonicalPolicyBlocks
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock

/- Controller induction in the selected periodic coordinates. Only the
weighted list trials are required in the large-radius controller step. -/
set_option maxHeartbeats 1800000 in
theorem controller_induction_of_weighted_trials [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (g : Mesh d) (u : DriftChoice g),
    ∃ Lmin : ℝ, 500 ≤ Lmin ∧
    ∀ f : Family d, f.g = g → f.e = matrixCellEquiv W inv → f.Calibrated Lmin u.a u.κ →
    f.DriftFit u.a →
    ∀ (R0 Jp den : ℕ) (Cp Cg : ℝ), 0 ≤ Cg →
    ∃ (a₁ : ℝ≥0∞) (Rmin : ℕ), 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧ R0 ≤ Rmin ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
      let ν := tickLaw I L a ha
      let prior := fun R => ∀ j ≤ 4*R^2, SpliceStage S ν j ∧ GreenBound S a ha Cg j
      let bound := fun R => ChildPolicyBounds S a ha (Pstar d) R (f.tests R)
      ∀ R ≥ R0, prior R →
      (∀ r ≥ R0, r ≤ R → r < Rmin → prior r → bound r) →
      (∀ r ≥ Rmin, r ≤ R → prior r →
        (∀ j ≥ R0, j < r → bound j) → f.WeightedInputs S ν r Jp den Cp) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  obtain ⟨W,inv,base⟩ := controller_step_of_blocks_and_trials G hd hlat connected rv rate
  refine ⟨W,inv,?_⟩
  intro S g u
  obtain ⟨Lmin,low,applyF⟩ := base g u.a u.κ u.ε u.apos.le u.kpos u.epos u.tube
  refine ⟨Lmin,low,?_⟩
  intro f grid coord fit drift R0 Jp den Cp Cg nonneg
  subst g
  let Gw := geometryInNewCoordinates G W inv
  have step := tick_step_of_edge S Gw.step Gw.step_nonneg Gw.edge
  have blocks := f.policyTrials_of_weighted hd u drift fit.smooth
    (T:=S) Gw.step Gw.step_nonneg (fun row z => by rw [dist_eq_norm]; exact step row z)
  obtain ⟨a₁,half,lt,go⟩ := applyF f rfl coord fit R0 Jp den Cp Cg nonneg
  obtain ⟨M,applyR⟩ := eventually_atTop.mp (go.and blocks)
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
      obtain ⟨stepR,canon⟩ := applyR r (by omega)
      exact stepR a ha near earlier localPrev
        (canon ν Jp den Cp (trials r (by omega) hi localPrev earlier))
  have result := all R hR le_rfl
  exact ⟨result,childData_of_windowTest_bounds S a ha f.Cv _ f.K R f.g.k₁ f.lattice result⟩

/-- All occupation parameters can be chosen before the induction radius
and reinforcement parameter, for any prescribed positive visit constant. -/
theorem controller_induction_with_chosen_blocks [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (g : Mesh d) (Cv Dmin : ℝ), 0 < Cv →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∀ (R0 Jp den : ℕ) (Cp Cg : ℝ), 0 ≤ Cg →
    ∃ (a₁ : ℝ≥0∞) (Rmin : ℕ), 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧ R0 ≤ Rmin ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
      let ν := tickLaw I L a ha
      let prior := fun R => ∀ j ≤ 4*R^2, SpliceStage S ν j ∧ GreenBound S a ha Cg j
      let bound := fun R => ChildPolicyBounds S a ha (Pstar d) R (f.tests R)
      ∀ R ≥ R0, prior R →
      (∀ r ≥ R0, r ≤ R → r < Rmin → prior r → bound r) →
      (∀ r ≥ Rmin, r ≤ R → prior r →
        (∀ j ≥ R0, j < r → bound j) → f.WeightedInputs S ν r Jp den Cp) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  obtain ⟨W,inv,go⟩ := controller_induction_of_weighted_trials G hd hlat connected rv rate
  refine ⟨W,inv,?_⟩
  intro S g Cv Dmin hv
  obtain ⟨u⟩ := driftChoice_exists hd g
  obtain ⟨Lmin,_,applyF⟩ := go g u
  obtain ⟨f,grid,coord,cv,low,lt,fit,drift⟩ := Family.drift_fit_exists g
    (matrixCellEquiv W inv) Cv Lmin Dmin u.a u.κ hv u.apos
  exact ⟨f,grid,coord,cv,low,lt,applyF f grid coord fit drift⟩

end ORRW.Theorem11.Coupling
