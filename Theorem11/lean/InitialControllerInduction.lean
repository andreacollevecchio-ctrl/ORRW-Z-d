import InitialSpectrumStep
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
theorem controller_induction_from_weighted_lists [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (g : Mesh d) (Cv Dmin : ℝ), 0 < Cv →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∀ (Wmin Jp den : ℕ) (Cp Cg : ℝ), 0 ≤ Cg →
    ∃ (a₁ : ℝ≥0∞) (Rmin : ℕ), 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧ max R0 Wmin ≤ Rmin ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
      let ν := tickLaw I L a ha
      let prior := fun R => ∀ j ≤ 4*R^2, SpliceStage S ν j ∧ GreenBound S a ha Cg j
      let bound := fun R => ChildPolicyBounds S a ha (Pstar d) R (f.tests R)
      ∀ R ≥ R0, prior R →
      (∀ r ≥ Rmin, r ≤ R → prior r →
        (∀ j ≥ R0, j < r → bound j) → f.WeightedInputs S ν r Jp den Cp) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  obtain ⟨W,inv,b,n,blt,spectrum,stepAll⟩ := controller_step_and_spectrum G hd hlat connected rv rate
  refine ⟨W,inv,?_⟩
  intro S g Cv Dmin hv
  let Gw := geometryInNewCoordinates G W inv
  obtain ⟨u⟩ := driftChoice_exists hd g
  obtain ⟨L₁,_,base⟩ := initial_child_range Gw hd g u
  obtain ⟨L₂,_,large⟩ := stepAll g u.a u.κ u.ε u.apos.le u.kpos u.epos u.tube
  obtain ⟨f0,grid,coord,cv,dl,lt,fit,drift⟩ := Family.drift_fit_exists g
    (matrixCellEquiv W inv) Cv (max L₁ L₂) Dmin u.a u.κ hv u.apos
  have fit₁ : f0.Calibrated L₁ u.a u.κ := {fit with holes := (le_max_left ..).trans fit.holes}
  obtain ⟨Kmin,N,small⟩ := base f0 grid fit₁ drift
  let f : Family d := {f0 with K := max Kmin f0.K, budget := f0.budget.trans_le (le_max_right ..)}
  have fit₂ : f.Calibrated L₂ u.a u.κ :=
    ⟨fit.cvPos,(le_max_right ..).trans fit.holes,fit.smooth,fit.length,fit.threshold⟩
  let R0 := max (max 1 n) N
  refine ⟨f,grid,coord,cv,dl,lt,R0,by unfold R0; omega,?_⟩
  intro Wmin Jp den Cp Cg nonneg
  obtain ⟨a₁,half,lt₁,go⟩ := large f grid coord fit₂ R0 Jp den Cp Cg nonneg
  have step := tick_step_of_edge S Gw.step Gw.step_nonneg Gw.edge
  have blocks : ∀ᶠ R : ℕ in atTop, ∀ (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
      (Jp den : ℕ) (Cp : ℝ), f.WeightedInputs S ν R Jp den Cp →
        f.PolicyTrials S ν R Jp den Cp u.a u.κ u.ε := by
    subst g
    have driftF : f.DriftFit u.a := drift
    exact f.policyTrials_of_weighted hd u driftF fit₂.smooth
      (T:=S) Gw.step Gw.step_nonneg (fun row z => by rw [dist_eq_norm]; exact step row z)
  obtain ⟨M,applyR⟩ := eventually_atTop.mp (go.and blocks)
  let Rmin := max (max R0 Wmin) M
  obtain ⟨v,_,vlt,init⟩ := small Rmin
  refine ⟨max a₁ (max b v),Rmin,half.trans (le_max_left ..),
    max_lt lt₁ (max_lt blt vlt),le_max_left ..,?_⟩
  intro a ha near ν prior bound R hR prev trials
  have bv : max b v ≤ a := (le_max_right ..).trans near
  have all (r : ℕ) (lo : R0 ≤ r) (hi : r ≤ R) : bound r := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      have localPrev : prior r := fun j hj => prev j
        (hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 2)))
      by_cases early : r < Rmin
      · have nr : n ≤ 4*r^2 := by
          have h : n ≤ r := by unfold R0 at lo; omega
          exact h.trans (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) r])
        have spec := spectrum a ha ((le_max_left ..).trans bv) _ nr
          (splices_of_stages S ν _ (fun j hj => (localPrev j hj).1))
        exact init a ha ((le_max_right ..).trans bv) r ((le_max_right ..).trans lo)
          early.le spec f.K (le_max_left ..) f.g.k₁ f.lattice
      have earlier : ∀ j ≥ R0, j < r → bound j :=
        fun j hj h => ih j h hj (h.le.trans hi)
      obtain ⟨stepR,canon⟩ := applyR r ((le_max_right ..).trans (le_of_not_gt early))
      exact stepR a ha ((le_max_left ..).trans near) earlier localPrev
        (canon ν Jp den Cp (trials r (le_of_not_gt early) hi localPrev earlier))
  have result := all R hR le_rfl
  exact ⟨result,childData_of_windowTest_bounds S a ha f.Cv _ f.K R f.g.k₁ f.lattice result⟩

end ORRW.Theorem11.Coupling
