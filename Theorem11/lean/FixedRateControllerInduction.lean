import FixedRateSupply
import InitialSpectrumStep
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock

/-- There is an actual motion on a small sample space at the chosen rate. -/
def RealizedRate (rateQ : Cell d → ℝ≥0) : Prop :=
  ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ), B.rate = rateQ

theorem horizon_rate_realized [Fintype F] {T : Table (Cell d) I L} (G : Geometry F T)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (n : ℕ)
    (spec : ∀ z : Cell d, 0.9 * ‖z‖ ^ 2 ≤ (horizonForm T ν G.root n z : ℝ) ∧
       (horizonForm T ν G.root n z : ℝ) ≤ 1.1 * ‖z‖ ^ 2) :
    RealizedRate (horizonForm T ν G.root n) := by
  obtain ⟨Ω,ms,_,_,P,hP,U,hU0,hcont,hobs,hind,hlaw⟩ := Levy.standardRealizationAt_all I L n
  exact ⟨Ω,ms,occupationBrownianOf G ν n P hP U hU0 hcont hobs hind hlaw spec,rfl⟩

set_option maxHeartbeats 3500000 in
/-- The same normalized coordinates and reinforcement interval give both
the entrance estimates and the controller induction. Each induction
radius has its own deterministic horizon form. The budget is fixed before
the radius, and net weights may depend on its form. -/
theorem controller_induction_at_horizon_rate [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (g : Mesh d) (Cv Dmin : ℝ), 0 < Cv →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∀ (u : f.NetBudget), 0 < u.A₀ → u.b.c ≤ 1 → 4 ≤ u.b.C →
    ∀ (Wmin : ℕ) (Cg : ℝ), 0 ≤ Cg →
    ∃ (a₁ : ℝ≥0∞) (Rmin : ℕ), 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧ max R0 Wmin ≤ Rmin ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
      let ν := tickLaw I L a ha
      let prior := fun R => ∀ j ≤ 4*R^2, SpliceStage S ν j ∧ GreenBound S a ha Cg j
      let bound := fun R => ChildPolicyBounds S a ha (Pstar d) R (f.tests R)
      (∀ r ≥ Rmin, prior r →
        f.EntranceInputs S ν r (geometryInNewCoordinates G W inv).step ∧
        RealizedRate (horizonForm S ν G.root (4*r^2))) ∧
      ∀ R ≥ R0, prior R →
      (∀ r ≥ Rmin, r ≤ R → prior r →
        (∀ j ≥ R0, j < r → bound j) →
        RealizedRate (horizonForm S ν G.root (4*r^2)) →
        f.AfterEntranceSupplyAt (horizonForm S ν G.root (4*r^2)) S ν r u) →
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
  intro budget hA hc hC Wmin Cg nonneg
  let Jp := f.g.holes
  let den := 2*f.g.holes+2
  let Cp := (2*129^d:ℝ)
  obtain ⟨a₁,half,lt₁,go⟩ := large f grid coord fit₂ R0 Jp den Cp Cg nonneg
  have step := tick_step_of_edge S Gw.step Gw.step_nonneg Gw.edge
  have nl : ∀ i l, T i l ≠ some (0,i) :=
    fun i l h => rate.loopFree i l 0 i h rfl
  obtain ⟨v₀,hv₀,lt₀,entry⟩ := f.entrance_inputs (by omega) budget.b.cv Gw
    (noLoop_changeCoordinates T nl W inv) (holdHalf_changeCoordinates T W (holdHalf_of_positiveRate rate))
    (fun row z => by rw [dist_eq_norm]; exact step row z) Cg nonneg
  have pack := f.weighted_after_entrance_at_rate (I:=I) (L:=L) hd budget hA hc hC
  have blocks : ∀ᶠ R : ℕ in atTop, ∀ (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
      (Jp den : ℕ) (Cp : ℝ), f.WeightedInputs S ν R Jp den Cp →
        f.PolicyTrials S ν R Jp den Cp u.a u.κ u.ε := by
    subst g
    have driftF : f.DriftFit u.a := drift
    exact f.policyTrials_of_weighted hd u driftF fit₂.smooth
      (T:=S) Gw.step Gw.step_nonneg (fun row z => by rw [dist_eq_norm]; exact step row z)
  obtain ⟨M,applyR⟩ := eventually_atTop.mp ((go.and blocks).and (entry.and pack))
  let Rmin := max (max R0 Wmin) M
  obtain ⟨v,_,vlt,init⟩ := small Rmin
  refine ⟨max a₁ (max (max b v) (ENNReal.ofReal v₀)),Rmin,half.trans (le_max_left ..),
    max_lt lt₁ (max_lt (max_lt blt vlt) (ENNReal.ofReal_lt_one.mpr lt₀)),le_max_left ..,?_⟩
  intro a ha near ν prior bound
  have bv : max b v ≤ a := (le_max_left ..).trans ((le_max_right ..).trans near)
  have threshold : v₀ ≤ a.toReal := by
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
      ((le_max_right ..).trans ((le_max_right ..).trans near))
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ v₀)] at h
  have spectral (r : ℕ) (lo : R0 ≤ r) (h : prior r) :=
    spectrum a ha ((le_max_left ..).trans bv) (4*r^2)
      (by
        have hn : n ≤ r := by unfold R0 at lo; omega
        exact hn.trans (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) r]))
      (splices_of_stages S ν _ (fun j hj => (h j hj).1))
  have ready (r : ℕ) (hr : Rmin ≤ r) (h : prior r) : f.EntranceInputs S ν r Gw.step :=
    (applyR r ((le_max_right ..).trans hr)).2.1 a ha threshold h
      (spectral r ((le_max_left ..).trans ((le_max_left ..).trans hr)) h)
  have actual (r : ℕ) (hr : Rmin ≤ r) (h : prior r) :
      RealizedRate (horizonForm S ν G.root (4*r^2)) :=
    horizon_rate_realized Gw ν _ (spectral r ((le_max_left ..).trans ((le_max_left ..).trans hr)) h)
  refine ⟨fun r hr h => ⟨ready r hr h,actual r hr h⟩,?_⟩
  intro R hR prev trials
  have all (r : ℕ) (lo : R0 ≤ r) (hi : r ≤ R) : bound r := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      have localPrev : prior r := fun j hj => prev j
        (hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 2)))
      by_cases early : r < Rmin
      · exact init a ha ((le_max_right ..).trans bv) r ((le_max_right ..).trans lo)
          early.le (spectral r lo localPrev) f.K (le_max_left ..) f.g.k₁ f.lattice
      have earlier : ∀ j ≥ R0, j < r → bound j :=
        fun j hj h => ih j h hj (h.le.trans hi)
      have hr := le_of_not_gt early
      obtain ⟨⟨stepR,canon⟩,_,assemble⟩ := applyR r ((le_max_right ..).trans hr)
      have lists := assemble S ν (horizonForm S ν G.root (4*r^2)) Gw.step
        (ready r hr localPrev) (trials r hr hi localPrev earlier (actual r hr localPrev))
      exact stepR a ha ((le_max_left ..).trans near) earlier localPrev
        (canon ν Jp den Cp lists)
  have result := all R hR le_rfl
  exact ⟨result,childData_of_windowTest_bounds S a ha f.Cv _ f.K R f.g.k₁ f.lattice result⟩

end ORRW.Theorem11.Coupling
