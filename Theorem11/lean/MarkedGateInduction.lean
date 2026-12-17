import TangentGateLists
import SplitEscapeInduction
import ChosenTrialInduction
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock


set_option maxHeartbeats 1800000 in
/-- Enlarge the lower radius before invoking the existing controller,
so the finite initial range is also proved at the common cutoff. -/
theorem upgrade_controller_gates [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (rate : PositiveRateTable T)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (f : Family d) (coord : f.e = matrixCellEquiv W inv)
    (R0 : ℕ) (b : f.WeightConstants) (A₀ : ℝ) (par : FineEscapeParams)
    (pos : 0 < A₀) (fit : A₀ ≤ 4*(f.g.Q:ℝ)^2) :
    let S := changeCoordinates W T
    (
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
        f.ListsAt (horizonForm S ν G.root (4*r^2)) S ν r b A₀ par) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R) →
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
        f.ResidualAt (horizonForm S ν G.root (4*r^2)) S ν r b A₀
          (geometryInNewCoordinates G W inv).step par) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  intro S start Wmin Cg hc
  let Gw := geometryInNewCoordinates G W inv
  have nl : ∀ i l, T i l ≠ some (0,i) :=
    fun i l h => rate.loopFree i l 0 i h rfl
  have step := tick_step_of_edge S Gw.step Gw.step_nonneg Gw.edge
  have lat : TableInLattice S f.e := by
    rw [coord]
    exact tableInLattice_changeCoordinates T hlat W inv
  obtain ⟨v,M,_,vlt,_,gates⟩ := f.lists_after_marked_comparison (by omega) Gw
    (noLoop_changeCoordinates T nl W inv) (holdHalf_changeCoordinates T W (holdHalf_of_positiveRate rate))
    step lat b par A₀ pos fit R0 Cg hc
  obtain ⟨u,Rmin,half,ult,large,run⟩ := start (max Wmin M) Cg hc
  refine ⟨max u v,Rmin,half.trans (le_max_left ..),max_lt ult vlt,by omega,?_⟩
  intro a ha near ν prior bound
  obtain ⟨entry,go⟩ := run a ha ((le_max_left ..).trans near)
  refine ⟨entry,?_⟩
  intro R lo prev rem
  apply go R lo prev
  intro r big le localPrev earlier realized
  exact (gates a ha ((le_max_right ..).trans near) r (by omega) localPrev earlier realized).2
    (rem r big le localPrev earlier realized)

set_option maxHeartbeats 1700000 in
/-- Retain the improved fine escape coefficient. Only the two pure
Brownian estimates and the observed continuation remain in ResidualAt. -/
theorem controller_induction_with_marked_gates [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (K : ℕ) (coarse p : ℝ), 1 ≤ K ∧ 0 < coarse ∧ 0 < p ∧
    let base := tubeP d 0 2 * (FineBridge.hitCoeff d / 2)
    let fine := 3 * netEscape d (3/4*p*base) (max 1 (3/4*p*fineRawCap d))
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (g : Mesh d) (Cv Dmin : ℝ), 0 < Cv → K ≤ g.k₀ → 1 ≤ g.k₁ →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∀ (b : f.WeightConstants) (A₀ : ℝ) (par : FineEscapeParams),
    0 < A₀ → A₀ ≤ 4*(f.g.Q:ℝ)^2 → A₀ + 5 ≤ b.H → b.c ≤ 1 → 4 ≤ b.C → b.escape none ≤ coarse →
    (∀ t, b.escape (some t) ≤ fine) →
    Family.FineFit d f.g.k₁ par →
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
        f.ResidualAt (horizonForm S ν G.root (4*r^2)) S ν r b A₀
          (geometryInNewCoordinates G W inv).step par) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  obtain ⟨K,coarse,p,hK,hc,hp,run⟩ :=
    controller_induction_with_split_escape G hd hlat connected rv rate
  refine ⟨K,coarse,p,hK,hc,hp,?_⟩
  intro base fine
  obtain ⟨W,inv,go⟩ := run
  refine ⟨W,inv,?_⟩
  intro S g Cv Dmin cv large positive
  obtain ⟨f,grid,coord,hcv,dl,lt,R0,pr,start⟩ := go g Cv Dmin cv large positive
  refine ⟨f,grid,coord,hcv,dl,lt,R0,pr,?_⟩
  intro b A₀ par pos size slack small cost coarsePrice finePrice fit
  exact upgrade_controller_gates G hd hlat rate W inv f coord R0 b A₀ par pos size
    (start b A₀ par pos slack small cost coarsePrice finePrice fit)

set_option maxHeartbeats 2100000 in
/-- The existing numerical choices can absorb the horizon condition
by increasing the minimum Q before the mesh is selected. -/
theorem controller_induction_with_gate_choices [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ esc : ℝ, 0 < esc ∧
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (s : Family.TrialScalars) (p : ℝ) (q : ℝ → ℝ),
    p ∈ Ioc (0:ℝ) 1 → (∀ δ ∈ Ioc (0:ℝ) 0.001, q δ ∈ Ioc (0:ℝ) 1) →
    ∀ Qmin : ℕ, ∃ g : Mesh d, Qmin ≤ g.Q ∧ s.A₀ ≤ 4*(g.Q:ℝ)^2 ∧ 1 ≤ g.k₀ ∧ 1 ≤ g.k₁ ∧
    Family.CountsFit g s esc p (q g.δ) ∧
    ∀ (Cv Dmin : ℝ), Family.spendFloor g ≤ Cv →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∃ b : f.WeightConstants,
      b.c₀ = s.c₀ ∧ b.H = s.H ∧ b.C = s.C ∧ b.c = s.c ∧
      b.escape = (fun _ => esc) ∧ b.factor = Family.trialFactor f.g p (q g.δ) ∧
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∀ (D₁ : ℝ) (Tmin : ℕ), 1 ≤ D₁ →
    ∃ par : FineEscapeParams, par.D₁ = D₁ ∧ Tmin ≤ par.T₁ ∧ Family.FineFit d f.g.k₁ par ∧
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
        f.ResidualAt (horizonForm S ν G.root (4*r^2)) S ν r b s.A₀
          (geometryInNewCoordinates G W inv).step par) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  obtain ⟨esc,ep,W,inv,run⟩ := controller_induction_with_trial_choices G hd hlat connected rv rate
  refine ⟨esc,ep,W,inv,?_⟩
  intro S s p q hp hq Qmin
  obtain ⟨g,big,k0,k1,fit,go⟩ := run s p q hp hq (max Qmin ⌈s.A₀⌉₊)
  have size : s.A₀ ≤ 4*(g.Q:ℝ)^2 := by
    have ge : s.A₀ ≤ g.Q := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans big))
    have two : (2:ℝ) ≤ g.Q := by exact_mod_cast g.q
    nlinarith
  refine ⟨g,(le_max_left ..).trans big,size,k0,k1,fit,?_⟩
  intro Cv Dmin floor
  obtain ⟨f,grid,coord,hcv,dl,lt,b,h₀,hH,hC,hc,he,hf,R0,pr,choose⟩ := go Cv Dmin floor
  refine ⟨f,grid,coord,hcv,dl,lt,b,h₀,hH,hC,hc,he,hf,R0,pr,?_⟩
  intro D₁ Tmin hd₁
  obtain ⟨par,hpD,hT,fits,start⟩ := choose D₁ Tmin hd₁
  exact ⟨par,hpD,hT,fits,upgrade_controller_gates G hd hlat rate W inv f coord R0 b s.A₀ par
    s.Apos (by rwa [grid]) start⟩
end ORRW.Theorem11.Coupling
