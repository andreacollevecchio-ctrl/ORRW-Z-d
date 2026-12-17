import EscapeListSupply
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock

set_option maxHeartbeats 2000000 in
/-- The actual policy induction with coarse and fine escape supplied at
the horizon rate. The remaining probabilistic premise here is ListsAt
in addition to the prior splice and Green statements. -/
theorem controller_induction_with_escape [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (K : ℕ) (esc : ℝ), 1 ≤ K ∧ 0 < esc ∧
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (g : Mesh d) (Cv Dmin : ℝ), 0 < Cv → K ≤ g.k₀ → 1 ≤ g.k₁ →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∀ (b : f.WeightConstants) (A₀ : ℝ) (par : FineEscapeParams),
    0 < A₀ → A₀ + 5 ≤ b.H → b.c ≤ 1 → 4 ≤ b.C → (∀ t, b.escape t ≤ esc) →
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
        f.ListsAt (horizonForm S ν G.root (4*r^2)) S ν r b A₀ par) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  obtain ⟨K,mass,cap,hK,hm,hc,nets⟩ :=
    Family.all_trigger_nets_at_rate (I:=I) (L:=L) hd
  have hcap := zero_lt_one.trans_le hc
  obtain ⟨W,inv,run⟩ := controller_induction_at_horizon_rate G hd hlat connected rv rate
  refine ⟨K,netEscape d mass cap,hK,by unfold netEscape; positivity,W,inv,?_⟩
  intro S g Cv Dmin cv large fine
  obtain ⟨f,grid,coord,hcv,dl,lt,R0,pr,start⟩ := run g Cv Dmin cv
  refine ⟨f,grid,coord,hcv,dl,lt,R0,pr,?_⟩
  intro b A₀ par pos slack small cost price fit Wmin Cg c0
  have coarse : K ≤ f.g.k₀ := by rwa [grid]
  have kp : 1 ≤ f.g.k₁ := by rwa [grid]
  let u := f.sharedBudget b pos.le slack par hm hc price (hK.trans coarse) kp
  obtain ⟨M,pack⟩ := Filter.eventually_atTop.mp (nets f (by rwa [hcv]) coarse kp)
  obtain ⟨a₁,Rmin,half,one,low,go⟩ := start u pos small cost (max Wmin M) Cg c0
  refine ⟨a₁,Rmin,half,one,by omega,?_⟩
  intro a ha near ν prior bound
  obtain ⟨entry,step⟩ := go a ha near
  refine ⟨entry,?_⟩
  intro R hr prev rest
  apply step R hr prev
  intro r lower hi priorR earlier hq
  exact f.afterEntrance_of_nets_and_lists (u:=u) (pack r (by omega) _ hq par fit)
    (fun _ => le_rfl) (fun _ => le_rfl) (rest r lower hi priorR earlier hq)
end ORRW.Theorem11.Coupling
