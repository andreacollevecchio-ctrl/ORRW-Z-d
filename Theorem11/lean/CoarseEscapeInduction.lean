import CoarseEscapeSupply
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
/-- Actual induction using the coarse escape estimate. Only the fine
tangent nets and the list comparisons remain in the supply premise. -/
theorem controller_induction_with_coarse_escape [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (K : ℕ) (mass cap : ℝ), 1 ≤ K ∧ 0 < mass ∧ 1 ≤ cap ∧
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (g : Mesh d) (Cv Dmin : ℝ), 0 < Cv → K ≤ g.k₀ →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∀ (u : f.NetBudget), 0 < u.A₀ → u.b.c ≤ 1 → 4 ≤ u.b.C →
    u.mass none ≤ mass → cap ≤ u.cap none →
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
        f.FineAndListsAt (horizonForm S ν G.root (4*r^2)) S ν r u) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  obtain ⟨K,mass,cap,hK,hm,hc,coarse⟩ :=
    Family.afterEntrance_without_coarse (I:=I) (L:=L) hd
  obtain ⟨W,inv,run⟩ := controller_induction_at_horizon_rate G hd hlat connected rv rate
  refine ⟨K,mass,cap,hK,hm,hc,W,inv,?_⟩
  intro S g Cv Dmin cv large
  obtain ⟨f,grid,coord,hcv,dl,lt,R0,pr,start⟩ := run g Cv Dmin cv
  refine ⟨f,grid,coord,hcv,dl,lt,R0,pr,?_⟩
  intro u pos small cost price top Wmin Cg c0
  obtain ⟨M,pack⟩ := Filter.eventually_atTop.mp
    (coarse f (by rwa [hcv]) (by rwa [grid]))
  obtain ⟨a₁,Rmin,half,one,fit,go⟩ := start u pos small cost (max Wmin M) Cg c0
  refine ⟨a₁,Rmin,half,one,by omega,?_⟩
  intro a ha near ν prior bound
  obtain ⟨entry,step⟩ := go a ha near
  refine ⟨entry,?_⟩
  intro R hr prev rest
  apply step R hr prev
  intro r low hi priorR earlier hq
  exact pack r (by omega) _ hq S ν u price top (rest r low hi priorR earlier hq)
end ORRW.Theorem11.Coupling
