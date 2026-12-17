import FineSplitSupply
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
/-- The split induction may use the full improved fine coefficient
regardless of the coarse escape coefficient. The actual comparison
and prior induction estimates remain explicit. -/
theorem controller_induction_with_split_escape [Fintype F] [DecidableEq I]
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
    0 < A₀ → A₀ + 5 ≤ b.H → b.c ≤ 1 → 4 ≤ b.C → b.escape none ≤ coarse →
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
        f.ListsAt (horizonForm S ν G.root (4*r^2)) S ν r b A₀ par) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  obtain ⟨K,m₀,c₀,hK,hm₀,hc₀,W,inv,run⟩ :=
    controller_induction_with_coarse_escape G hd hlat connected rv rate
  obtain ⟨p,hp,nets⟩ := Family.fine_joined_nets_at_rate (I:=I) (L:=L) hd
  have cpos := zero_lt_one.trans_le hc₀
  refine ⟨K,netEscape d m₀ c₀,p,hK,by unfold netEscape; positivity,hp,?_⟩
  intro base fine
  refine ⟨W,inv,?_⟩
  intro S g Cv Dmin cv large positive
  obtain ⟨f,grid,coord,hcv,dl,lt,R0,pr,start⟩ := run g Cv Dmin cv large
  refine ⟨f,grid,coord,hcv,dl,lt,R0,pr,?_⟩
  intro b A₀ par pos slack small cost coarsePrice finePrice fit Wmin Cg c0
  have kp : 1 ≤ f.g.k₁ := by rwa [grid]
  have k0 : 1 ≤ f.g.k₀ := by rw [grid]; exact hK.trans large
  have bp : 0 < base := mul_pos (tubeP_pos d 0 2) (half_pos (FineBridge.hitCoeff_pos d))
  have hm₁ : 0 < 3*(3/4*p*base) := by positivity
  have hc₁ : 1 ≤ max 1 (3/4*p*fineRawCap d) := le_max_left _ _
  have eq : fine = netEscape d (3*(3/4*p*base)) (max 1 (3/4*p*fineRawCap d)) := by
    unfold fine netEscape
    ring
  let u := f.splitBudget b pos.le slack par hm₀ hm₁ hc₀ hc₁ coarsePrice
    (fun t => (finePrice t).trans_eq eq) k0 kp
  obtain ⟨M,pack⟩ := Filter.eventually_atTop.mp (nets f (by rwa [hcv]) kp)
  obtain ⟨a₁,Rmin,half,one,low,go⟩ := start u pos small cost le_rfl le_rfl (max Wmin M) Cg c0
  refine ⟨a₁,Rmin,half,one,by omega,?_⟩
  intro a ha near ν prior bound
  obtain ⟨entry,step⟩ := go a ha near
  refine ⟨entry,?_⟩
  intro R hr prev rest
  apply step R hr prev
  intro r lower hi priorR earlier hq
  exact f.lists_with_fine_nets (u:=u) (pack r (by omega) _ hq par fit)
    (fun _ => le_rfl) (fun _ => le_rfl) (rest r lower hi priorR earlier hq)
end ORRW.Theorem11.Coupling
