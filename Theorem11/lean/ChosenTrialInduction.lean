import EscapeTrialBudget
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
/-- Numerical choice of both trigger counts, the mesh, the entire weight
budget and fine escape parameters. The functions supplying the comparison
constants and the actual list estimates remain separate from this construction. -/
theorem controller_induction_with_trial_choices [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ esc : ℝ, 0 < esc ∧
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (s : Family.TrialScalars) (p : ℝ) (q : ℝ → ℝ),
    p ∈ Ioc (0:ℝ) 1 → (∀ δ ∈ Ioc (0:ℝ) 0.001, q δ ∈ Ioc (0:ℝ) 1) →
    ∀ Qmin : ℕ, ∃ g : Mesh d, Qmin ≤ g.Q ∧ 1 ≤ g.k₀ ∧ 1 ≤ g.k₁ ∧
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
        f.ListsAt (horizonForm S ν G.root (4*r^2)) S ν r b s.A₀ par) →
      bound R ∧ ChildData S a ha f.Cv (Pstar d) f.K R := by
  obtain ⟨K,esc,hK,ep,W,inv,run⟩ := controller_induction_with_escape G hd hlat connected rv rate
  refine ⟨esc,ep,W,inv,?_⟩
  intro S s p q hp hq Qmin
  obtain ⟨g,kg,large,fit⟩ := Family.mesh_for_trials d s esc p q K Qmin
  have kp := (Family.trialCount_spec d s esc (q g.δ) fit.2).1
  refine ⟨g,large,hK.trans kg,kp,fit,?_⟩
  intro Cv Dmin floor
  have cv := (Family.spendFloor_pos g).trans_le floor
  obtain ⟨f,grid,coord,hcv,dl,lt,R0,pr,start⟩ := run g Cv Dmin cv kg kp
  obtain ⟨b,h₀,hH,hC,hc,he,hf⟩ := Family.trial_budget hd f s ep hp
    (hq _ ⟨g.delta_pos,g.delta_le⟩) (by rwa [grid]) (by rwa [hcv]) (by rwa [grid,hcv])
  refine ⟨f,grid,coord,hcv,dl,lt,b,h₀,hH,hC,hc,he,hf,R0,pr,?_⟩
  intro D₁ Tmin hD
  obtain ⟨par,hpD,hT,fits⟩ := Family.fineFit_exists hd f.g.k₁ hD Tmin
  refine ⟨par,hpD,hT,fits,?_⟩
  exact start b s.A₀ par s.Apos (hH.symm ▸ s.slack) (hc.symm ▸ s.small)
    (hC.symm ▸ s.Cmin) (by rw [he]; exact fun _ => le_rfl) fits
end ORRW.Theorem11.Coupling
