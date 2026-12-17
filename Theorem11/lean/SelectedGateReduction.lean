import SelectedSplitController
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock


/-- Only estimates on the selected family at sufficiently large radii.
The threshold may depend on the Green constant, but must precede a and r. -/
def OuterEntrance.Family.GateWork (f : Family d) (S : Table (Cell d) I L) (o : I)
    (R0 : ℕ) (b : f.WeightConstants) (A₀ J : ℝ) (par : FineEscapeParams) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ (v : ℝ≥0∞) (M : ℕ), v < 1 ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → v ≤ a →
      let ν := tickLaw I L a ha
      ∀ r ≥ M, let q := horizonForm S ν o (4*r^2)
        (∀ j ≤ 4*r^2, SpliceStage S ν j ∧ GreenBound S a ha C j) →
        (∀ j ≥ R0, j < r → ChildPolicyBounds S a ha (Pstar d) j (f.tests j)) →
        f.EntranceInputs S ν r J → RealizedRate q →
        f.ResidualAt q S ν r b A₀ J par

/-- Quantifier order of the remaining reduction. All witnesses, including
the coordinate system and family, precede the final GateWork implication.
The conclusion P is conditional on the three analytic estimates. -/
def GateReduction {T : Table (Cell d) I L} (G : Geometry F T) (P : Prop) : Prop :=
    ∃ esc : ℝ, 0 < esc ∧
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∃ u n, u < 1 ∧ InitialSpectrum S G.root u n ∧
    ∀ (s : Family.TrialScalars) (p : ℝ) (q : ℝ → ℝ),
    p ∈ Ioc (0:ℝ) 1 → (∀ δ ∈ Ioc (0:ℝ) 0.001, q δ ∈ Ioc (0:ℝ) 1) →
    ∀ Qmin : ℕ, ∃ g : Mesh d, Qmin ≤ g.Q ∧ s.A₀ ≤ 4*(g.Q:ℝ)^2 ∧ 1 ≤ g.k₀ ∧ 1 ≤ g.k₁ ∧
    Family.CountsFit g s esc p (q g.δ) ∧
    ∀ (Cv Dmin : ℝ), max 153600 (Family.spendFloor g) ≤ Cv →
    ∃ f : Family d, f.g = g ∧ f.e = matrixCellEquiv W inv ∧ f.Cv = Cv ∧
    Dmin ≤ f.D ∧ f.Lh < f.D ∧
    ∃ b : f.WeightConstants,
      b.c₀ = s.c₀ ∧ b.H = s.H ∧ b.C = s.C ∧ b.c = s.c ∧
      b.escape = (fun _ => esc) ∧ b.factor = Family.trialFactor f.g p (q g.δ) ∧
    ∃ R0 : ℕ, 1 ≤ R0 ∧ ∀ (D₁ : ℝ) (Tmin : ℕ), 1 ≤ D₁ →
    ∃ par : FineEscapeParams, par.D₁ = D₁ ∧ Tmin ≤ par.T₁ ∧ Family.FineFit d f.g.k₁ par ∧
    (f.GateWork S G.root R0 b s.A₀ (geometryInNewCoordinates G W inv).step par → P)

set_option maxHeartbeats 2500000 in
/-- Use the split escape estimates with a common smaller price for the
numerical choice. The final cutoff also absorbs the one in GateWork. -/
theorem reduce_to_gate_work [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) {P : Prop} (finish : SelectedChild T G.root → P) :
    GateReduction G P := by
  obtain ⟨K,coarse,v,hK,hc,hv,run⟩ := selected_controller_with_marked_gates G hd hlat connected rv rate
  let base := tubeP d 0 2 * (FineBridge.hitCoeff d / 2)
  let fine := 3 * netEscape d (3/4*v*base) (max 1 (3/4*v*fineRawCap d))
  have bp : 0 < base := mul_pos (tubeP_pos d 0 2) (half_pos (FineBridge.hitCoeff_pos d))
  have fp : 0 < fine := by
    have pos : 0 < max 1 (3/4*v*fineRawCap d) := zero_lt_one.trans_le (le_max_left ..)
    unfold fine netEscape
    positivity
  let esc := min coarse fine
  have ep : 0 < esc := lt_min hc fp
  obtain ⟨W,inv,u,n,ult,spec,go⟩ := run
  refine ⟨esc,ep,W,inv,?_⟩
  intro S
  refine ⟨u,n,ult,spec,?_⟩
  intro s p q hp hq Qmin
  obtain ⟨g,kg,large,fit⟩ := Family.mesh_for_trials d s esc p q K (max Qmin ⌈s.A₀⌉₊)
  have kp := (Family.trialCount_spec d s esc (q g.δ) fit.2).1
  have size : s.A₀ ≤ 4*(g.Q:ℝ)^2 := by
    have ge : s.A₀ ≤ g.Q := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans large))
    have two : (2:ℝ) ≤ g.Q := by exact_mod_cast g.q
    nlinarith
  refine ⟨g,(le_max_left ..).trans large,size,hK.trans kg,kp,fit,?_⟩
  intro Cv Dmin high
  have floor := (le_max_right ..).trans high
  have cv := (Family.spendFloor_pos g).trans_le floor
  obtain ⟨f,grid,coord,hcv,dl,lt,R0,pr,start⟩ := go g Cv Dmin cv kg kp
  obtain ⟨b,h₀,hH,hC,hc',he,hf⟩ := Family.trial_budget hd f s ep hp
    (hq _ ⟨g.delta_pos,g.delta_le⟩) (by rwa [grid]) (by rwa [hcv]) (by rwa [grid,hcv])
  refine ⟨f,grid,coord,hcv,dl,lt,b,h₀,hH,hC,hc',he,hf,R0,pr,?_⟩
  intro D₁ Tmin hD
  obtain ⟨par,hpD,hT,fits⟩ := Family.fineFit_exists hd f.g.k₁ hD Tmin
  refine ⟨par,hpD,hT,fits,?_⟩
  intro work
  apply finish
  refine ⟨W,inv,u,n,ult,spec,f.Cv,f.K,R0,by rw [hcv]; exact (le_max_left ..).trans high,
    f.trace_K_nonneg,?_⟩
  intro C cp
  obtain ⟨w,M,wlt,estimate⟩ := work C cp
  obtain ⟨z,Rmin,half,zlt,lower,step⟩ := start b s.A₀ par s.Apos (by rwa [grid])
    (hH.symm ▸ s.slack) (hc'.symm ▸ s.small) (hC.symm ▸ s.Cmin)
    (by rw [he]; exact min_le_left ..) (by rw [he]; exact fun _ => min_le_right ..) fits M C cp.le
  refine ⟨max z w,max_lt zlt wlt,?_⟩
  intro a ha near ν R ge prev
  have first := (le_max_left ..).trans near
  obtain ⟨entry,induct⟩ := step a ha first
  refine (induct R ge prev ?_).2
  intro r big _ prior earlier realized
  exact estimate a ha (half.trans first) ((le_max_right ..).trans near) r (by omega) prior
    earlier (entry r big prior).1 realized

end ORRW.Theorem11.Coupling
