import FirstReturnWork
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock


/-- The constants for tangent crossing have been fixed. Only the two
post-hit transfers (using first exits on the wide leg) remain, at common controller parameters and on the
coordinate system selected by the controller. -/
def FirstReturnReduction {T : Table (Cell d) I L} (G : Geometry F T) (s : Family.TrialScalars) (P : Prop) : Prop :=
    ∃ esc : ℝ, 0 < esc ∧
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∃ u n, u < 1 ∧ InitialSpectrum S G.root u n ∧
    ∀ (p : ℝ) (q : ℝ → ℝ),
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
    (f.CoarseContinuation S G.root R0 b s.A₀ (geometryInNewCoordinates G W inv).step par →
      f.FineFirstContinuation S G.root R0 b s.A₀ (geometryInNewCoordinates G W inv).step par → P)

set_option maxHeartbeats 4000000 in
/-- Marked crossing and both flux estimates feed the original local moments.
The wide leg may stop at its first exit through a hole. -/
theorem reduce_to_first_returns [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) {P : Prop} (finish : SelectedChild T G.root → P) :
    FirstReturnReduction G (Family.crossingScalars d hd) P := by
  let s := Family.crossingScalars d hd
  obtain ⟨K,coarse,hK,hc,coarseFlux⟩ := Family.coarse_trigger_flux_at_rate (I:=I) (L:=L) hd
  obtain ⟨v,hv,fineFlux⟩ := Family.fine_joined_flux_at_rate (I:=I) (L:=L) hd
  obtain ⟨W,inv,u,n,ult,spec,go⟩ := selected_controller_of_local_estimates G hd hlat connected rv rate
  let base := tubeP d 0 2 * (FineBridge.hitCoeff d / 2)
  let fine := 3 * netEscape d (3/4*v*base) (max 1 (3/4*v*fineRawCap d))
  have bp : 0 < base := mul_pos (tubeP_pos d 0 2) (half_pos (FineBridge.hitCoeff_pos d))
  have fp : 0 < fine := by
    have pos : 0 < max 1 (3/4*v*fineRawCap d) := zero_lt_one.trans_le (le_max_left ..)
    unfold fine netEscape
    positivity
  let esc := min coarse fine
  have ep : 0 < esc := lt_min hc fp
  refine ⟨esc,ep,W,inv,?_⟩
  intro S
  refine ⟨u,n,ult,spec,?_⟩
  intro p q hp hq Qmin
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
  obtain ⟨f,grid,coord,hcv,dl,lt,R0,pr,start⟩ := go g Cv Dmin cv
  obtain ⟨b,h₀,hH,hC,hc',he,hf⟩ := Family.trial_budget hd f s ep hp
    (hq _ ⟨g.delta_pos,g.delta_le⟩) (by rwa [grid]) (by rwa [hcv]) (by rwa [grid,hcv])
  refine ⟨f,grid,coord,hcv,dl,lt,b,h₀,hH,hC,hc',he,hf,R0,pr,?_⟩
  intro D₁ Tmin hD
  obtain ⟨par,hpD,hT,fits⟩ := Family.fineFit_exists hd f.g.k₁ hD Tmin
  refine ⟨par,hpD,hT,fits,?_⟩
  intro old new
  apply finish
  refine ⟨W,inv,u,n,ult,spec,f.Cv,f.K,R0,by rw [hcv]; exact (le_max_left ..).trans high,
    f.trace_K_nonneg,?_⟩
  intro C cp
  obtain ⟨w,M,wlt,leg₀⟩ := old C cp
  obtain ⟨y,N,ylt,leg₁⟩ := new C cp
  let Gw := geometryInNewCoordinates G W inv
  have nl : ∀ i l, T i l ≠ some (0,i) :=
    fun i l h => rate.loopFree i l 0 i h rfl
  have step := tick_step_of_edge S Gw.step Gw.step_nonneg Gw.edge
  have lat : TableInLattice S f.e := by
    rw [coord]
    exact tableInLattice_changeCoordinates T hlat W inv
  have budget : Family.CrossingBudget d s.A₀ b.C b.c := by
    rw [hC,hc']
    exact Family.crossingScalars_budget hd
  obtain ⟨v₀,M₀,_,vlt,_,gates⟩ := f.marked_tangent_crossing hd Gw
    (noLoop_changeCoordinates T nl W inv) (holdHalf_changeCoordinates T W (holdHalf_of_positiveRate rate))
    step lat b s.A₀ budget (by rwa [grid]) R0 C cp.le
  obtain ⟨M₁,flux⟩ := eventually_atTop.mp
    ((coarseFlux f b.cv (by rwa [grid])).and (fineFlux f b.cv (by rwa [grid])))
  obtain ⟨z,Rmin,half,zlt,lower,induct⟩ := start b s.A₀ s.Apos (hH.symm ▸ s.slack)
    (max (max M N) (max M₀ M₁)) C cp.le
  refine ⟨max (max z v₀) (max w y),max_lt (max_lt zlt vlt) (max_lt wlt ylt),?_⟩
  intro a ha near ν R ge prev
  have hz := (le_max_left ..).trans ((le_max_left ..).trans near)
  have halfA := half.trans hz
  obtain ⟨entry,run⟩ := induct a ha hz
  refine (run R ge prev ?_).2
  intro r big _ prior earlier realized
  let rateQ := horizonForm S ν G.root (4*r^2)
  obtain ⟨Ξ,ms,β,supply⟩ := gates a ha ((le_max_right ..).trans ((le_max_left ..).trans near))
    r (by omega) prior earlier realized
  have input := (entry r big prior).1
  have use₀ := leg₀ a ha halfA ((le_max_left ..).trans ((le_max_right ..).trans near))
    r (by omega) prior earlier input realized Ξ ms β supply.active.1
  have use₁ := leg₁ a ha halfA ((le_max_right ..).trans ((le_max_right ..).trans near))
    r (by omega) prior earlier input realized Ξ ms β supply.active.1
  intro n' point snap m high' i x B time N' μ policy U enum
  refine ⟨f.escapeSupportAt rateQ r x par,?_,?_⟩
  · intro tag word _ hit
    obtain ⟨left,right⟩ := flux r (by omega)
    cases tag with
    | none =>
      obtain ⟨net⟩ := left rateQ realized S i N' x _ policy U word hit par
      have h : b.escape none ≤ coarse := by rw [he]; exact min_le_left .. 
      exact ⟨{net with mass := (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans net.mass}⟩
    | some t =>
      obtain ⟨net⟩ := right rateQ realized par fits S i N' x _ policy U t word hit
      have h : b.escape (some t) ≤ fine := by rw [he]; exact min_le_right ..
      exact ⟨{net with mass := (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans net.mass}⟩
  · intro l ready tm
    apply f.local_of_first_leg policy point l s.A₀ b tm ν β par enum ready supply input
      s.Apos (by rw [hc']; exact s.small) (by rw [hC]; exact s.Cmin)
    by_cases tag : l.1 = none
    · exact f.first_leg_of_leg policy point l s.A₀ b tm ν β
        (use₀ n' point snap m high' i x B time policy U enum l tag ready tm)
    · exact use₁ n' point snap m high' i x B time policy U enum l tag ready tm

end ORRW.Theorem11.Coupling
