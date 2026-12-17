import DirectedComparison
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

open ORRW.InnerHitContinuation ORRW.ControllerTriggers

set_option maxHeartbeats 2500000 in
/-- A single interval supplies the conditional lower bound at every live
search atom of every ready list. Neither existence of an escape budget
nor a tangent crossing estimate is required for this implication. -/
theorem directed_entrance_uniform [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 1 ≤ d)
    (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (f : Family d) (Cg : ℝ), 0 < f.Cv → 0 ≤ Cg →
    ∃ (a₀ : ℝ≥0∞) (Rmin : ℕ), 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧
    ∀ R ≥ Rmin, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
      let ν := tickLaw I L a ha
      (∀ j ≤ 4*R^2, SpliceStage S ν j ∧ GreenBound S a ha Cg j) →
      f.EntranceInputs S ν R (geometryInNewCoordinates G W inv).step ∧
      ∀ (i : I) (N : ℕ) (x : Cell d) (P : CoverPolicy S i R N x (f.tests R x))
        (U : Finset (Cell d)) (n : ℕ) (point : Cell d → Fin n → Cell d)
        (l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2))
        (A₀ : ℝ) (b : f.WeightConstants) (tm : f.Timing P point l A₀ b)
        (par : FineEscapeParams), f.listReady P point l b (f.escapeSupport R x par) →
      ∀ j u, let σ := f.searchTime P point l A₀ b tm j
             let μ := iid ν (N+1+(hScale (R:ℝ)+1))
             σ u < (f.observedList P point l A₀ b tm).kill u →
             μ (histAtom σ u) ≠ 0 →
             (f.scale R l.1:ℝ)^(-0.0001:ℝ) ≤
               (cond μ (histAtom σ u)).real (f.directed P point l A₀ b tm j) := by
  obtain ⟨_,_,W,inv,b,n,_,_,_,half,blt,_,spectrum⟩ :=
    periodicHorizonSpectrum G connected rv.rev rv.reverseType rv.reverseMove
  refine ⟨W,inv,?_⟩
  intro S f Cg cv cg
  let Gw := geometryInNewCoordinates G W inv
  have step := tick_step_of_edge S Gw.step Gw.step_nonneg Gw.edge
  have nl : ∀ i l, T i l ≠ some (0,i) :=
    fun i l h => rate.loopFree i l 0 i h rfl
  obtain ⟨v₀,hv₀,lt₀,entry⟩ := f.entrance_inputs hd cv Gw
    (noLoop_changeCoordinates T nl W inv) (holdHalf_changeCoordinates T W (holdHalf_of_positiveRate rate))
    (fun row z => by rw [dist_eq_norm]; exact step row z) Cg cg
  obtain ⟨M,applyR⟩ := eventually_atTop.mp entry
  refine ⟨max b (ENNReal.ofReal v₀), max n M, half.trans (le_max_left ..),
    max_lt blt (ENNReal.ofReal_lt_one.mpr lt₀),?_⟩
  intro R hr a ha near ν prior
  have threshold : v₀ ≤ a.toReal := by
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
      ((le_max_right ..).trans near)
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ v₀)] at h
  have hn : n ≤ 4*R^2 := ((le_max_left ..).trans hr).trans
    (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) R])
  have input := applyR R ((le_max_right ..).trans hr) a ha threshold prior
    (spectrum a ha ((le_max_left ..).trans near) _ hn
      (splices_of_stages S ν _ (fun j hj => (prior j hj).1))).1
  refine ⟨input,?_⟩
  intro i N x P U nt point l A₀ weight tm par ok j u
  exact f.directed_at_search P point l A₀ weight tm ν Gw.step input par ok j u

end ORRW.Theorem11.Coupling
