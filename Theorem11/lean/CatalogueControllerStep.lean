import CatalogueOccupation
import PeriodicEntranceFromController
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock

/-- The two trial families at the same horizon. Each candidate and each
list uses its own stopping rule and the same unconditional word law. -/
def OuterEntrance.Family.PolicyTrials (f : Family d) (T : Table (Cell d) I L)
    (ν : Measure (Rows I L)) (R Jp den : ℕ) (Cp a₀ κ ε : ℝ) : Prop :=
  ∀ n, 100*R^2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
    let N := M+R^2
    let μ := iid ν (N+1+(hScale (R:ℝ)+1))
    ∀ P : CoverPolicy T i R N x (f.tests R x), ∀ U : Finset (Cell d),
    f.Enumerates R x U →
    Nonempty (f.TrialInputs P U μ Jp den Cp (Pstar d+1)) ∧
    ∀ cfg ∈ f.catalogue R x U, f.BlockInput P μ cfg a₀ κ ε

set_option maxHeartbeats 3000000 in
/-- Select normalized coordinates once. No separate per-candidate probability
or spectral bound occurs among the induction hypotheses. -/
theorem controller_step_of_blocks_and_trials [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (g : Mesh d) (a₀ κ ε : ℝ), 0 ≤ a₀ → 0 < κ → 0 < ε → κ ≤ tubeP d 2 g.ξ/2 →
    ∃ Lmin : ℝ, 500 ≤ Lmin ∧
    ∀ f : Family d, f.g = g → f.e = matrixCellEquiv W inv → f.Calibrated Lmin a₀ κ →
    ∀ (R0 Jp den : ℕ) (Cp Cg : ℝ), 0 ≤ Cg →
    ∃ a₁ : ℝ≥0∞, 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧ ∀ᶠ R : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
      let ν := tickLaw I L a ha
      (∀ j ≥ R0, j < R → ChildPolicyBounds S a ha (Pstar d) j (f.tests j)) →
      (∀ j ≤ 4*R^2, SpliceStage S ν j ∧ GreenBound S a ha Cg j) →
      f.PolicyTrials S ν R Jp den Cp a₀ κ ε →
      ChildPolicyBounds S a ha (Pstar d) R (f.tests R) := by
  obtain ⟨_,_,W,inv,u,N₀,_,_,_,half,lt,_,spectrum⟩ :=
    periodicHorizonSpectrum G connected rv.rev rv.reverseType rv.reverseMove
  refine ⟨W,inv,?_⟩
  intro S g a₀ κ ε ha₀ hk he budget
  obtain ⟨Lmin,low,occ⟩ := Family.catalogue_occupation (F:=F) (I:=I) (L:=L)
    g hd a₀ κ ε ha₀ hk he budget
  refine ⟨Lmin,low,?_⟩
  intro f grid coords fit R0 Jp den Cp Cg cg
  let Gw := geometryInNewCoordinates G W inv
  have step := tick_step_of_edge S Gw.step Gw.step_nonneg Gw.edge
  have lat : TableInLattice S f.e := by
    rw [coords]
    exact tableInLattice_changeCoordinates T hlat W inv
  have nl : ∀ i l, T i l ≠ some (0,i) :=
    fun i l h => rate.loopFree i l 0 i h rfl
  obtain ⟨v,halfv,ltv,per⟩ := occ f grid fit Gw (noLoop_changeCoordinates T nl W inv)
    (holdHalf_changeCoordinates T W (holdHalf_of_positiveRate rate)) step lat R0 Cg cg
  have prev := controller_step_of_candidate_trials T hd hlat connected rv W inv f coords
    R0 Jp den Cp Gw.step Gw.step_nonneg
    (fun row z => by rw [dist_eq_norm]; exact step row z)
  refine ⟨max u (ENNReal.ofReal v),half.trans (le_max_left ..),
    max_lt lt (ENNReal.ofReal_lt_one.mpr ltv),?_⟩
  filter_upwards [prev,per,eventually_ge_atTop N₀] with R applyR bound large
  intro a ha near ν earlier stages inputs
  have vv : v ≤ a.toReal := by
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
      ((le_max_right ..).trans near)
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ v)] at h
  have hh : N₀ ≤ 4*R^2 := large.trans (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) R])
  have spec := (spectrum a ha ((le_max_left ..).trans near) _ hh
    (splices_of_stages S ν _ (fun j hj => (stages j hj).1))).1
  apply applyR a ha (halfv.trans vv) earlier
  intro n hn i x M hm N H P U enum
  obtain ⟨trials,blocks⟩ := inputs n hn i x M hm P U enum
  exact ⟨trials,fun cfg mem => bound a ha vv earlier stages spec i N x P U cfg mem (blocks cfg mem)⟩

end ORRW.Theorem11.Coupling
