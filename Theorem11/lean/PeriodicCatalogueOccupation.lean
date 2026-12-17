import WeightedControllerInduction
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
open JumpClock

set_option maxHeartbeats 2000000 in
/-- Per-candidate occupation at the fine clock without a list-trial or
block hypothesis. Only the earlier policy and joint horizon stages enter. -/
theorem periodic_catalogue_occupation [Fintype F] [DecidableEq I]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (rate : PositiveRateTable T) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
    let S := changeCoordinates W T
    ∀ (g : Mesh d) (b : DriftChoice g),
    ∃ Lmin : ℝ, 500 ≤ Lmin ∧
    ∀ f : Family d, f.g = g → f.e = matrixCellEquiv W inv → f.Calibrated Lmin b.a b.κ →
    f.DriftFit b.a →
    ∀ (R0 : ℕ) (Cg : ℝ), 0 ≤ Cg →
    ∃ a₁ : ℝ≥0∞, 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧ ∀ᶠ R : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
      let ν := tickLaw I L a ha
      (∀ j ≥ R0, j < R → ChildPolicyBounds S a ha (Pstar d) j (f.tests j)) →
      (∀ j ≤ 4*R^2, SpliceStage S ν j ∧ GreenBound S a ha Cg j) →
      ∀ (i : I) (N : ℕ) (x : Cell d) (P : CoverPolicy S i R N x (f.tests R x))
        (U : Finset (Cell d)) (cfg : FineData d), cfg ∈ f.catalogue R x U →
        let μ := iid ν (N+1+(hScale (R:ℝ)+1))
        μ.real (candidateBad P cfg) ≤ (R:ℝ)^(-f.target) := by
  obtain ⟨_,_,W,inv,u,N₀,_,_,_,half,lt,_,spectrum⟩ :=
    periodicHorizonSpectrum G connected rv.rev rv.reverseType rv.reverseMove
  refine ⟨W,inv,?_⟩
  intro S g b
  obtain ⟨Lmin,low,occ⟩ := Family.catalogue_occupation (F:=F) (I:=I) (L:=L)
    g hd b.a b.κ b.ε b.apos.le b.kpos b.epos b.tube
  refine ⟨Lmin,low,?_⟩
  intro f grid coords fit drift R0 Cg cg
  subst g
  let Gw := geometryInNewCoordinates G W inv
  have step := tick_step_of_edge S Gw.step Gw.step_nonneg Gw.edge
  have lat : TableInLattice S f.e := by
    rw [coords]
    exact tableInLattice_changeCoordinates T hlat W inv
  have nl : ∀ i l, T i l ≠ some (0,i) :=
    fun i l h => rate.loopFree i l 0 i h rfl
  obtain ⟨v,halfv,ltv,per⟩ := occ f rfl fit Gw (noLoop_changeCoordinates T nl W inv)
    (holdHalf_changeCoordinates T W (holdHalf_of_positiveRate rate)) step lat R0 Cg cg
  have blocks := f.canonical_block_input hd b drift fit.smooth (T:=S) Gw.step Gw.step_nonneg
    (fun row z => by rw [dist_eq_norm]; exact step row z)
  refine ⟨max u (ENNReal.ofReal v),half.trans (le_max_left ..),
    max_lt lt (ENNReal.ofReal_lt_one.mpr ltv),?_⟩
  filter_upwards [blocks,per,eventually_ge_atTop N₀] with R applyR bound large
  intro a ha near ν earlier stages i N x P U cfg mem μ
  have vv : v ≤ a.toReal := by
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
      ((le_max_right ..).trans near)
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ v)] at h
  have hh : N₀ ≤ 4*R^2 := large.trans (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) R])
  have spec := (spectrum a ha ((le_max_left ..).trans near) _ hh
    (splices_of_stages S ν _ (fun j hj => (stages j hj).1))).1
  exact bound a ha vv earlier stages spec i N x P U cfg mem (applyR i N x P μ U cfg mem)

end ORRW.Theorem11.Coupling
