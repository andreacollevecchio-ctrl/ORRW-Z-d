import ControllerSeparatedFailures
import PolicyMarkedReadyWindows

/-! Geometric packing and the fresh conditional estimate at the horizons used by D(R). -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerWindowPredicates
open ORRW.ParentWindowTiling ORRW.PolicyRecord

/-- Enumerate every point of the fixed transformed lattice in the monitored ball.
The packing constant is independent of its centre and of the parent radius. -/
theorem controller_tracked_centres {d : ℕ} (e : Cell d ≃L[ℝ] Cell d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Cell d) (R : ℕ), 1 ≤ R →
      ∃ U : Finset (Cell d),
        (∀ y, y ∈ U ↔ dist y x ≤ 2*R ∧ ∃ z : Fin d → ℤ, e.symm y = latticePoint z) ∧
        (U.card : ℝ) ≤ C*(R:ℝ)^(d:ℝ) := by
  classical
  let s := (1+‖e.symm.toContinuousLinearMap‖)⁻¹
  have hpos : 0 < 1+‖e.symm.toContinuousLinearMap‖ := by positivity
  have hs : 0 < s := inv_pos.mpr hpos
  refine ⟨(1+4/s)^d, by positivity, ?_⟩
  intro x R hR
  let S : Set (Cell d) := {y | dist y x ≤ 2*R ∧ ∃ z : Fin d → ℤ, e.symm y = latticePoint z}
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have pack (U : Finset (Cell d)) (sub : (U : Set (Cell d)) ⊆ S) :
      (U.card : ℝ) ≤ (1+4/s)^d*(R:ℝ)^(d:ℝ) := by
    have sep : ∀ y ∈ U, ∀ z ∈ U, y ≠ z → s ≤ dist y z := by
      intro y hy z hz hne
      obtain ⟨i,hi⟩ := (sub hy).2
      obtain ⟨j,hj⟩ := (sub hz).2
      have diff : i-j ≠ 0 := fun h => hne (e.symm.injective (hi.trans ((congrArg latticePoint (sub_eq_zero.mp h)).trans hj.symm)))
      have one := one_le_norm_latticePoint diff
      rw [latticePoint_sub,← hi,← hj,← map_sub] at one
      dsimp only [s]
      rw [inv_eq_one_div,div_le_iff₀ hpos,dist_eq_norm]
      have le := e.symm.toContinuousLinearMap.le_opNorm (y-z)
      change ‖e.symm (y-z)‖ ≤ _ at le
      nlinarith only [le, one, norm_nonneg (y-z)]
    have count := packing_count U x (2*R) s hs (by positivity) sep (fun _ hy => (sub hy).1)
    rw [Real.rpow_natCast, ← mul_pow]
    apply count.trans
    apply pow_le_pow_left₀ (by positivity)
    rw [add_mul, one_mul]
    linarith only [h1, show 2*(2*(R:ℝ))/s = 4/s*R by ring]
  have fin : S.Finite := by
    by_contra infinite
    obtain ⟨U,hU,hcard⟩ := Set.Infinite.exists_subset_card_eq infinite
      (⌈(1+4/s)^d*(R:ℝ)^(d:ℝ)⌉₊+1)
    have h := pack U hU
    rw [hcard,Nat.cast_add_one] at h
    linarith only [h,Nat.le_ceil ((1+4/s)^d*(R:ℝ)^(d:ℝ))]
  exact ⟨fin.toFinset,fun _ => fin.mem_toFinset,pack _ (by simp)⟩

/-- Every comparison length in the manuscript range uses a strictly earlier
fresh radius and exceeds any prescribed fixed horizon threshold. -/
theorem controller_fresh_radius_range {d : ℕ} (hd : 1 ≤ d) (R0 m0 : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ m : ℕ, (rScale d R)^2 ≤ m → m ≤ 4*R^2 →
      m0 ≤ m ∧ R0 ≤ freshB m ∧ freshB m < R := by
  obtain ⟨N,hn⟩ := eventually_atTop.1 (eventually_freshB_ge R0)
  obtain ⟨S,hS,hr⟩ := rScale_between hd (max N m0)
  filter_upwards [eventually_ge_atTop S] with R hR
  intro m low hi
  have rs := (hr R hR).1
  have le : rScale d R ≤ m := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans low
  have hreal : (m:ℝ) ≤ (2*(R:ℝ))^2 := by
    have hh : (m:ℝ) ≤ 4*(R:ℝ)^2 := by exact_mod_cast hi
    nlinarith only [hh]
  have root := Real.sqrt_le_sqrt hreal
  rw [Real.sqrt_sq (by positivity)] at root
  have Rpos : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have strict : (freshB m:ℝ) < R := by linarith only [freshB_le_sqrt m,root,Rpos]
  exact ⟨(le_max_right N m0).trans (rs.trans le),hn m ((le_max_left N m0).trans (rs.trans le)),
    by exact_mod_cast strict⟩

/-- The induction hypotheses give the fresh-density probability directly on
each positive-mass stopped atom, along with the earlier Green bound used at
that horizon. The observed prefix determines the fresh starting type. -/
theorem controller_fresh_density_at_stop {d : ℕ} {I L : Type*} [Fintype I] [Fintype L]
    [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L}
    (hd : 1 ≤ d) (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e)
    (J : ℝ) (hJ : 0 ≤ J) (step : ∀ row z, ‖(tick T row z).1-z.1‖ ≤ J)
    (Cv Kc : ℝ) (hCv : 0 < Cv) (hK : 0 ≤ Kc+1) (R0 : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1) (Cg : ℝ),
    let ν := tickLaw I L a ha
    (∀ j ≥ R0, j < R → ChildData T a ha Cv (Pstar d) Kc j) →
    (∀ k ≤ 4*R^2, SpliceStage T ν k ∧ GreenBound T a ha Cg k) →
    ∀ m : ℕ, (rScale d R)^2 ≤ m → m ≤ 4*R^2 →
    GreenBound T a ha Cg (m-1) ∧
    ∀ (i : I) (N M : ℕ) (x : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N x C)
      (τ : (Fin M → Rows I L) → ℕ), ProposalStoppingRule τ → ∀ w₀,
      ∀ fit : τ w₀ + m ≤ M,
      let hist := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
      let p := (List.ofFn w₀).take (τ w₀)
      iid ν M hist ≠ 0 →
      (cond (iid ν M) hist).real (proposalSuffix (τ w₀) m fit ⁻¹'
        {w | ¬policyFreshDense T i R N x C P p (Kc+1) w}) ≤ (m:ℝ)^(-1000:ℝ) := by
  obtain ⟨m0,ready⟩ := eventually_atTop.1 (readyAt_windows_of_child_estimates e lat hd J hJ step
    (Kc+1) Cv hK hCv)
  filter_upwards [controller_fresh_radius_range hd R0 (max 4 m0)] with R scales
  intro a ha Cg ν earlier stages m low high
  obtain ⟨hlarge,hlo,hlt⟩ := scales m low high
  refine ⟨(stages (m-1) ((Nat.sub_le ..).trans high)).2, ?_⟩
  intro i N M x C P τ stop w₀ fit hist p positive
  let bad : Set (Fin m → Rows I L) := {w | ¬policyFreshDense T i R N x C P p (Kc+1) w}
  have same := fresh_event_conditional ν τ stop w₀ fit positive bad (Set.toFinite bad).measurableSet
  change ((cond (iid ν M) hist) _).toReal ≤ _
  rw [same]
  have child := spliceChildAt_of_childData T a ha Cv Kc m ((le_max_left ..).trans hlarge)
    (earlier _ hlo hlt)
  apply le_trans _ (ready m ((le_max_right ..).trans hlarge) ν child (policyAt P p).1.2.1)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w fail good
  exact fail (spliceWordGood_of_readyAt T _ _ _ w good)

end ORRW.Theorem11.Coupling
