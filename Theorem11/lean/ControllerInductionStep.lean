import ControllerParentFailureBound
import PeriodicMarkedSite

/-! The current child step with the two-scale separated-failures contribution paid. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

omit [MeasurableSingletonClass L] in
theorem childData_of_windowTest_bounds (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    (Cv Pc Kc : ℝ) (R count : ℕ) (lat : Set (Cell d))
    (bounds : ChildPolicyBounds T a ha Pc R (fun x => policyWindowTests R x Cv Kc count lat)) :
    ChildData T a ha Cv Pc Kc R := by
  have lg : 0 ≤ Real.log (R:ℝ) := by
    cases R with
    | zero => simp
    | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
  exact ⟨_,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => le_rfl,
    fun _ => (show (3/4:ℝ) ≤ relaxedFraction R by unfold relaxedFraction; linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) lg]),
    fun _ => rfl,bounds⟩

/-- Strengthening the spatial induction to fixed test families suffices for
the child-step interface of the periodic limit theorem. Earlier horizons
are obtained by restricting the input at R. -/
theorem child_step_of_windowTest_step (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    (Cv Kc Cg : ℝ) (R0 : ℕ) (count : ℕ → ℕ) (lat : ℕ → Set (Cell d))
    (step : ∀ R ≥ R0,
      (∀ j ≥ R0, j < R → ChildPolicyBounds T a ha (Pstar d) j
        (fun x => policyWindowTests j x Cv Kc (count j) (lat j))) →
      (∀ m ≤ 4*R^2, SpliceStage T (tickLaw I L a ha) m ∧ GreenBound T a ha Cg m) →
      ChildPolicyBounds T a ha (Pstar d) R (fun x => policyWindowTests R x Cv Kc (count R) (lat R))) :
    ∀ R ≥ R0, (∀ m ≤ 4*R^2, SpliceStage T (tickLaw I L a ha) m ∧ GreenBound T a ha Cg m) →
      ChildData T a ha Cv (Pstar d) Kc R := by
  have rec (R : ℕ) : R0 ≤ R →
      (∀ m ≤ 4*R^2, SpliceStage T (tickLaw I L a ha) m ∧ GreenBound T a ha Cg m) →
      ChildPolicyBounds T a ha (Pstar d) R (fun x => policyWindowTests R x Cv Kc (count R) (lat R)) := by
    induction R using Nat.strong_induction_on with
    | h R ih =>
      intro hr prev
      apply step R hr _ prev
      intro j hj small
      exact ih j small hj (fun m hm => prev m (hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small.le 2))))
  intro R hr prev
  exact childData_of_windowTest_bounds T a ha Cv _ Kc R _ _ (rec R hr prev)

/-- In the induction on R, at the current tests, the separated-failure
event is covered for every padded parent horizon. The two other units of
the trigger budget and the deterministic window inputs remain explicit. -/
theorem controller_step_of_remaining_triggers (T : Table (Cell d) I L) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) (e : Cell d ≃L[ℝ] Cell d)
    (R0 Q : ℕ) (hQ : 2 ≤ Q) (Cv Kc Cex k1 Jt : ℝ) (hCv : 0 ≤ Cv)
    (hCex : 0 ≤ Cex) (hk1 : 0 ≤ k1) (hJ : 0 ≤ Jt)
    (hstep : ∀ row z, dist (tick (changeCoordinates W T) row z).1 z.1 ≤ Jt) :
    let S := changeCoordinates W T
    let Pc := Pstar d
    ∀ᶠ R : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1/2 ≤ a.toReal →
      ∀ (count : ℕ → ℕ) (lat : ℕ → Set (Cell d)),
      let ν := tickLaw I L a ha
      let tests := fun j x => policyWindowTests j x Cv Kc (count j) (lat j)
      (∀ j ≥ R0, j < R → ChildPolicyBounds S a ha Pc j (tests j)) →
      (∀ n, 100*R^2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
        let N := M+R^2
        let H := N+1+(hScale (R:ℝ)+1)
        ∀ P : CoverPolicy S i R N x (tests R x), ∀ U : Finset (Cell d),
        (∀ y, y ∈ U ↔ dist y x ≤ 2*R ∧ ∃ z : Fin d → ℤ, e.symm y = latticePoint z) →
        let fails := fun j => parentSeparatedFailures S P j (tests j) U H ⌈4/eta d⌉₊
        ∃ rest, (iid ν H).real rest ≤ 2*(R:ℝ)^(-Pc-5) ∧
          PolicyInputsW S i R N x (tests R x) Cex k1 Jt P
            ((fails (R/Q) ∪ fails (rScale d R)) ∪ rest)) →
      ChildPolicyBounds S a ha Pc R (tests R) := by
  intro S Pc
  obtain ⟨B,_,cover⟩ := policyCover_of_inputsW (I:=I) (L:=L) (by omega : 1 ≤ d) Cex k1 hCex hk1
  have size := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max (max 2 (Cv+2)) (max B (Real.exp (4/eta d))))
  have buffer := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (ORRW.ObservedRowController.ordinary_window_buffer S)
  filter_upwards [parent_two_scale_failure_of_policyBounds (T:=S) hd R0 Q hQ e,
    marked_site_periodic T (by omega) hlat connected rv (25*(Pc+9)),size,buffer,
    childEstimateAt_of_policyCover_eventually S] with R separated site large inside applyCover
  intro a ha half count lat ν tests earlier rest n hn i x M hM
  obtain ⟨U,mem,bound⟩ := separated x
  let N := M+R^2
  let H := N+1+(hScale (R:ℝ)+1)
  have pc0 : 0 ≤ Pc := by dsimp [Pc,Pstar]; positivity
  have budget := transformed_parent_budget T W inv ν hCv pc0 ((le_max_left ..).trans large) (site a ha half)
  apply applyCover ν i N x (tests R x) Cv Pc budget
  apply cover S ν i R N x (tests R x) Cv Pc Jt (by exact (le_max_left ..).trans ((le_max_right ..).trans large))
    hJ hstep (inside x) rfl rfl rfl rfl rfl le_rfl ((le_max_right ..).trans ((le_max_right ..).trans large))
  intro P
  let fails := fun j => parentSeparatedFailures S P j (tests j) U H ⌈4/eta d⌉₊
  let both := fails (R/Q) ∪ fails (rScale d R)
  obtain ⟨other,cost,inputs⟩ := rest n hn i x M hM P U mem
  have paid : (iid ν H).real both ≤ (R:ℝ)^(-Pc-5) := bound a ha tests earlier i N H (tests R x) P
  refine ⟨both ∪ other,?_,inputs⟩
  have h := (measureReal_union_le (μ:=iid ν H) both other).trans (add_le_add paid cost)
  convert h using 1; ring_nf

end ORRW.Theorem11.Coupling
