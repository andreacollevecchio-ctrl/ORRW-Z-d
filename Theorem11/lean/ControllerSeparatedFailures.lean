import PolicyChildData
import ControllerTriggers

/-! Separated failures in the two smaller-scale monitors of the controller induction. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.Theorem11.Occupation
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.ControllerTriggers

/-- An unused departure budget can be added after every branch of a finite trial.
The probability and initial state are exactly preserved. -/
theorem childTrial_extend_budget {W S : Type*} [Fintype W] {C : ChildTest W S}
    {p : W → ℝ} {n : ℕ} {s : S} {u : ℝ} (h : ChildTrial C p n s u) (b : ℕ) :
    ChildTrial C p (n+b) s u := by
  induction h with
  | finish entry => exact .finish entry
  | depart entry live v _ ih =>
    simpa only [Nat.succ_add] using ChildTrial.depart entry live v ih

variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

noncomputable abbrev controllerChildTest (T : Table (Cell d) I L) (ell : ℕ)
    (x : Cell d) (C : Conc (Cell d)) :=
  childTest (freshSetup T (Metric.closedBall x (4 * (ell : ℝ))))
    (recTest (fun xs => flConc C xs ∧ ¬cpConc C xs)) (recTest (cpConc C))

/-- The finite-horizon part of the controller conclusion for a specified
family of tests, before forgetting the fast-window fields. -/
def ChildPolicyBounds (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    (P : ℝ) (ell : ℕ) (tests : Cell d → Conc (Cell d)) : Prop :=
  ∀ n, 100*ell^2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
    ChildEstimateAt T i (tickLaw I L a ha) ell (M+ell^2) x (tests x) P

omit [MeasurableSingletonClass L] in
theorem childPolicyBounds_of_childData {T : Table (Cell d) I L} {a : ℝ≥0∞} {ha : a ≤ 1}
    {Cv P Kc : ℝ} {ell : ℕ} (cd : ChildData T a ha Cv P Kc ell) :
    ChildPolicyBounds T a ha P ell cd.choose :=
  cd.choose_spec.2.2.2.2.2.2.2

/-- The padded-horizon estimate for a prescribed family bounds every finite
departure budget, including budget zero, with exactly the same exponent. -/
theorem childTrial_bound_of_policyBounds {T : Table (Cell d) I L} {a : ℝ≥0∞} {ha : a ≤ 1}
    {P : ℝ} {ell : ℕ} {tests : Cell d → Conc (Cell d)}
    (all : ChildPolicyBounds T a ha P ell tests) (i : I) (x : Cell d)
    (b : ℕ) {u : ℝ} (trial : ChildTrial (controllerChildTest T ell x (tests x))
      (childRowMass (tickLaw I L a ha)) b ((0,i,∅),[]) u) : u ≤ (ell : ℝ)^(-P) := by
  let n := 100*ell^2+1
  let M := n+1+b
  have padded := all n (Nat.lt_succ_self _) i x M (Nat.le_add_right _ _)
  have grow : b ≤ M+ell^2+1 := by dsimp [M]; omega
  have extended := childTrial_extend_budget trial (M+ell^2+1-b)
  rw [Nat.add_sub_of_le grow] at extended
  exact childTrial_bound_of_policies (tickLaw I L a ha) padded extended

/-- Both child radii belong to the strict spatial induction. The lower power
bound used in the joint-failure estimate also holds for the coarse radius. -/
theorem controller_child_radii {d : ℕ} (hd : 1 ≤ d) (R0 Q : ℕ) (hQ : 2 ≤ Q) :
    ∀ᶠ R : ℕ in atTop, R0 ≤ rScale d R ∧ rScale d R ≤ R/Q ∧ R/Q < R := by
  obtain ⟨Rs, _, ready⟩ := rScale_between hd R0
  filter_upwards [eventually_ge_atTop Rs, eventually_ge_atTop (4*Q^2+1)] with R hRs hlarge
  have R1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hsmall : (rScale d R : ℝ) ≤ 2 * Real.sqrt R := by
    rw [Real.sqrt_eq_rpow]
    exact (rScale_le hd R1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le R1 (by linarith [eta_le hd])) (by norm_num))
  have hR : (2*(Q:ℝ))^2 ≤ (R:ℝ) := by
    have h : (4:ℝ)*Q^2+1 ≤ R := by exact_mod_cast hlarge
    linarith only [h]
  have root : 2*(Q:ℝ) ≤ Real.sqrt R :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hR
  have hprod := mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg (R:ℝ))
  have hs := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg Q)
  have fit : rScale d R * Q ≤ R := by
    exact_mod_cast (show (rScale d R:ℝ)*Q ≤ R by nlinarith only [hprod, hs, Real.sq_sqrt (Nat.cast_nonneg R)])
  exact ⟨(ready R hRs).1, (Nat.le_div_iff_mul_le (by omega)).mpr fit,
    Nat.div_lt_self (by omega) (by omega)⟩

/-- Two-scale failure control. The two monitors may use different entry rules
and departure budgets, and fine tags may stop at different times. The only
monitor identifications are their actual tests, interiors and recorded failures. -/
theorem controller_failureControls_of_earlier_children {T : Table (Cell d) I L}
    (hd : 4 ≤ d) (R0 Q : ℕ) (hQ : 2 ≤ Q) (Cpack : ℝ) (hpack : 0 ≤ Cpack) :
    ∀ᶠ R : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1) (Cv Kc : ℝ)
      (_earlier : ∀ r ≥ R0, r < R → ChildData T a ha Cv (Pstar d) Kc r),
      let ell := fun fine : Bool => if fine then rScale d R else R/Q
      ∃ cd : ∀ b, ChildData T a ha Cv (Pstar d) Kc (ell b),
      ∀ {J Ann : Type} [Fintype J] (N : ℕ) (centre : J → Cell d)
        (_pack : (Fintype.card J : ℝ) ≤ Cpack*(R:ℝ)^(d:ℝ))
        (test : Option Ann → Test (Fin N → Rows I L) J)
        (mon : Bool → ChildMonitor (Rows I L) (CRec (Cell d) I) J)
        (position : Bool → List (Rows I L) → Cell d)
        (budget : Bool → J → ℕ) (start : Bool → J → I),
      let initial := fun b j => (budget b j, (((0,start b j,∅),[]) : CRec (Cell d) I))
      (∀ b j, (mon b).test j = controllerChildTest T (ell b) (centre j) ((cd b).choose (centre j))) →
      (∀ b j h, (mon b).inside j h → position b h ∈ Metric.closedBall (centre j) (4*(ell b:ℝ))) →
      (∀ tag, (test tag).ell = (ell tag.isSome : ℝ)) →
      (∀ tag w, (test tag).record w = childRecord (mon tag.isSome) (initial tag.isSome)
        (List.ofFn w) ((test tag).record w).visits) →
      Nonempty (FailureControls (iid (tickLaw I L a ha) N) centre test
        ⌈4 / eta d⌉₊ ((R:ℝ)^(-Pstar d-5))) := by
  let k := ⌈4 / eta d⌉₊
  have kpos : 0 < k := Nat.ceil_pos.mpr (div_pos (by norm_num) (eta_pos (by omega)))
  filter_upwards [controller_child_radii (d:=d) (by omega) R0 Q hQ,
    eventually_ge_atTop (max 1 ⌈(2*Cpack)^k⌉₊)] with R radii big
  intro a ha Cv Kc earlier ell
  have between (b : Bool) : R0 ≤ ell b ∧ ell b < R := by
    cases b
    · exact ⟨radii.1.trans radii.2.1, radii.2.2⟩
    · exact ⟨radii.1, radii.2.1.trans_lt radii.2.2⟩
  let cd := fun b => earlier (ell b) (between b).1 (between b).2
  refine ⟨cd, ?_⟩
  intro J Ann _ N centre pack test mon position budget start initial htest inside scale records
  refine ⟨FailureControls.ofMonitors _ centre test _ _ mon initial (fun b => (ell b : ℝ)) scale records ?_⟩
  intro b
  have lower : (R:ℝ)^eta d ≤ (ell b:ℝ) := by
    have bound : (R:ℝ)^eta d ≤ (rScale d R : ℝ) := Nat.le_ceil _
    cases b
    · exact bound.trans (by exact_mod_cast radii.2.1)
    · exact bound
  apply fullChildFailure_half _ centre (mon b) (position b) (inside b) (initial b) N k d kpos
    R (eta d) (Pstar d) Cpack (by exact_mod_cast (le_max_left 1 _).trans big)
    lower (by unfold Pstar; positivity) hpack pack (childFailureManuscriptSlack d hd).2
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans big))
  intro j u trial
  rw [htest b j] at trial
  exact childTrial_bound_of_policyBounds (childPolicyBounds_of_childData (cd b)) (start b j) (centre j) (budget b j) trial

end ORRW.Theorem11.Coupling
