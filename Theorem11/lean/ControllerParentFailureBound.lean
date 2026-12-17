import ControllerNestedRecord

/-! The separated-child failure contribution on the observed parent policy. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.PolicyRecord ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ControllerTriggers ORRW.ParentWindowTiling

variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

/-- Each selected centre can fail at its own prefix of the same parent word. -/
def parentSeparatedFailures (T : Table (Cell d) I L) {i : I} {R N : ℕ} {c : Cell d}
    {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (ell : ℕ)
    (Cw : Cell d → Conc (Cell d)) (U : Finset (Cell d)) (H k : ℕ) : Set (Fin H → Row) :=
  {w | ∃ f : Fin k → U, Function.Injective f ∧
    (∀ j l, j ≠ l → 30*(ell:ℝ) ≤ dist (f j).val (f l).val) ∧
    ∀ j, ∃ n ≤ H,
      let past := nestedPolicyPast T P ell (fun z : U => z.val) ((List.ofFn w).take n) (f j)
      flConc (Cw (f j)) past ∧ ¬cpConc (Cw (f j)) past}

variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- A single child scale costs at most half of the manuscript failure budget.
Here U is any finite set of monitored centres in B(c,2R). -/
theorem parentSeparatedFailures_half {T : Table (Cell d) I L} {a : ℝ≥0∞} {ha : a ≤ 1}
    {R N ell : ℕ} {Cw : Cell d → Conc (Cell d)} {c : Cell d} {C : Conc (Cell d)} {i : I}
    (P : CoverPolicy T i R N c C) (H : ℕ) (U : Finset (Cell d)) (inBall : ∀ y ∈ U, dist y c ≤ 2*R)
    (hd : 4 ≤ d) (hR : 1 ≤ R) (low : (R:ℝ)^eta d ≤ ell) (fit : 2*ell ≤ R)
    (Cpack : ℝ) (cp0 : 0 ≤ Cpack) (pack : (U.card:ℝ) ≤ Cpack*(R:ℝ)^(d:ℝ))
    (big : (2*Cpack)^⌈4/eta d⌉₊ ≤ (R:ℝ)) (child : ChildPolicyBounds T a ha (Pstar d) ell Cw) :
    (iid (tickLaw I L a ha) H).real (parentSeparatedFailures T P ell Cw U H ⌈4/eta d⌉₊)
      ≤ (R:ℝ)^(-Pstar d-5)/2 := by
  let k := ⌈4/eta d⌉₊
  let u := fun j : U => j.val
  let M := nestedPolicyMonitor T P ell u Cw
  let s := nestedPolicyInitial T P ell u Cw H
  let ν := tickLaw I L a ha
  have subBall (j : U) : Metric.closedBall (u j) (4*(ell:ℝ)) ⊆ Metric.closedBall c (4*(R:ℝ)) := by
    intro z hz
    have h := dist_triangle z (u j) c
    have h2 := inBall (u j) j.property
    have h3 : 2*(ell:ℝ) ≤ R := by exact_mod_cast fit
    rw [Metric.mem_closedBall] at hz ⊢
    linarith only [h,hz,h2,h3]
  have subset : parentSeparatedFailures T P ell Cw U H k ⊆ fullChildFailure u ell k M s H := by
    rintro w ⟨f,inj,sep,fails⟩
    refine ⟨f,inj,sep,?_⟩
    intro j
    obtain ⟨n,hn,hf,hc⟩ := fails j
    apply childRead_failed_prefix M [] s (List.ofFn w) n (f j)
    apply nestedPolicy_failure_recorded T P ell u Cw H _ _ (f j) (subBall _) hf hc
    exact (List.length_take_le ..).trans hn
  apply (measureReal_mono subset (measure_ne_top _ _)).trans
  have kpos : 0 < k := Nat.ceil_pos.mpr (div_pos (by norm_num) (eta_pos (by omega)))
  apply fullChildFailure_half ν u M (fun p => (policyAt P p).1.1) (fun _ _ h => h) s H k d kpos
    R (eta d) (Pstar d) Cpack (by exact_mod_cast hR) low (by unfold Pstar; positivity) cp0
    (by simpa using pack) (childFailureManuscriptSlack d hd).2 big
  intro j v trial
  apply childTrial_bound_of_policyBounds child i (u j) H
  have entry := nestedPolicyInitial_allowed T P ell u Cw H j
  cases trial with
  | finish en => exact .finish ((M.test j).enter_trans entry en)
  | depart en live vals next => exact .depart ((M.test j).enter_trans entry en) live vals next

/-- At both manuscript radii simultaneously, on the actual parent policy and
the full transformed lattice in the monitored ball. Only earlier spatial
child estimates are used. The horizon may be the full padded word length. -/
theorem parent_two_scale_failure_of_policyBounds {T : Table (Cell d) I L}
    (hd : 4 ≤ d) (R0 Q : ℕ) (hQ : 2 ≤ Q) (e : Cell d ≃L[ℝ] Cell d) :
    ∀ᶠ R : ℕ in atTop, ∀ c : Cell d, ∃ U : Finset (Cell d),
      (∀ y, y ∈ U ↔ dist y c ≤ 2*R ∧ ∃ z : Fin d → ℤ, e.symm y = latticePoint z) ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1) (tests : ℕ → Cell d → Conc (Cell d)),
      (∀ j ≥ R0, j < R → ChildPolicyBounds T a ha (Pstar d) j (tests j)) →
      let ell := fun fine : Bool => if fine then rScale d R else R/Q
      ∀ (i : I) (N H : ℕ) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C),
        let E := fun b => parentSeparatedFailures T P (ell b) (tests (ell b)) U H ⌈4/eta d⌉₊
        (iid (tickLaw I L a ha) H).real (E false ∪ E true) ≤ (R:ℝ)^(-Pstar d-5) := by
  obtain ⟨Cpack,cp0,all⟩ := controller_tracked_centres e
  let k := ⌈4/eta d⌉₊
  filter_upwards [controller_child_radii (d:=d) (by omega) R0 Q hQ,
    eventually_ge_atTop (max 1 ⌈(2*Cpack)^k⌉₊)] with R radii size
  intro c
  have hR : 1 ≤ R := (le_max_left ..).trans size
  obtain ⟨U,mem,pack⟩ := all c R hR
  refine ⟨U,mem,?_⟩
  intro a ha tests earlier ell
  have between (b : Bool) : rScale d R ≤ ell b ∧ ell b ≤ R/Q := by
    cases b
    · exact ⟨radii.2.1,le_rfl⟩
    · exact ⟨le_rfl,radii.2.1⟩
  let cd := fun b => earlier (ell b) (radii.1.trans (between b).1) ((between b).2.trans_lt radii.2.2)
  intro i N H C P E
  have half (b : Bool) : (iid (tickLaw I L a ha) H).real (E b) ≤ (R:ℝ)^(-Pstar d-5)/2 := by
    apply parentSeparatedFailures_half P H U (fun y hy => ((mem y).mp hy).1) hd hR
      ((Nat.le_ceil _).trans (by exact_mod_cast (between b).1)) _ Cpack cp0 pack
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans size)) (cd b)
    calc 2 * ell b ≤ Q*(R/Q) := Nat.mul_le_mul hQ (between b).2
      _ ≤ R := Nat.mul_div_le R Q
  exact (measureReal_union_le (E false) (E true)).trans (by linarith only [half false,half true])

/-- At both manuscript radii simultaneously, on the actual parent policy and
the full transformed lattice in the monitored ball. Only earlier spatial
child estimates are used. The horizon may be the full padded word length. -/
theorem parent_two_scale_failure_of_earlier_children {T : Table (Cell d) I L}
    (hd : 4 ≤ d) (R0 Q : ℕ) (hQ : 2 ≤ Q) (e : Cell d ≃L[ℝ] Cell d) :
    ∀ᶠ R : ℕ in atTop, ∀ c : Cell d, ∃ U : Finset (Cell d),
      (∀ y, y ∈ U ↔ dist y c ≤ 2*R ∧ ∃ z : Fin d → ℤ, e.symm y = latticePoint z) ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1) (Cv Kc : ℝ),
      (∀ j ≥ R0, j < R → ChildData T a ha Cv (Pstar d) Kc j) →
      let ell := fun fine : Bool => if fine then rScale d R else R/Q
      ∃ cd : ∀ b, ChildData T a ha Cv (Pstar d) Kc (ell b),
      ∀ (i : I) (N H : ℕ) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C),
        let E := fun b => parentSeparatedFailures T P (ell b) (cd b).choose U H ⌈4/eta d⌉₊
        (iid (tickLaw I L a ha) H).real (E false ∪ E true) ≤ (R:ℝ)^(-Pstar d-5) := by
  filter_upwards [parent_two_scale_failure_of_policyBounds (T:=T) hd R0 Q hQ e,
    controller_child_radii (d:=d) (by omega) R0 Q hQ] with R main radii
  intro c
  obtain ⟨U,mem,bound⟩ := main c
  refine ⟨U,mem,?_⟩
  intro a ha Cv Kc earlier ell
  let tests := fun j => if h : R0 ≤ j ∧ j < R then (earlier j h.1 h.2).choose
    else fun x => policyWindowTests j x Cv Kc 0 ∅
  have bounds : ∀ j ≥ R0, j < R → ChildPolicyBounds T a ha (Pstar d) j (tests j) := by
    intro j lo hi
    simpa only [tests, dif_pos (And.intro lo hi)] using childPolicyBounds_of_childData (earlier j lo hi)
  have range (b : Bool) : R0 ≤ ell b ∧ ell b < R := by
    cases b
    · exact ⟨radii.1.trans radii.2.1,radii.2.2⟩
    · exact ⟨radii.1,radii.2.1.trans_lt radii.2.2⟩
  let cd := fun b => earlier (ell b) (range b).1 (range b).2
  refine ⟨cd,?_⟩
  intro i N H C P
  have htest (b : Bool) : tests (ell b) = (cd b).choose := dif_pos (range b)
  simpa only [←htest] using bound a ha tests bounds i N H C P

end ORRW.Theorem11.Coupling
