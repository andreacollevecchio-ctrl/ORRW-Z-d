import InitialRecordRelaxation
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
open OuterEntrance JumpClock
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
namespace OuterEntrance

omit [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem initial_record_failure {T : Table (Cell d) I L} {i : I} {R N : ℕ} {c : Cell d}
    {Cv K : ℝ} {count : ℕ} {lat : Set (Cell d)}
    (P : CoverPolicy T i R N c (policyWindowTests R c Cv K count lat))
    (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L)
    (hw : childPolicyFails P (padRestrict (N+1) (hScale (R:ℝ)+1) w)) :
    flConc (policyWindowTests R c Cv K count lat) (initialRecord P w) := by
  let C := policyWindowTests R c Cv K count lat
  have hdepth := policyDepth_le P (padRestrict (N+1) (hScale (R:ℝ)+1) w)
  have h1 := (childPolicyFails_iff_record (freshSetup T (Metric.closedBall c (4 * (R : ℝ))))
    (recTest (cpConc C)) (fun xs => flConc C xs ∧ ¬ cpConc C xs) P
    (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)).mp hw
  have e : (([] : List (ORRW.ChildRestriction.St (Cell d) I)) ++
      (List.range (policyDepth P (padRestrict (N + 1) (hScale (R : ℝ) + 1) w))).map
        (fun j => (policyAt P (((List.ofFn (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)).take
          (policyDepth P (padRestrict (N + 1) (hScale (R : ℝ) + 1) w))).take j)).1)) =
      stoppedRec (fun p => (policyAt P p).1)
        (policyDepth P (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)) (List.ofFn w) := by
    rw [List.nil_append, ofFn_padRestrict]
    exact stoppedRec_take (fun p => (policyAt P p).1) (List.ofFn w) (N + 1) _ hdepth
  have hrec := (congrArg (fun xs => flConc C xs ∧ ¬ cpConc C xs) e).mp h1
  exact hrec.1

set_option maxHeartbeats 400000 in
theorem initial_child_of_occupation (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    (R : ℕ) (Cv K : ℝ) (count : ℕ) (lat : Set (Cell d))
    (sc : OccScale) (eq : sc.R = R) (ht : 1.2 ≤ sc.t)
    (inner : 1.175 ≤ sc.t-sc.ξ/2) (one : 1 ≤ (R:ℝ)) (dp : 0 < sc.D)
    (rp : 0 < (sc.r:ℝ)) (cost : (sc.D^2*(sc.r:ℝ)^2+1)*sc.Clog ≤ K)
    (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (jr : J ≤ (R:ℝ)) (slow : (hScale (R:ℝ):ℝ)*J ≤ (R:ℝ)/100)
    (fast : (hScale (rScale d R:ℝ):ℝ)*J ≤ (R:ℝ)/100)
    (frac : relaxedFraction R ≤ 1) (A : ℝ) (target : Pstar d ≤ A)
    (occ : ∀ (i : I) (N : ℕ) (c : Cell d),
      let C := policyWindowTests R c Cv K count lat
      ∀ P : CoverPolicy T i R N c C,
      let Y := policyPath T i R N c C P
      let τ := violationStop sc Y (policyHorizon T i R N c C P) ∅
      (iid (tickLaw I L a ha) (N+1+(hScale (R:ℝ)+1))).real (occBadSet sc ∅ Y τ)
        ≤ (R:ℝ)^(-A)) :
    ChildPolicyBounds T a ha (Pstar d) R (fun c => policyWindowTests R c Cv K count lat) := by
  intro n _ i c M _
  let N := M+R^2
  let C := policyWindowTests R c Cv K count lat
  change ∀ P : CoverPolicy T i R N c C, (iid (tickLaw I L a ha) (N+1)).real {w | childPolicyFails P w} ≤ (R:ℝ)^(-Pstar d)
  intro P
  refine le_trans (iid_pad_real (tickLaw I L a ha) (N+1) (hScale (R:ℝ)+1) {w | childPolicyFails P w}).symm.le ?_
  refine le_trans (measureReal_mono ?_) ((occ i N c P).trans
    (Real.rpow_le_rpow_of_exponent_le one (neg_le_neg target)))
  intro w hw
  by_contra good
  have hrec := initial_record_failure P w hw
  have live := not_violated_of_not_bad (s:=sc) (centres:=∅) (Y:=policyPath T i R N c C P)
    (T₀:=policyHorizon T i R N c C P) (w:=w) good
  exact initial_no_failure P J hj step jr slow fast frac w
    (initial_relax P sc eq ht inner one dp rp cost w live) hrec

theorem initial_windows_eventually (hd : 1 ≤ d) {J : ℝ} (hj : 0 ≤ J) :
    ∀ᶠ R : ℕ in atTop, (hScale (R:ℝ):ℝ)*J ≤ (R:ℝ)/100 ∧
      (hScale (rScale d R:ℝ):ℝ)*J ≤ (R:ℝ)/100 ∧ relaxedFraction R ≤ 1 := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.96)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually_ge_atTop (200*J),logs.eventually_ge_atTop 4,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (hr_disp_eventually hd J),
    eventually_ge_atTop 1] with R large lg fast one
  have r : (1:ℝ) ≤ R := by exact_mod_cast one
  have p := zero_lt_one.trans_le r
  change 200*J ≤ (R:ℝ)^(0.96:ℝ) at large
  have b := mul_le_mul_of_nonneg_right large (Real.rpow_nonneg p.le (0.04:ℝ))
  rw [← Real.rpow_add p] at b
  rw [show (0.96:ℝ)+0.04 = 1 by norm_num,Real.rpow_one] at b
  refine ⟨?_,by rwa [mul_comm],?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right (ceil_rpow_le r (by norm_num : (0:ℝ) ≤ 0.04)) hj) ?_
    linarith only [b]
  · change 4 ≤ Real.log (R:ℝ) at lg
    unfold relaxedFraction
    have z : 1/Real.log (R:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) lg
    linarith
end OuterEntrance
end ORRW.Theorem11.Coupling
