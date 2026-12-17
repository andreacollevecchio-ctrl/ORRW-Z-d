import FullClockOccupation
import InitialBlockScale
import InitialControllerScales
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
open OuterEntrance JumpClock
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {Cv K : ℝ} {count : ℕ} {lat : Set (Cell d)}
variable (P : CoverPolicy T i R N c (policyWindowTests R c Cv K count lat))

noncomputable def initialRecord (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L) :=
  stoppedRec (fun p => (policyAt P p).1)
    (policyDepth P (padRestrict (N+1) (hScale (R:ℝ)+1) w)) (List.ofFn w)

private theorem retained_intro {y : ℕ → Cell d} {b : Set (Cell d)} {k m : ℕ}
    (hk : k ∈ Finset.range (m+1)) (h : y k ∈ b) : k ∈ retainedTicks y m b :=
  Finset.mem_filter.mpr ⟨hk,h⟩

theorem initial_relax (sc : OccScale) (eq : sc.R = R) (ht : 1.2 ≤ sc.t)
    (inner : 1.175 ≤ sc.t-sc.ξ/2) (one : 1 ≤ (R:ℝ)) (dp : 0 < sc.D)
    (rp : 0 < (sc.r:ℝ)) (cost : (sc.D^2*(sc.r:ℝ)^2+1)*sc.Clog ≤ K)
    (w : (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L)) (good : ¬ occViolated sc ∅ ((policyPath T i R N c (policyWindowTests R c Cv K count lat) P) w) (policyDepth P (padRestrict (N+1) (hScale (R:ℝ)+1) w)+1))
    (j : ℕ) (live : j < policyDepth P (padRestrict (N+1) (hScale (R:ℝ)+1) w)) (loc : ‖(policyPath T i R N c (policyWindowTests R c Cv K count lat) P) w j‖ ≤ 1.02*R) :
    Relaxed (policyWindowTests R c Cv K count lat) (initialRecord P w) j := by
  have logb (z : Cell d) (hz : ‖z‖ ≤ 1.175*R) :=
    le_of_not_gt (fun h => good (Or.inl ⟨z,by rw [eq]; exact hz.trans (mul_le_mul_of_nonneg_right inner (Nat.cast_nonneg _)),h⟩))
  have relax := ORRW.InitialControllerScales.relaxed_of_log ((policyPath T i R N c (policyWindowTests R c Cv K count lat) P) w) R (1/100) K sc.D sc.r
    sc.Clog (policyDepth P (padRestrict (N+1) (hScale (R:ℝ)+1) w)+1) one dp rp le_rfl cost (by
      intro z hz
      have h := logb z hz
      rw [eq] at h
      unfold weightedOccupation occupationKernel at h
      rw [mul_pow] at h
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) h
      intro k hk
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hk
      exact retained_intro a ⟨by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact b.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)),by simp [outsideHoles]⟩)
    (Nat.lt_succ_of_lt live) loc
  let z := (policyAt P ((List.ofFn w).take j)).1
  refine ⟨z,stoppedRec_getElem?_of_lt _ _ _ live,?_⟩
  refine le_trans (sum_shift_le _ (ORRW.InitialControllerScales.trace ((policyPath T i R N c (policyWindowTests R c Cv K count lat) P) w) j)
    c z.1 (1/100*R) ?_) relax
  intro y hy
  obtain ⟨mem,dist⟩ := Finset.mem_filter.mp hy
  obtain ⟨t,tj,et⟩ := cellsThrough_stoppedRec live mem
  refine ⟨Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr tj),?_⟩,
    (Metric.mem_ball.mp dist).le⟩
  exact congrArg (fun x => x-c) et

set_option maxHeartbeats 1200000 in
theorem initial_no_failure (J : ℝ) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (jr : J ≤ (R:ℝ)) (slow : (hScale (R:ℝ):ℝ)*J ≤ (R:ℝ)/100)
    (fast : (hScale (rScale d R:ℝ):ℝ)*J ≤ (R:ℝ)/100)
    (frac : relaxedFraction R ≤ 1) (w : (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L))
    (ok : ∀ j < policyDepth P (padRestrict (N+1) (hScale (R:ℝ)+1) w), ‖(policyPath T i R N c (policyWindowTests R c Cv K count lat) P) w j‖ ≤ 1.02*R → Relaxed (policyWindowTests R c Cv K count lat) (initialRecord P w) j) :
    ¬ flConc (policyWindowTests R c Cv K count lat) (initialRecord P w) := by
  have safe (s h : ℕ) (dur : (h:ℝ)*J ≤ (R:ℝ)/100)
      (fit : s+h ≤ (initialRecord P w).length) (start : StartIn (policyWindowTests R c Cv K count lat) (initialRecord P w) s) :
      ¬ FailsAt (policyWindowTests R c Cv K count lat) (initialRecord P w) (relaxedFraction R) s h := by
    obtain ⟨z,hz,b⟩ := start
    obtain ⟨_,e⟩ := lt_of_stoppedRec_getElem? _ _ _ hz
    have hs : ‖(policyPath T i R N c (policyWindowTests R c Cv K count lat) P) w s‖ ≤ (R:ℝ) := by
      change ‖(policyAt P ((List.ofFn w).take s)).1.1-c‖ ≤ _
      rw [← dist_eq_norm,show (policyAt P ((List.ofFn w).take s)).1 = z from e]
      exact (Metric.mem_ball.mp b).le
    unfold initialRecord at fit
    rw [stoppedRec_length] at fit
    have all (j) (mem : j ∈ Finset.Ico s (s+h)) : Relaxed (policyWindowTests R c Cv K count lat) (initialRecord P w) j := by
      obtain ⟨sj,jh⟩ := Finset.mem_Ico.mp mem
      apply ok j (jh.trans_le fit)
      have move := path_move P w s h J (1.02*R) hj step (by linarith) (by linarith) (j-s) (by omega)
      rw [Nat.add_sub_of_le sj] at move
      have le : ((j-s:ℕ):ℝ) ≤ h := by exact_mod_cast (show j-s ≤ h by omega)
      have tri := norm_sub_norm_le (policyPath T i R N c _ P w j) (policyPath T i R N c _ P w s)
      rw [← dist_eq_norm] at tri
      linarith [mul_le_mul_of_nonneg_right le hj]
    unfold FailsAt
    apply not_lt_of_ge
    rw [Finset.sum_congr rfl (fun j hj => if_pos (all j hj) :
      ∀ j ∈ Finset.Ico s (s+h), (if Relaxed (policyWindowTests R c Cv K count lat) (initialRecord P w) j then (1:ℝ) else 0) = 1)]
    simpa using mul_le_of_le_one_left (Nat.cast_nonneg h : (0:ℝ) ≤ h) frac
  rintro (⟨s,fit,start,bad⟩ | bad)
  · exact safe _ _ slow fit start bad
  · apply bad
    exact ⟨∅,by simp,by simp,fun s h => (safe _ _ fast h.1 h.2.1 h.2.2).elim⟩
end OuterEntrance
end ORRW.Theorem11.Coupling
