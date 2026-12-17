import PolicyInterruptedExcursions
import PolicyOuterWindowSupply

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
open ORRW.ParentWindowLocal
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d)
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "Y" => policyPath T i R N c C P

/-- Complete the finite path with an exterior value. The extra index is only
used to express the strict window inequality in WindowInputs. -/
noncomputable def completed (w : Word) (outside : Cell d) (j : ℕ) :=
  if j ≤ endpoint P w then Y w j else outside

noncomputable def centredTrace (w : Word) (j : ℕ) :=
  (cellsThrough (through P w (endpoint P w)) j).image (fun y => y-c)

theorem trace_witness (w : Word) (j : ℕ) (y : Cell d) (hy : y ∈ centredTrace P w j) :
    ∃ k ≤ j, k ≤ endpoint P w ∧ Y w k = y := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
  simp only [cellsThrough, List.mem_toFinset, List.mem_map] at hu
  obtain ⟨z,hz,rfl⟩ := hu
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp hz
  have get : (through P w (endpoint P w))[k]? = some z := by
    rw [List.getElem?_eq_getElem (by rw [List.length_take] at hk; omega)]
    simpa only [List.getElem_take] using congrArg some eq
  rw [List.length_take,through_length] at hk
  have kd : k ≤ endpoint P w := by omega
  rw [Option.some.inj (get.symm.trans (through_get P w kd))]
  exact ⟨k,by omega,kd,rfl⟩

theorem completed_log (w : Word) (outside : Cell d)
    (far : F.sc.t * F.sc.R < ‖outside‖)
    (reaches : terminal P F w = endpoint P w)
    (good : w ∉ occBadSet F.sc F.centres Y (clock P F))
    (z : Cell d) (hz : ‖z‖ ≤ (F.sc.t-F.sc.ξ/2)*F.sc.R) :
    let X := completed P w outside
    (∑ j ∈ (Finset.range (endpoint P w+1+1)).filter
      (fun j => ‖X j‖ ≤ F.sc.t*F.sc.R ∧ ∀ u ∈ F.centres, F.sc.L*F.sc.r < dist (X j) u),
      1/(F.sc.D^2*(F.sc.r:ℝ)^2 + dist (X j) z ^ 2)) ≤ F.sc.Clog * Real.log F.sc.R := by
  intro X
  have hv := log_at_terminal P F good
  rw [reaches] at hv
  have h := logEst_of_not_violated F.sc F.centres _ _ hv X (endpoint P w) le_rfl
    (fun k hk => if_pos hk) z hz
  simp only [Finset.sum_filter] at h ⊢
  rw [Finset.sum_range_succ, if_neg (fun a => ?_), add_zero]
  · exact h
  · have eq : X (endpoint P w+1) = outside := if_neg (by omega)
    exact (not_le.mpr far) (eq ▸ a.1)

theorem fineOpen_of_observed (w : Word) (outside x : Cell d) {j : ℕ}
    (hj : j ≤ endpoint P w)
    (rel : Relaxed (F.test F.sc.r x) (through P w (endpoint P w)) j) :
    fineOpen (centredTrace P w) (completed P w outside) (1/100) F.sc.r F.K j := by
  obtain ⟨z,hz,bound⟩ := rel
  have eq : completed P w outside j = z.1-c := by
    rw [Option.some.inj (hz.symm.trans (through_get P w hj))]
    exact if_pos hj
  let A := cellsThrough (through P w (endpoint P w)) j
  let B := A.filter (fun u => u ∈ Metric.ball z.1 ((1/100:ℝ)*F.sc.r))
  have filt : (centredTrace P w j).filter (fun y => dist y (z.1-c) < (1/100:ℝ)*F.sc.r) =
      B.image (fun y => y-c) := by
    ext y
    simp only [centredTrace, B, A, Finset.mem_filter,Finset.mem_image,Metric.mem_ball]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hd⟩
      exact ⟨u,⟨hu,by rwa [dist_sub_right] at hd⟩,rfl⟩
    · rintro ⟨u,⟨hu,hd⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩, by rwa [dist_sub_right]⟩
  unfold fineOpen ORRW.ParentFastRelaxation.Vpot
  rw [eq,filt,Finset.sum_image (by intro a _ b _ h; exact sub_left_inj.mp h)]
  simp only [dist_sub_right]
  exact bound

/-- No restriction on the starting cell's distance from the prescribed list.
The absence of a flag on the final observed record suffices. -/
theorem unflagged_count (w : Word) (outside : Cell d)
    (J : ℝ) (hJ : 0 ≤ J) (step : ∀ r z, dist (tick T r z).1 z.1 ≤ J)
    (buffer : J * hScale F.sc.r ≤ (R:ℝ)/100)
    (fit : J * hScale F.sc.r + (F.sc.r:ℝ)/100 ≤ 4*F.sc.r)
    (rp : 0 < (F.sc.r:ℝ)) (hp : 0 < hScale F.sc.r)
    (a : ℕ) (start : ‖Y w a‖ ≤ 1.01*(R:ℝ))
    (ends : a + hScale F.sc.r ≤ endpoint P w)
    (nf : ¬ F.flagged (through P w (endpoint P w)) (absoluteCell P w a)) :
    relaxedFraction F.sc.r * hScale F.sc.r ≤
      (((Finset.Ico a (a+hScale F.sc.r)).filter
        (fineOpen (centredTrace P w) (completed P w outside) (1/100) F.sc.r F.K)).card:ℝ) := by
  let x := absoluteCell P w a
  let V := F.test F.sc.r x
  let n := a+hScale F.sc.r-1
  have eq : a + hScale F.sc.r = n+1 := by dsimp [n]; omega
  have le : n ≤ endpoint P w := by omega
  have close (z) (hz : z ∈ (through P w n).drop a) :
      dist z.1 x ≤ J*hScale F.sc.r := by
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hz
    have idx : (through P w n)[a+j]? = some z := by
      simpa only [List.getElem?_drop] using
        ((List.getElem?_eq_getElem hj).trans (congrArg some he))
    rw [List.length_drop,through_length] at hj
    rw [Option.some.inj (idx.symm.trans (through_get P w (by omega)))]
    exact record_window_local T J hJ step (fun p => (policyAt P p).1) c R (Nat.cast_nonneg _)
      _ buffer (fun p row h => policyAt_step (freshSetup T (Metric.closedBall c (4*(R:ℝ))))
        _ _ P p row h) (List.ofFn w) a (a+j)
      (by rw [Metric.mem_closedBall,dist_eq_norm]; exact start) (by omega) (by omega)
  have win := fine_window_unflagged P F le
    (fun f => nf (flag_persists P F w le x f)) (b:=a) eq
    ⟨_, through_get P w (by omega), Metric.mem_ball_self rp⟩
    (fun z hz => Metric.mem_closedBall.mpr (by linarith [close z hz]))
    (by
      intro z hz y hy
      change dist y z.1 < (1/100:ℝ)*F.sc.r at hy
      rw [Metric.mem_closedBall]
      linarith [close z hz,dist_triangle y z.1 x])
  rw [← relaxed_sum_eq_rc] at win
  refine win.trans ?_
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro j hj
  split_ifs with r h h
  · exact le_rfl
  · exact (h (fineOpen_of_observed P F w outside x
      ((Finset.mem_Ico.mp hj).2.le.trans ends) r)).elim
  · norm_num
  · exact le_rfl

end OuterEntrance
end ORRW.Theorem11.Coupling
