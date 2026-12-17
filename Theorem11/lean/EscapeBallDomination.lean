import BrownianBallVolume
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Metric

/-- Local lower bounds for small balls give a lower bound on the full
measure, including sets whose boundary may have positive measure. -/
theorem endpoint_domination_of_balls (μ : Measure (Cell d)) [IsFiniteMeasure μ]
    {D : Set (Cell d)} (mD : MeasurableSet D) (p : ℝ≥0∞)
    (balls : ∀ x ∈ D, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ENNReal.ofReal (ρ^d * cellUnitVol d) * p ≤ μ (closedBall x ρ)) :
    p • volume.restrict D ≤ μ := by
  apply Measure.le_iff.mpr
  intro A mA
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply mA,
    (mA.inter mD).measure_eq_iSup_isCompact volume]
  simp only [ENNReal.mul_iSup,iSup_le_iff]
  intro K sub comp
  by_contra! bad
  obtain ⟨O,sO,op,small⟩ := A.exists_isOpen_lt_of_lt _ bad
  obtain ⟨δ,pos,fit⟩ := comp.exists_cthickening_subset_open op
    (fun _ h => sO (sub h).1)
  let ρ := min δ 1
  have hr : 0 < ρ := lt_min pos one_pos
  let v := ENNReal.ofReal (ρ^d * cellUnitVol d)
  have vp : v ≠ 0 := (ENNReal.ofReal_pos.mpr
    (mul_pos (pow_pos hr _) (cellUnitVol_pos d))).ne'
  let E : Set (Cell d × Cell d) := {q | q.1 ∈ K ∧ dist q.2 q.1 ≤ ρ}
  have me : MeasurableSet E := (measurable_fst comp.measurableSet).inter
    (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)
  apply not_le_of_gt small
  apply (ENNReal.mul_le_mul_left vp ENNReal.ofReal_ne_top).mp
  calc
    v * (p * volume K) = ∫⁻ x, K.indicator (fun _ => v * p) x ∂volume := by
      rw [lintegral_indicator_const comp.measurableSet,mul_assoc]
    _ ≤ (volume.prod μ) E := by
      rw [Measure.prod_apply me]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        exact (balls x (sub hx).2 ρ hr (min_le_right _ _)).trans
          (measure_mono (fun y hy => ⟨hx,mem_closedBall.mp hy⟩))
      · rw [Set.indicator_of_not_mem hx]
        exact zero_le _
    _ ≤ ∫⁻ y, O.indicator (fun _ => v) y ∂μ := by
      rw [Measure.prod_apply_symm me]
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ O
      · rw [Set.indicator_of_mem hy]
        exact (measure_mono (μ:=volume) (t:=closedBall y ρ)
          (fun x h => mem_closedBall.mpr ((dist_comm x y).trans_le h.2))).trans_eq
            (cell_closedBall_volume y hr.le)
      · rw [Set.indicator_of_not_mem hy]
        have empty : (fun x => (x,y)) ⁻¹' E = ∅ := by
          ext x
          simp only [Set.mem_empty_iff_false, iff_false]
          intro h
          exact hy (fit (mem_cthickening_of_dist_le y x δ K h.1
            (le_trans h.2 (min_le_left _ _))))
        change volume ((fun x => (x,y)) ⁻¹' E) ≤ 0
        rw [empty,measure_empty]
    _ = v * μ O := lintegral_indicator_const op.measurableSet v
end ORRW.Theorem11.Coupling
