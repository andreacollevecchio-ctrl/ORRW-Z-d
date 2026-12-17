import BrownianGridCapture
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Under Lebesgue measure on starting points every deterministic endpoint
again has Lebesgue measure. This does not require a Gaussian density. -/
theorem integrated_endpoint_volume (B : OccupationBrownian d Ξ) (t : ℝ)
    {S : Set (Cell d)} (hs : MeasurableSet S) :
    (∫⁻ y : Cell d, B.law {z | y + B.path t z ∈ S} ∂volume) = volume S := by
  haveI := B.probability
  let E : Set (Cell d × Ξ) := {p | p.1 + B.path t p.2 ∈ S}
  have me : MeasurableSet E := (measurable_fst.add ((B.measurablePath t).comp measurable_snd)) hs
  change (∫⁻ y : Cell d, B.law (Prod.mk y ⁻¹' E) ∂volume) = _
  rw [← Measure.prod_apply me,Measure.prod_apply_symm me]
  have same (z : Ξ) : volume ((fun y => (y,z)) ⁻¹' E) = volume S :=
    (measurePreserving_add_right volume (B.path t z)).measure_preimage hs.nullMeasurableSet
  simp only [same,lintegral_const,measure_univ, mul_one]

/-- Includes the initial point, and the last observation. -/
def ballVisitBy (B : OccupationBrownian d Ξ) (y x : Cell d) (b : ℝ) (h : ℕ) : Set Ξ :=
  {z | ∃ i : ℕ, i ≤ h ∧ dist (y + B.path i z) x ≤ b}

theorem measurable_ballVisitBy_mass (B : OccupationBrownian d Ξ) (x : Cell d) (b : ℝ) (h : ℕ) :
    Measurable (fun y => B.law (ballVisitBy B y x b h)) := by
  haveI := B.probability
  let E : Set (Cell d × Ξ) := {p | ∃ i : ℕ, i ≤ h ∧ dist (p.1 + B.path i p.2) x ≤ b}
  have m : MeasurableSet E := by
    unfold E
    simp only [Set.setOf_exists,Set.setOf_and]
    exact MeasurableSet.iUnion fun i => MeasurableSet.inter (MeasurableSet.const _)
      (measurableSet_le ((measurable_fst.add ((B.measurablePath _).comp measurable_snd)).dist
        measurable_const) measurable_const)
  exact measurable_measure_prodMk_left (ν:=B.law) m

theorem integrated_ball_visit (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    (x : Cell d) (h K : ℕ) (hK : 1 ≤ K) {b : ℝ} (hb : 0 < b)
    (fit : (K:ℝ) ≤ b^2 / (9*(d:ℝ)^2)) :
    (∫⁻ y, B.law (ballVisitBy B y x b h) ∂volume) ≤
      2 * ((h/K+1 : ℕ):ℝ≥0∞) * volume (Metric.closedBall x (2*b)) := by
  haveI := B.probability
  let S := Metric.closedBall x (2*b)
  let t := fun j : ℕ => ((K*(j+1):ℕ):ℝ)
  let g := fun j (y : Cell d) => B.law {z | y + B.path (t j) z ∈ S}
  have mg (j) (_ : j ∈ Finset.range (h/K+1)) : Measurable (g j) := by
    have m : MeasurableSet {p : Cell d × Ξ | p.1 + B.path (t j) p.2 ∈ S} :=
      (measurable_fst.add ((B.measurablePath _).comp measurable_snd)) measurableSet_closedBall
    exact measurable_measure_prodMk_left (ν:=B.law) m
  refine le_trans (b := ∫⁻ y, 2 * ∑ j ∈ Finset.range (h/K+1), g j y ∂volume) ?_ ?_
  · refine lintegral_mono fun y => ?_
    have eq (v : Cell d) : dist (y + v) x = ‖v - (x-y)‖ := by
      rw [dist_eq_norm,show y + v - x = v - (x-y) by abel]
    simpa only [ballVisitBy, g, t, S, Metric.mem_closedBall, eq] using
      first_hit_grid_capture B hd (x-y) h K hK hb fit
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_finset_sum _ mg]
  have e (j) : (∫⁻ y, g j y ∂volume) = volume S :=
    integrated_endpoint_volume B (t j) measurableSet_closedBall
  simp only [e,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc,S,le_refl]

noncomputable def cellUnitVol (d : ℕ) : ℝ := volume.real (Metric.ball (0 : Cell d) 1)

theorem cellUnitVol_pos (d : ℕ) : 0 < cellUnitVol d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem cell_closedBall_volume (x : Cell d) {b : ℝ} (hb : 0 ≤ b) :
    volume (Metric.closedBall x b) = ENNReal.ofReal (b^d * cellUnitVol d) := by
  rw [Measure.addHaar_closedBall _ _ hb, finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity),
    cellUnitVol,measureReal_def,ENNReal.ofReal_toReal measure_ball_lt_top.ne]
end ORRW.Theorem11.Coupling
