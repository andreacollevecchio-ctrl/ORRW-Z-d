import FineCoverLate
import BrownianFirstBuffer
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

/-- Tonelli and translation by the actual endpoint. The path restriction
may depend on that very endpoint, including the last increment. -/
theorem landing_volume (B : OccupationBrownian d Ξ) (t : ℕ)
    {S : Set (Cell d)} (hs : MeasurableSet S) {G : Set Ξ} (hg : MeasurableSet G) :
    (∫⁻ y : Cell d, B.law {z | z ∈ G ∧ y + B.path t z ∈ S} ∂volume) =
      B.law G * volume S := by
  haveI := B.probability
  let E : Set (Cell d × Ξ) := {p | p.2 ∈ G ∧ p.1 + B.path t p.2 ∈ S}
  have me : MeasurableSet E := (measurable_snd hg).inter
    ((measurable_fst.add ((B.measurablePath t).comp measurable_snd)) hs)
  change (∫⁻ y : Cell d, B.law (Prod.mk y ⁻¹' E) ∂volume) = _
  rw [← Measure.prod_apply me,Measure.prod_apply_symm me,mul_comm,
    ← lintegral_indicator_const hg]
  apply lintegral_congr
  intro z
  by_cases h : z ∈ G
  · rw [Set.indicator_of_mem h]
    have e : (fun y => (y,z)) ⁻¹' E = (fun y => y + B.path t z) ⁻¹' S := by
      ext y
      exact and_iff_right h
    exact (congrArg volume e).trans
      ((measurePreserving_add_right volume (B.path t z)).measure_preimage hs.nullMeasurableSet)
  · rw [Set.indicator_of_not_mem h]
    have e : (fun y => (y,z)) ⁻¹' E = ∅ := by
      ext y
      exact iff_of_false (fun a => h a.1) id
    exact (congrArg volume e).trans measure_empty

theorem fine_target_volume {F : Finset U} {m l : ℕ} (cover : FineCoverAt F m l) :
    volume (flagNeighbourhood F (16*l)) ≤
      ENNReal.ofReal ((m:ℝ)*((26*(l:ℝ))^d * cellUnitVol d)) := by
  obtain ⟨S,num,cov⟩ := cover
  have sub : flagNeighbourhood F (16*l) ⊆ ⋃ x ∈ S, closedBall x (26*(l:ℝ)) := by
    rintro y ⟨j,hj,near⟩
    obtain ⟨x,hx,close⟩ := cov j hj
    exact Set.mem_iUnion₂.mpr ⟨x,hx,mem_closedBall.mpr
      ((dist_triangle y j.val x).trans (by linarith))⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [cell_closedBall_volume _ (by positivity : 0 ≤ 26*(l:ℝ)),
    Finset.sum_const,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact mul_le_mul' (by exact_mod_cast num) le_rfl
end FineBridge
end ORRW.Theorem11.Coupling
