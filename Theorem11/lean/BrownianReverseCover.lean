import BrownianPrefixMass
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}

/-- Reverse the pieces of a finite path cover separately at their own
deterministic terminal times. The event being covered can use the entire path. -/
theorem reversal_cover {Ξ ι : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (I : Finset ι) (n : ι → ℕ) (Γ : ∀ i, Set (Fin (n i+1) → Cell d))
    (mg : ∀ i ∈ I, MeasurableSet (Γ i)) (H : Cell d → Set Ξ)
    (cover : ∀ x, H x ⊆ ⋃ i ∈ I, {b | (fun j => x + B.path (j.val:ℝ) b) ∈ Γ i}) :
    (∫⁻ x, B.law (H x) ∂volume) ≤ ∑ i ∈ I,
      ∫⁻ y : Cell d, B.law {b | (fun j => y + B.path ((n i - j.val:ℕ):ℝ) b) ∈ Γ i} ∂volume := by
  haveI := B.probability
  let g := fun i x => B.law {b | (fun j => x + B.path (j.val:ℝ) b) ∈ Γ i}
  have m (i) (hi : i ∈ I) : Measurable (g i) := by
    have h : Measurable (fun z (j : Fin (n i+1)) => B.path (j.val:ℝ) z) :=
      measurable_pi_lambda _ fun _ => B.measurablePath _
    exact measurable_measure_prodMk_left (ν:=B.law) (translated_grid_measurable _ h (mg i hi))
  refine le_trans (b := ∫⁻ x, ∑ i ∈ I, g i x ∂volume) ?_ ?_
  · exact lintegral_mono fun x => (measure_mono (cover x)).trans (measure_biUnion_finset_le _ _)
  rw [lintegral_finset_sum I m]
  exact (Finset.sum_congr rfl fun i hi => reversal_duality B (n i) (mg i hi)).le
end ORRW.Theorem11.Coupling
