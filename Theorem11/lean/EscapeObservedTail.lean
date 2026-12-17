import BrownianPrefixMass
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {Ξ α β γ : Type*} [MeasurableSpace Ξ] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace γ]

/-- Keep the prefix event when taking the independent tail law. Only the
endpoint of the observed prefix enters the continuation test. -/
theorem observed_tail_formula (μ : Measure Ξ) [IsFiniteMeasure μ]
    (Z : Ξ → α) (W : Ξ → β) (X : α → γ) (mz : Measurable Z)
    (mw : Measurable W) (mx : Measurable X) (ind : IndepFun Z W μ)
    {G : Set α} (mg : MeasurableSet G) {D : Set (γ × β)} (md : MeasurableSet D) :
    μ ((Z ⁻¹' G) ∩ ((fun b => (X (Z b),W b)) ⁻¹' D)) =
      ∫⁻ x, (μ.map W) (Prod.mk x ⁻¹' D) ∂((μ.restrict (Z ⁻¹' G)).map (X ∘ Z)) := by
  let E : Set (α × β) := {p | p.1 ∈ G ∧ (X p.1,p.2) ∈ D}
  have me : MeasurableSet E := (measurable_fst mg).inter
    (((mx.comp measurable_fst).prodMk measurable_snd) md)
  have prod := (indepFun_iff_map_prod_eq_prod_map_map mz.aemeasurable mw.aemeasurable).mp ind
  change μ ((fun b => (Z b,W b)) ⁻¹' E) = _
  rw [← Measure.map_apply (mz.prodMk mw) me,prod,Measure.prod_apply me,
    lintegral_map (measurable_measure_prodMk_left me) mz,
    lintegral_map (measurable_measure_prodMk_left md) (mx.comp mz),
    ← lintegral_indicator (mz mg)]
  apply lintegral_congr
  intro b
  by_cases h : Z b ∈ G
  · rw [Set.indicator_of_mem (show b ∈ Z ⁻¹' G from h)]
    have e : Prod.mk (Z b) ⁻¹' E = Prod.mk (X (Z b)) ⁻¹' D := by
      ext t
      exact and_iff_right h
    exact congrArg (μ.map W) e
  · rw [Set.indicator_of_not_mem (show b ∉ Z ⁻¹' G from h)]
    have e : Prod.mk (Z b) ⁻¹' E = ∅ := by
      ext t
      exact iff_of_false (fun q => h q.1) id
    exact (congrArg (μ.map W) e).trans measure_empty
end ORRW.Theorem11.Coupling
