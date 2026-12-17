import HalfLineWeakConvergence

open MeasureTheory
namespace ORRW.HalfLine

variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]
local instance : MeasurableSpace (Path E) := borel _
local instance : BorelSpace (Path E) := ⟨rfl⟩
local instance (H : ℝ) : MeasurableSpace (CompactPath E H) := borel _
local instance (H : ℝ) : BorelSpace (CompactPath E H) := ⟨rfl⟩

/-- Law of a measurable path with the compact-open Borel structure. -/
noncomputable def pathLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Path E) (hf : Measurable f) : ProbabilityMeasure (Path E) :=
  ⟨Measure.map f μ, isProbabilityMeasure_map hf.aemeasurable⟩

/-- Restriction commutes with taking the law, including an independently
defined compact sample map known to agree pathwise. -/
theorem restrict_pathLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Path E) (hf : Measurable f) (H : ℝ)
    (g : Ω → CompactPath E H) (hg : Measurable g)
    (h : ∀ ω, restrict H (f ω) = g ω) :
    restrictLaw H (pathLaw μ f hf) =
      (⟨Measure.map g μ, isProbabilityMeasure_map hg.aemeasurable⟩ :
        ProbabilityMeasure (CompactPath E H)) := by
  apply Subtype.ext
  change Measure.map (restrict H) (Measure.map f μ) = Measure.map g μ
  rw [Measure.map_map (continuous_restrict H).measurable hf]
  exact congrArg (fun q => Measure.map q μ) (funext h)

end ORRW.HalfLine
