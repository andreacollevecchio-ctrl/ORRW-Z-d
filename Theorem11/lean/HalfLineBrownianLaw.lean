import HalfLineContinuousProcess
import BrownianNoise

/-! Global Brownian paths from the existing Lévy noise. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology Matrix
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Coupling.Levy ORRW.BrownianCovarianceContinuity

variable {d : ℕ}
local instance : MeasurableSpace (HalfLine.Path (Fin d → ℝ)) := borel _
local instance : BorelSpace (HalfLine.Path (Fin d → ℝ)) := ⟨rfl⟩
local instance (H : ℝ) : MeasurableSpace (HalfLine.CompactPath (Fin d → ℝ) H) := borel _
local instance (H : ℝ) : BorelSpace (HalfLine.CompactPath (Fin d → ℝ) H) := ⟨rfl⟩

/-- Use the very same infinite Lévy noise array and scalar paths as the
checked compact Brownian construction. -/
noncomputable def linearBrownianHalfPath (A : Matrix (Fin d) (Fin d) ℝ) (ω : Om d) :
    HalfLine.Path (Fin d → ℝ) where
  toFun t i := ∑ k, A i k * bm (row ω k) t.1
  continuous_toFun := continuous_pi (fun i => continuous_finset_sum _ (fun k _ =>
    (continuous_const (y := A i k)).mul ((bm_cont (row ω k)).comp continuous_subtype_val)))

theorem measurable_linearBrownianHalfPath (A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (linearBrownianHalfPath A) := by
  apply HalfLine.measurable_of_eval
  intro t
  apply measurable_pi_lambda
  intro i
  change Measurable (fun ω : Om d => ∑ k, A i k * bm (row ω k) t.1)
  exact Finset.measurable_sum Finset.univ (fun k _ => (measurable_const (a := A i k)).mul
    ((measurable_bm t).comp (measurable_pi_lambda _ (fun p => measurable_pi_apply (k,p)))))

/-- Brownian probability law on the half-line, using the bundle's PSD matrix root. -/
noncomputable def jumpBrownianHalfLaw (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    ProbabilityMeasure (HalfLine.Path (Fin d → ℝ)) :=
  ⟨Measure.map (linearBrownianHalfPath (rt Sigma)) (Pm d),
    isProbabilityMeasure_map (measurable_linearBrownianHalfPath (rt Sigma)).aemeasurable⟩

end ORRW.Theorem11.Coupling
