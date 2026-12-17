import NearestBrownianVariance
import HalfLineBrownianLaw
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology Matrix
namespace ORRW.Theorem11.Coupling
open ORRW.ClippedJumpClock ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.Coupling.Levy ORRW.BrownianCovarianceContinuity
variable {d : ℕ}
local instance : MeasurableSpace (HalfLine.Path (Fin d → ℝ)) := borel _
local instance : BorelSpace (HalfLine.Path (Fin d → ℝ)) := ⟨rfl⟩
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩
theorem restrict_linearBrownianHalfPath (A : Matrix (Fin d) (Fin d) ℝ) (ω : Om d) (H : ℝ) :
    HalfLine.restrict H (linearBrownianHalfPath A ω) = linearBrownianPath H A ω := by
  ext t
  rfl

theorem restrict_jumpBrownianHalfLaw (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (H : ℝ) (hH : 0 < H) :
    HalfLine.restrictLaw H (jumpBrownianHalfLaw Sigma) = jumpBrownianLaw H hH Sigma := by
  apply Subtype.ext
  change Measure.map (HalfLine.restrict H) (Measure.map (linearBrownianHalfPath (rt Sigma)) (Pm d)) =
    Measure.map (linearBrownianPath H (rt Sigma)) (Pm d)
  rw [Measure.map_map (HalfLine.continuous_restrict H).measurable
    (measurable_linearBrownianHalfPath (rt Sigma))]
  exact congrArg (fun f => Measure.map f (Pm d))
    (funext (fun ω => restrict_linearBrownianHalfPath (rt Sigma) ω H))

end ORRW.Theorem11.Coupling
