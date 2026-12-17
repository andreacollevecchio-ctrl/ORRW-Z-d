import HalfLinePolygon
import ClippedJumpClock

/-! Exact equality between the half-line interpolation and the baseline's
actual compact interpolation constructor. -/
namespace ORRW.HalfLine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem restrict_polygon (H c : ℝ) (n : ℕ) (X : ℕ → E) :
    restrict H (polygon c n X) = ORRW.ClippedJumpClock.polygon H c n X := by
  ext t
  exact restrict_polygon_apply c n X H t

end ORRW.HalfLine
