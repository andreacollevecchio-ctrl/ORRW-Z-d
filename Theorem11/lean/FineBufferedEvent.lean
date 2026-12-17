/-
  Task 75, part 1.  The retained fine first-hit event.


  Manuscript (proof of Lemma `flux`, case 2): forward first hits of `F^{16l}` from starts far from
  the flags, within the fine horizon `L² = (a l)²`, with displacement control, an overshoot bound
  on the last step and a dwell of `l²` ticks near the hitting point.

  The definition mentions only one Brownian motion, a finite flag set and numbers. It does not
  refer to the controller, so the probability estimate can be supplied separately.
-/
import BrownianReverseCover
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- **Retained fine first hit** from `y`, with `X_i = y + B_i` and `L = a l`.
* the start is at distance at least `H l` from every flag;
* there is an integer `1 ≤ k ≤ L²` such that before `k` the path is strictly farther than
  `16 l` from every flag, and at `k` it is within `16 l` of some flag;
* through `k` the displacement from `y` is at most `J L`;
* the last step into the hit has length at most `l/4`;
* for the following `l²` ticks the path stays within `l/4` of the hitting point. -/
def fineBuffered (B : OccupationBrownian d Ξ) (F : Finset U) (l a : ℕ) (H J : ℝ)
    (y : Cell d) : Set Ξ :=
  {b | (∀ u ∈ F, H * l ≤ dist y u.val) ∧
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (a * l) ^ 2 ∧
      (∀ i < k, ∀ u ∈ F, 16 * (l : ℝ) < dist (y + B.path (i : ℝ) b) u.val) ∧
      (∃ u ∈ F, dist (y + B.path (k : ℝ) b) u.val ≤ 16 * (l : ℝ)) ∧
      (∀ i ≤ k, dist (y + B.path (i : ℝ) b) y ≤ J * ((a * l : ℕ) : ℝ)) ∧
      dist (y + B.path ((k - 1 : ℕ) : ℝ) b) (y + B.path (k : ℝ) b) ≤ (l : ℝ) / 4 ∧
      (∀ i ≤ l ^ 2, dist (y + B.path ((k + i : ℕ) : ℝ) b) (y + B.path (k : ℝ) b) ≤ (l : ℝ) / 4)}

end ORRW.Theorem11.Coupling
