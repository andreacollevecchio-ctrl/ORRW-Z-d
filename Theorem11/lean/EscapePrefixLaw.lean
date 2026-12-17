import EscapePrefixBalls
import EscapeBallDomination
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter Metric
variable {Ξ : Type} [MeasurableSpace Ξ]

noncomputable def confinedPrefixLaw (B : OccupationBrownian d Ξ) (y z : Cell d)
    (l : ℕ) : Measure (Cell d) :=
  (B.law.restrict (stayInside B y (closedBall z (6*l)) (l^2))).map
    (fun b => y + B.path ((l^2:ℕ):ℝ) b)

/-- Prefix-law minorization. There is no covariance diagonalization hypothesis
and no loss depending on the coarse or fine mesh. -/
theorem tangent_prefix_law (hd : 1 ≤ d) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ l : ℕ in atTop,
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
        (z y : Cell d), dist y z ≤ 3*l →
        ENNReal.ofReal (a * ((l:ℝ)^d)⁻¹) • volume.restrict (closedBall z (2*l)) ≤
          confinedPrefixLaw B y z l := by
  obtain ⟨a,ha,balls⟩ := tangent_prefix_balls hd
  have hv := cellUnitVol_pos d
  refine ⟨a/cellUnitVol d,by positivity,?_⟩
  filter_upwards [balls] with l bound
  intro Ξ _ B z y hy
  haveI := B.probability
  haveI : IsFiniteMeasure (confinedPrefixLaw B y z l) := by
    unfold confinedPrefixLaw
    infer_instance
  apply endpoint_domination_of_balls _ measurableSet_closedBall
  intro x hx ρ hr hs
  unfold confinedPrefixLaw
  rw [Measure.map_apply (measurable_const.add (B.measurablePath _)) measurableSet_closedBall,
    Measure.restrict_apply ((measurable_const.add (B.measurablePath _)) measurableSet_closedBall),
    ← ENNReal.ofReal_mul (by positivity),
    show ρ^d*cellUnitVol d*(a/cellUnitVol d*((l:ℝ)^d)⁻¹) = a*(ρ/l)^d by
      rw [div_pow,div_eq_mul_inv,div_eq_mul_inv]
      calc
        _ = a * (ρ^d * ((l:ℝ)^d)⁻¹) * (cellUnitVol d * (cellUnitVol d)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hv.ne',mul_one]]
  exact (ENNReal.ofReal_le_ofReal (bound Ξ B z x y (mem_closedBall.mp hx) hy ρ hr hs)).trans
    ENNReal.ofReal_toReal_le
end ORRW.Theorem11.Coupling
