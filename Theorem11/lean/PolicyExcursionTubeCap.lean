import PolicyExcursionCap
import PolicyExcursionTubeExport

open MeasureTheory
open scoped BigOperators

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

variable {d : ℕ} {I L : Type*} [MeasurableSpace L]

/-- The five excursion fields for the actual controller tests, with the Brownian tube probability and the visit cap supplied. -/
theorem policy_excursion_inputs_tube_of_window_tests {Ξ : Type*} [MeasurableSpace Ξ]
    (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (Cv Kc : ℝ)
    (count : ℕ) (lat : Set (Cell d)) (hCv : 0 ≤ Cv) (hR : 2 ≤ R) :
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (policy : CoverPolicy T i R N c C)
      (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) (B : OccupationBrownian d Ξ)
      (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh D Clog κ q : ℝ) (r : ℕ),
      1 ≤ d → tubeR0 d t ξ ≤ R → r ≤ R → 0 < ξ → ξ ≤ 1 → 5 ≤ Lh → κ ≤ 1 →
      ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8 →
      HoleMass μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
        (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
          (policyHorizon T i R N c C policy) centres)
        centres r R (excEntry centres t Lh r R) ((t + ξ / 2) * R) q →
      κ + 4 * (((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) + q) ≤ tubeP d t ξ →
      ∃ (exc : OccupationTrials μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
          (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
            (policyHorizon T i R N c C policy) centres)
          (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B κ)
        (Nn : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
        (visits : ℕ → (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℝ),
        (∀ n w, n < Nn w →
          (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
            (∑ j ∈ Finset.range n, visits j w) + 2 * (R : ℝ) ^ 2) ∧
        (∀ n w, n < Nn w →
          (∑ j ∈ Finset.range n, visits j w) ≤ (R : ℝ) ^ 2 * ((Cv + 1) * Real.log R)) := by
  intro C policy μ B centres t ξ Lh D Clog κ q r hd hR0 hr hξ hξ1 hL hκ hε hole hp
  exact policy_excursion_inputs_tube T i R N c C policy rfl rfl μ B centres t ξ Lh D Clog κ q
    (Cv + 1) r hd hR0 hr hξ hξ1 hL hκ hε hole hp
    (policyWindowTests_excursion_cap R c Cv Kc count lat hCv hR)

end ORRW.Theorem11.Coupling
