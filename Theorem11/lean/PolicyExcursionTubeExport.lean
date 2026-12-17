/-
  Task 63, consumer.  `policy_excursion_inputs` of `PolicyExcursionTrials` with the Brownian tube probability
  PROVED: the premise `tubeMass : TubeMass B t ξ R p` is gone and `p` is the explicit constant
  `tubeP d t ξ` of `BrownianTubeProbability`.

  UNCHECKED: this file has not been compiled by its author (no built mathlib was available).

  Choice order made visible by the hypotheses:
    1. `d ≥ 1`, `ξ > 0` (and `t`) are fixed;
    2. `tubeP d t ξ > 0` and `tubeR0 d t ξ` are functions of `(d, t, ξ)` ONLY;
    3. `κ`, `q` are chosen with `κ + 4 (m^{-6} + q) ≤ tubeP d t ξ`, `m = 2R²` (`hp`);
    4. the scale `R ≥ tubeR0 d t ξ` (`hR0`) is chosen, then `holeMass` (for that `q`) and `hM` are supplied.
  `HoleMass`, `hM` and the numerical budget are unchanged from `policy_excursion_inputs`.
-/
import BrownianTubeProbability
import PolicyExcursionTrials

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

section Final

variable {d : ℕ} {I L : Type*} [MeasurableSpace L]

/-- **`policy_excursion_inputs` without the `tubeMass` premise.**  `p := tubeP d t ξ`, the scale threshold is
`tubeR0 d t ξ ≤ R`; every other hypothesis is that of `policy_excursion_inputs`. -/
theorem policy_excursion_inputs_tube {Ξ : Type*} [MeasurableSpace Ξ]
    (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (policy : CoverPolicy T i R N c C) (hu : C.S.u = c) (hRC : C.S.R = (R : ℝ))
    (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) (B : OccupationBrownian d Ξ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh D Clog κ q C₀ : ℝ) (r : ℕ)
    (hd : 1 ≤ d) (hR0 : tubeR0 d t ξ ≤ R) (hr : r ≤ R) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hL : 5 ≤ Lh) (hκ : κ ≤ 1)
    (hε : ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8)
    (holeMass : HoleMass μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
      (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
        (policyHorizon T i R N c C policy) centres)
      centres r R (excEntry centres t Lh r R) ((t + ξ / 2) * R) q)
    (hp : κ + 4 * (((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) + q) ≤ tubeP d t ξ)
    (hM : (C.M : ℝ) + 1 ≤ (R : ℝ) ^ 2 * (C₀ * Real.log R)) :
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
        (∑ j ∈ Finset.range n, visits j w) ≤ (R : ℝ) ^ 2 * (C₀ * Real.log R)) :=
  policy_excursion_inputs T i R N c C policy hu hRC μ B centres t ξ Lh D Clog κ (tubeP d t ξ) q C₀ r
    ((tubeR0_ge_one d t hξ).trans hR0) hr hξ hξ1 hL hκ hε (tubeMass_uniform hd hξ B hR0) holeMass hp hM

end Final

#print axioms policy_excursion_inputs_tube

end ORRW.Theorem11.Coupling
