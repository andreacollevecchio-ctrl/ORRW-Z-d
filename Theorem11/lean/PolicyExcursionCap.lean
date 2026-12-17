import PolicyExcursionTrials
import PolicyChildData

/-! The concrete controller visit cap pays for the terminal tick in the excursion bound. -/

open MeasureTheory
open scoped BigOperators

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

/-- One extra unit in the logarithmic coefficient covers the ceiling and the terminal tick. -/
theorem visitCap_add_one_le_excursion_budget {Cv : ℝ} (hCv : 0 ≤ Cv) {R : ℕ} (hR : 2 ≤ R) :
    (visitCap Cv R : ℝ) + 1 ≤ (R : ℝ) ^ 2 * ((Cv + 1) * Real.log R) := by
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hlog2
  have hlog : (1 / 2 : ℝ) ≤ Real.log R :=
    hlog2.trans (Real.log_le_log (by norm_num) hR')
  have hsquare : (4 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith [sq_nonneg ((R : ℝ) - 2)]
  have hbudget : (2 : ℝ) ≤ (R : ℝ) ^ 2 * Real.log R := by
    calc
      (2 : ℝ) = 4 * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hsquare hlog (by norm_num) (by positivity)
  have hceil := Nat.ceil_lt_add_one
    (mul_nonneg (mul_nonneg hCv (sq_nonneg (R : ℝ))) (by linarith : 0 ≤ Real.log R))
  unfold visitCap
  linarith only [hceil, hbudget]

variable {d : ℕ} {I L : Type*} [MeasurableSpace L]

/-- The concrete policy-window tests have the required excursion budget at every scale from two. -/
theorem policyWindowTests_excursion_cap (R : ℕ) (c : Cell d) (Cv Kc : ℝ) (count : ℕ)
    (lat : Set (Cell d)) (hCv : 0 ≤ Cv) (hR : 2 ≤ R) :
    ((policyWindowTests R c Cv Kc count lat).M : ℝ) + 1 ≤
      (R : ℝ) ^ 2 * ((Cv + 1) * Real.log R) :=
  visitCap_add_one_le_excursion_budget hCv hR

/-- The five excursion fields for the actual controller tests, with the visit budget fixed by Cv. -/
theorem policy_excursion_inputs_of_window_tests {Ξ : Type*} [MeasurableSpace Ξ]
    (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (Cv Kc : ℝ)
    (count : ℕ) (lat : Set (Cell d)) (hCv : 0 ≤ Cv) (hR : 2 ≤ R) :
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (policy : CoverPolicy T i R N c C)
      (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) (B : OccupationBrownian d Ξ)
      (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh D Clog κ p q : ℝ) (r : ℕ),
      r ≤ R → 0 < ξ → ξ ≤ 1 → 5 ≤ Lh → κ ≤ 1 →
      ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8 →
      TubeMass B t ξ R p →
      HoleMass μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
        (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
          (policyHorizon T i R N c C policy) centres)
        centres r R (excEntry centres t Lh r R) ((t + ξ / 2) * R) q →
      κ + 4 * (((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) + q) ≤ p →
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
  intro C policy μ B centres t ξ Lh D Clog κ p q r hr hξ hξ1 hL hκ hε tube hole hp
  exact policy_excursion_inputs T i R N c C policy rfl rfl μ B centres t ξ Lh D Clog κ p q
    (Cv + 1) r (by omega) hr hξ hξ1 hL hκ hε tube hole hp
    (policyWindowTests_excursion_cap R c Cv Kc count lat hCv hR)

end ORRW.Theorem11.Coupling
