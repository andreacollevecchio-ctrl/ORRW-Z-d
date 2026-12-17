import BrownianLaw
import CapFreshTail

/-!
# `StandardRealizationAt` holds for every finite `I`, `L` and every `n`

The driving probability space is `Om K = Fin K × (ℕ × ℕ) → ℝ` (a `Type`, i.e. universe `0`) with the
infinite product of standard Gaussians, `K = card (Fin n → Rows I L)`.  The vector process is
`U t ω j = bm (row ω (e j)) t` with `e : J ≃ Fin K` (`J = Fin n → Rows I L`).  Everything is proved
without new axioms.

The universe of the driving space is fixed to `0`; downstream theorems that carry the hypothesis
`StandardRealizationAt.{uBM,_,_} I L n` must be instantiated at `uBM := 0` to use
`standardRealizationAt_all`.
-/

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace ORRW.Theorem11.Coupling.Levy
open ProposalArrays

/-- Brownian realization on an arbitrary finite coordinate type `J`, with driving space in `Type 0`. -/
theorem realization_exists (J : Type*) [Fintype J] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (U : ℝ → Ω → J → ℝ),
      (∀ ω, U 0 ω = 0) ∧ (∀ ω j, Continuous (fun t => U t ω j)) ∧ (∀ t, Measurable (U t)) ∧
      IndependentIncrements P U ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P.map (fun ω => U t ω - U s ω) =
        (standardNormals J).map (fun w => Real.sqrt |t - s| • w)) := by
  let K : ℕ := Fintype.card J
  let e : J → Fin K := fun j => Fintype.equivFin J j
  have he : Function.Injective e := (Fintype.equivFin J).injective
  refine ⟨Om K, inferInstance, inferInstance, ⟨fun _ => 0⟩, Pm K, inferInstance,
    fun t ω j => bm (row ω (e j)) t, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    funext j
    exact bm_zero (row ω (e j))
  · intro ω j
    exact bm_cont (row ω (e j))
  · intro t
    exact measurable_pi_lambda _ (fun j => measurable_bm_row (e j) t)
  · exact fun n t ht h0 => indep_incr_vec e he n t ht h0
  · intro s t hs ht
    exact law_two_time e he hs ht

/-- **`StandardRealizationAt I L n` for all finite `I`, `L` and all `n : ℕ`**, with the driving
probability space in universe `0`. -/
theorem standardRealizationAt_all (I L : Type*) [Fintype I] [Fintype L] (n : ℕ) :
    StandardRealizationAt.{0, _, _} I L n := by
  exact realization_exists (Fin n → Rows I L)

/-- Discharge of a Brownian-realization hypothesis: a statement that assumes the realization at
universe `0` for every horizon holds unconditionally. -/
theorem discharge_realization {I L : Type*} [Fintype I] [Fintype L] {X : Prop}
    (h : (∀ n : ℕ, StandardRealizationAt.{0, _, _} I L n) → X) : X :=
  h (fun n => standardRealizationAt_all I L n)

#print axioms realization_exists
#print axioms standardRealizationAt_all
#print axioms discharge_realization
end ORRW.Theorem11.Coupling.Levy
