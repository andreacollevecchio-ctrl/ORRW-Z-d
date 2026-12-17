/-
  Task 60 (part 1).  `stoppedBrownianCoupling` with the fresh start type a free parameter.

  `stoppedBrownianCoupling` (prerequisites/StoppedAnnulusComparison.lean) starts the fresh walk from the
  type `(run T (0,i,∅) prefix).2.1`.  The policy state at a stopping tick is `policyAt policy prefix`,
  whose type need not be that one (the policy may have departed earlier).  The proof of the original
  uses the type only through the last conclusion of `coupledBrownianPath`, which is stated
  `∀ i : I, ...`; this file reruns that proof verbatim with the type `i` free.
  Nothing else changes: same atom, same conditional law, same Brownian side.  UNCHECKED (not compiled).
-/
import StoppedAnnulusComparison
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal InnerProductSpace ProbabilityTheory

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

universe uRef

/-- **`stoppedBrownianCoupling` from an arbitrary fresh start type `i`.**  The word marginal is the
conditional law on the history atom, the Brownian marginal is `P`, and the fresh walk of type `i`
driven by the unread rows is within `m^0.49` of `B` at all real times in `[0, m]` outside mass
`m^{-15}`.  Identical to `stoppedBrownianCoupling` except that the type is the parameter `i`. -/
theorem stoppedBrownianCoupling_atType {d : ℕ} {I L F : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₀ : ℕ, ∀ (m : ℕ), m₀≤m → ∀ (a : ℝ≥0∞) (ha : a≤1), 2⁻¹≤a →
      ∀ N, m≤N → Splices T (tickLaw I L a ha) N →
      let ν := tickLaw I L a ha
      let R := words ν N
      let f := centeredWord T ν G.root N
      let J := Fin N → Rows I L
      ∀ (M : ℕ) (stop : (Fin M → Rows I L) → ℕ), ProposalStoppingRule stop →
        ∀ (w₀ : Fin M → Rows I L) (fit : stop w₀ + m ≤ M) (i : I),
        let A := Fin M → Rows I L
        let E := stoppedProposalHistory stop ⁻¹' {stoppedProposalHistory stop w₀}
        let H := ProbabilityTheory.cond (words ν M) E
        let read := proposalSuffix (stop w₀) m fit
        (words ν M) E ≠ 0 →
        ∀ (Ω : Type uRef) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (P : Measure Ω)
          [IsProbabilityMeasure P] (U : ℝ → Ω → J → ℝ),
          (∀ z, U 0 z=0) → (∀ z j, Continuous (fun t => U t z j)) → (∀ t, Measurable (U t)) →
          IndependentIncrements P U →
          (∀ s t : ℝ, 0≤s → 0≤t → P.map (fun z => U t z-U s z)=
            (standardNormals J).map (fun w => Real.sqrt |t-s| • w)) →
          let Z := ((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω
          ∃ π : Measure (Z × A),
            let B := fun t (z : Z × A) => weightedPath R f U t z.1.2
            IsProbabilityMeasure π ∧ MeasurePreserving Prod.snd π H ∧
            MeasurePreserving (fun z => z.1.2) π P ∧
            (∀ᵐ z ∂π, z.2 ∈ E) ∧
            (∀ z, B 0 z=0) ∧ (∀ z, Continuous (fun t => B t z)) ∧ (∀ t, Measurable (B t)) ∧
            IndependentIncrements π B ∧
            (∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t → π.map (fun z => ⟪u,B t z-B s z⟫_ℝ)=
              gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*horizonForm T ν G.root N u)) ∧
            π.real {z | ∃ t∈Icc (0:ℝ) (m:ℝ),
              (m:ℝ)^(0.49:ℝ)<‖proposalPath T i (read z.2) t-B t z‖} ≤ (m:ℝ)^(-15:ℝ) := by
  classical
  obtain ⟨m₀,couple⟩ := coupledBrownianPath.{_, _, _, uRef} G
  refine ⟨m₀,?_⟩
  intro m hm a ha weak N mN sp ν R f J M stop hs w₀ fit i A E H read pos Ω _ _ _ P _ U zero cont obs ind law Z
  haveI : IsProbabilityMeasure H := cond_isProbabilityMeasure pos
  haveI : Nonempty A := ⟨w₀⟩
  have readLaw := stoppedSuffixLaw ν stop hs w₀ fit pos
  obtain ⟨π,prob,rows,ref,atZero,cts,ms,indep,gauss,fail⟩ := couple m hm a ha weak N mN sp Ω P U zero cont obs ind law
  letI : IsProbabilityMeasure π := prob
  obtain ⟨τ,τprob,p,q,matchRows⟩ := attachConditionedWord π H (words ν m) read (fun z => z.1.2) readLaw rows
  letI : IsProbabilityMeasure τ := τprob
  let B := fun t (w : Z) => weightedPath R f U t w.2
  have support : ∀ᵐ z ∂τ, z.2 ∈ E :=
    q.quasiMeasurePreserving.ae (ae_cond_mem (Set.to_countable E).measurableSet)
  refine ⟨τ,τprob,q,ref.comp p,support,fun z => atZero z.1,fun z => cts z.1,fun t => (ms t).comp p.measurable,?_,?_,?_⟩
  · intro l t mono non
    have h := indep l t mono non
    exact liftIndependence p (fun (j : Fin l) w => B (t (j.val+1)) w-B (t j.val) w)
      (fun j => (ms (t (j.val+1))).sub (ms (t j.val))) h
  · intro u s t hs' ht
    exact (projectionLawOnCoupling p (fun w => ⟪u,B t w-B s w⟫_ℝ)
      ((continuous_const.inner continuous_id).measurable.comp ((ms t).sub (ms s)))).trans (gauss u s t hs' ht)
  · let bad₀ := {w : Z | ∃ t∈Icc (0:ℝ) (m:ℝ),
        (m:ℝ)^(0.49:ℝ)<‖proposalPath T i w.1.2 t-B t w‖}
    let bad := {z : Z × A | ∃ t∈Icc (0:ℝ) (m:ℝ),
        (m:ℝ)^(0.49:ℝ)<‖proposalPath T i (read z.2) t-B t z.1‖}
    have inc : bad ≤ᵐ[τ] Prod.fst ⁻¹' bad₀ := matchRows.mono (fun z h => by
      change (z ∈ bad) → z.1 ∈ bad₀
      intro hz
      obtain ⟨t,ht,he⟩ := hz
      refine ⟨t,ht,?_⟩
      change (m:ℝ)^(0.49:ℝ) < ‖proposalPath T i z.1.1.2 t-B t z.1‖
      rw [h]
      exact he)
    have le : τ.real bad ≤ τ.real (Prod.fst ⁻¹' bad₀) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)
    exact le.trans ((measureReal_preimage_le_of_preserving p bad₀).trans (fail i))

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms stoppedBrownianCoupling_atType
end ORRW.Theorem11.Coupling
