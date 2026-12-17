/-
  Outer-entrance comparison on proposal histories.

  The occupation consumer with the weaker marked-fresh budget the manuscript's lemma `log` actually needs:
  error `m^0.49` with failure `m^-7` (instead of `m^0.05`, `m^-100`).  With the checked fresh-to-Brownian
  coupling (`m^0.49`, `m^-15`) the totals are `2 m^0.49 <= m^0.492` and `m^-7 + m^-15 <= m^-6`.

  * `occupationComparisonScalesWeak`: both budgets, eventually in `m`.
  * `PolicyOffsetRetryWeak`: `PolicyOffsetRetry` with `m^0.49` and `m^-7`.
  * `policyOffsetRetryWeak_of_strong`: the strong hypothesis implies the weak one.
  * `policy_stoppedComparison_of_offsetRetryWeak`, `cmp_of_offsetRetryWeak`: the checked proofs of
    `policy_stoppedComparison_of_offsetRetry`, `cmp_of_offsetRetry` with only these constants changed.
  Nothing here proves a probability bound for the marked-fresh offset.
-/
import PolicyStoppedComparison

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators InnerProductSpace

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
open ORRW.ParentWindowLocal (WindowInputs)

/-- The two error budgets of the occupation lemma with the weak marked-fresh input:
`m^0.49 + m^0.49 <= m^0.492` and `m^-7 + m^-15 <= m^-6`. -/
theorem occupationComparisonScalesWeak : ∀ᶠ m : ℕ in Filter.atTop,
    (m : ℝ) ^ (0.49 : ℝ) + (m : ℝ) ^ (0.49 : ℝ) ≤ (m : ℝ) ^ (0.492 : ℝ) ∧
    (m : ℝ) ^ (-7 : ℝ) + (m : ℝ) ^ (-15 : ℝ) ≤ (m : ℝ) ^ (-6 : ℝ) := by
  have growth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.002)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [growth.eventually_ge_atTop 2, Filter.eventually_ge_atTop 2] with m grow m2
  change (2 : ℝ) ≤ (m : ℝ) ^ (0.002 : ℝ) at grow
  have two : (2 : ℝ) ≤ m := by exact_mod_cast m2
  have one : (1 : ℝ) ≤ m := by linarith
  have mp : 0 < (m : ℝ) := by linarith
  have mono (a b : ℝ) (h : a ≤ b) := Real.rpow_le_rpow_of_exponent_le one h
  constructor
  · rw [show (0.492 : ℝ) = 0.49 + 0.002 by norm_num, Real.rpow_add mp]
    linarith only [mul_le_mul_of_nonneg_left grow (Real.rpow_nonneg mp.le (0.49 : ℝ))]
  · have e : (m : ℝ) ^ (-6 : ℝ) = (m : ℝ) ^ (-7 : ℝ) * (m : ℝ) := by
      rw [show (-6 : ℝ) = -7 + 1 by norm_num, Real.rpow_add mp, Real.rpow_one]
    have h7 : 0 ≤ (m : ℝ) ^ (-7 : ℝ) := Real.rpow_nonneg mp.le _
    rw [e]
    linarith only [mono (-15) (-7) (by norm_num), mul_le_mul_of_nonneg_left two h7]

/-- **The weak marked-fresh obligation.**  `PolicyOffsetRetry` with error `m^0.49` and failure `m^-7`.
It is exactly what `policy_stoppedComparison_of_offsetRetryWeak` consumes. -/
def PolicyOffsetRetryWeak {d : ℕ} {I L : Type*} [MeasurableSpace L] (T : Table (Cell d) I L) (i : I)
    (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
    (ν : Measure (Rows I L))
    (Tstop : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ) (region : Set (Cell d))
    (r : ℕ) : Prop :=
  ∀ σ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ,
    occupationStop (fun s w => policyHist R w s) σ →
    ∀ w, σ w < Tstop w → policyPath T i R N c C policy w (σ w) ∈ region →
      (words ν (N + 1 + (hScale (R : ℝ) + 1)))
        (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0 →
      ∀ m : ℕ, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 →
        ∃ D : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L),
          (ProbabilityTheory.cond (words ν (N + 1 + (hScale (R : ℝ) + 1)))
            (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w})).real D ≤
              (m : ℝ) ^ (-7 : ℝ) ∧
          ∀ v ∈ stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}, v ∉ D →
            ∀ j ≤ m, σ w + j ≤ Tstop v →
              (∀ k < j, policyPath T i R N c C policy v (σ w + k) ∈ region) →
              ‖recordedOffset T (policyAt policy ((List.ofFn w).take (σ w))).1
                  ((List.ofFn v).drop (σ w)) j‖ ≤ (m : ℝ) ^ (0.49 : ℝ)


/-- The strong obligation implies the weak one (for `r >= 1`, so that `1 <= m`). -/
theorem policyOffsetRetryWeak_of_strong {d : ℕ} {I L : Type*} [MeasurableSpace L]
    (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (policy : CoverPolicy T i R N c C) (ν : Measure (Rows I L))
    (Tstop : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ) (region : Set (Cell d))
    (r : ℕ) (hr : 1 ≤ r) (h : PolicyOffsetRetry T i R N c C policy ν Tstop region r) :
    PolicyOffsetRetryWeak T i R N c C policy ν Tstop region r := by
  intro σ hσ w hlt hmem hpos m hrm hm4
  obtain ⟨D, hD, hc⟩ := h σ hσ w hlt hmem hpos m hrm hm4
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
    exact_mod_cast h1.trans hrm
  refine ⟨D, hD.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)), ?_⟩
  intro v hv hvD j hj hjt hreg
  exact (hc v hv hvD j hj hjt hreg).trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))

/-- **`StoppedOccupationComparison` on the concrete policy process from `PolicyOffsetRetryWeak`.**
`∃ m₂` is `max m₀ m₁` of the stopped coupling and of the error budgets.  The Brownian side is built from a
standard realization at the reference horizon `4R²`; the coupling is `padded_fresh_coupling`; the policy
follows ordinary ticks (`policyPath_sub_eq`); the failure set is `fst ⁻¹' (D ∪ Eᶜ) ∪ freshBad`. -/
theorem policy_stoppedComparison_of_offsetRetryWeak {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L]
    [Nonempty L] [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₂ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
      ∀ (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
        (Tstop : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
        (_hTstop : ∀ v, Tstop v ≤ N + 2) (region : Set (Cell d)) (ρ Jt : ℝ)
        (_hreg : ∀ y ∈ region, ‖y‖ ≤ ρ)
        (_hJ : ∀ (r : Rows I L) z, dist (tick T r z).1 z.1 ≤ Jt) (_hρ : ρ + Jt ≤ 4 * (R : ℝ))
        (r : ℕ), m₂ ≤ r ^ 2 →
        Splices T (tickLaw I L a ha) (4 * R ^ 2) →
        (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤
            (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ∧
          (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
        PolicyOffsetRetryWeak T i R N c C policy (tickLaw I L a ha) Tstop region r →
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
          StoppedOccupationComparison
            (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
            (fun s w => policyHist R w s) (policyPath T i R N c C policy) Tstop region r R B := by
  classical
  obtain ⟨m₀, pcouple⟩ := padded_fresh_coupling (I := I) (L := L) (F := F) G
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.1 occupationComparisonScalesWeak
  refine ⟨max m₀ m₁, ?_⟩
  intro a ha weak i R N c C policy Tstop hTstop region ρ Jt hreg hJ hρ r hr splice spec retry
  have hreal := Levy.standardRealizationAt_all I L (4 * R ^ 2)
  unfold StandardRealizationAt at hreal
  obtain ⟨Ω₀, mΩ, _, _, P, hP, U, hU0, hcont, hobs, hind, hlaw⟩ := hreal
  let B := occupationBrownianOf G (tickLaw I L a ha) (4 * R ^ 2) P hP U hU0 hcont hobs hind hlaw spec
  refine ⟨Ω₀, mΩ, B, ?_⟩
  unfold StoppedOccupationComparison
  intro σ hσ w hlt hmem _ hE m hrm hm4
  have hm₀ : m₀ ≤ m := (le_max_left _ _).trans (hr.trans hrm)
  have hm₁' : m₁ ≤ m := (le_max_right _ _).trans (hr.trans hrm)
  obtain ⟨herr, hmass⟩ := hm₁ m hm₁'
  have hrule := stoppingRule_of_policyOccupationStop R σ hσ
  have hsM : σ w ≤ N + 1 + (hScale (R : ℝ) + 1) := by
    have h1 := hTstop w
    omega
  let i₀ : I := (policyAt policy ((List.ofFn w).take (σ w))).1.2.1
  obtain ⟨π, prob, hfst, hsnd, hSm, hSr⟩ :=
    pcouple m hm₀ a ha weak (4 * R ^ 2) hm4 splice (N + 1 + (hScale (R : ℝ) + 1)) σ hrule w hsM i₀
      hE Ω₀ P U hU0 hcont hobs hind hlaw
  obtain ⟨D, hD, hclose⟩ := retry σ hσ w hlt hmem hE m hrm hm4
  haveI : IsProbabilityMeasure π := prob
  let Eset : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) :=
    stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}
  have hEm : MeasurableSet Eset := (Set.to_countable _).measurableSet
  let D' : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) := D ∪ Esetᶜ
  have hD'm : MeasurableSet D' := (Set.to_countable _).measurableSet
  have hcondE : (ProbabilityTheory.cond (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
      Eset).real Esetᶜ = 0 := by
    rw [Measure.real, ProbabilityTheory.cond_apply hEm]
    simp
  have hDmass : (ProbabilityTheory.cond (words (tickLaw I L a ha)
      (N + 1 + (hScale (R : ℝ) + 1))) Eset).real D' ≤ (m : ℝ) ^ (-7 : ℝ) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [hcondE, add_zero]
    exact hD
  refine ⟨π, prob, hfst, ?_, Prod.fst ⁻¹' D' ∪ freshBad (fun (p : (Fin (N + 1 + (hScale (R : ℝ) + 1)) →
      Rows I L) × Ω₀) (j : ℕ) => dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
        (weightedPath (words (tickLaw I L a ha) (4 * R ^ 2))
          (centeredWord T (tickLaw I L a ha) G.root (4 * R ^ 2)) U (j : ℝ) p.2)) m (σ w)
      (N + 1 + (hScale (R : ℝ) + 1)), ?_, ?_, ?_⟩
  · exact hsnd
  · exact (measurable_fst hD'm).union hSm
  · refine (measureReal_union_le _ _).trans ?_
    have h1 := measureReal_preimage_le_of_preserving hfst D'
    exact (add_le_add (h1.trans hDmass) hSr).trans hmass
  · intro p hp j hjm hjt hreg'
    have hp1 : p.1 ∉ D' := fun h => hp (Or.inl h)
    have hp2 : p ∉ freshBad (fun (p : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) × Ω₀)
        (j : ℕ) => dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
          (weightedPath (words (tickLaw I L a ha) (4 * R ^ 2))
            (centeredWord T (tickLaw I L a ha) G.root (4 * R ^ 2)) U (j : ℝ) p.2)) m (σ w)
        (N + 1 + (hScale (R : ℝ) + 1)) := fun h => hp (Or.inr h)
    have hvE : p.1 ∈ Eset := by
      by_contra h
      exact hp1 (Or.inr h)
    have hvD : p.1 ∉ D := fun h => hp1 (Or.inl h)
    have hjM : σ w + j ≤ N + 1 + (hScale (R : ℝ) + 1) := by
      have h1 := hTstop p.1
      omega
    -- the Brownian side
    have hbrown : dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
        (weightedPath (words (tickLaw I L a ha) (4 * R ^ 2))
          (centeredWord T (tickLaw I L a ha) G.root (4 * R ^ 2)) U (j : ℝ) p.2) ≤
        (m : ℝ) ^ (0.49 : ℝ) := by
      by_contra hlt'
      exact hp2 (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨⟨hjm, hjM⟩, not_le.1 hlt'⟩⟩)
    -- the marked side
    have hreg2 : ∀ k < j, ‖policyPath T i R N c C policy p.1 (σ w + k)‖ ≤ ρ :=
      fun k hk => hreg _ (hreg' k hk)
    have hoff := hclose p.1 hvE hvD j hjm hjt hreg'
    have htake := (atom_take_eq σ hvE).2
    have hsub := policyPath_sub_eq T i R N c C policy Jt ρ hJ hρ p.1 (σ w) j hreg2
    rw [htake] at hsub
    change dist (policyPath T i R N c C policy p.1 (σ w + j))
      (policyPath T i R N c C policy p.1 (σ w) +
        weightedPath (words (tickLaw I L a ha) (4 * R ^ 2))
          (centeredWord T (tickLaw I L a ha) G.root (4 * R ^ 2)) U (j : ℝ) p.2) ≤
      (m : ℝ) ^ (0.492 : ℝ)
    refine (dist_triangle _ (policyPath T i R N c C policy p.1 (σ w) +
      pos T i₀ ((List.ofFn p.1).drop (σ w)) j) _).trans ?_
    rw [dist_add_left]
    refine le_trans (add_le_add ?_ hbrown) herr
    exact hsub.le.trans hoff

/-- **The `cmp` field.**  With `Y := policyPath …`, `history := fun s w => policyHist R w s`,
`T := violationStop sc Y (policyHorizon …) centres` and the region of the field, the comparison is
`policy_stoppedComparison_of_offsetRetryWeak` (the table-step bound `Jt` is `finite_step_bound`; the region lies
in `closedBall 0 ((t+ξ)R)` and `(t+ξ)R + Jt ≤ 4R`). -/
theorem cmp_of_offsetRetryWeak {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L]
    [Nonempty L] [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₂ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
      ∀ (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
        (sc : OccScale) (centres : Finset (EuclideanSpace ℝ (Fin d))) (Jt : ℝ)
        (_hJ : ∀ (r : Rows I L) z, dist (tick T r z).1 z.1 ≤ Jt)
        (t ξ : ℝ) (_hρ : (t + ξ) * (R : ℝ) + Jt ≤ 4 * (R : ℝ)) (r : ℕ), m₂ ≤ r ^ 2 →
        Splices T (tickLaw I L a ha) (4 * R ^ 2) →
        (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤
            (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ∧
          (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
        PolicyOffsetRetryWeak T i R N c C policy (tickLaw I L a ha)
          (violationStop sc (policyPath T i R N c C policy) (policyHorizon T i R N c C policy) centres)
          (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r →
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
          StoppedOccupationComparison
            (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
            (fun s w => policyHist R w s) (policyPath T i R N c C policy)
            (violationStop sc (policyPath T i R N c C policy) (policyHorizon T i R N c C policy) centres)
            (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B := by
  obtain ⟨m₂, h⟩ := policy_stoppedComparison_of_offsetRetryWeak G
  refine ⟨m₂, ?_⟩
  intro a ha weak i R N c C policy sc centres Jt hJ t ξ hρ r hr splice spec retry
  refine h a ha weak i R N c C policy
    (violationStop sc (policyPath T i R N c C policy) (policyHorizon T i R N c C policy) centres)
    (fun v => (violationStop_le sc _ _ centres v).trans (policyHorizon_le T i R N c C policy v))
    (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r))
    ((t + ξ) * (R : ℝ)) Jt ?_ hJ hρ r hr splice spec retry
  intro y hy
  have h1 := hy.1
  rwa [Metric.mem_closedBall, dist_zero_right] at h1

end ORRW.Theorem11.Coupling
