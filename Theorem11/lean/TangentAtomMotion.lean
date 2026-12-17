import PolicyOuterWeakBudget
import InnerHitContinuation
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

open ORRW.InnerHitContinuation
variable {d : ℕ} {I L F : Type*} [MeasurableSpace L] [Fintype I] [Fintype L] [MeasurableSingletonClass L]


section Local
set_option maxHeartbeats 1200000
variable {T : Table (Cell d) I L} {i : I} {R N : ℕ} {c : Cell d} {C : Conc (Cell d)}
    (P : CoverPolicy T i R N c C) (ν : Measure (Rows I L))
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
variable (cutAt : (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L) → ℕ) (region : Set (Cell d)) (σ : (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L) → ℕ) (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L) (m : ℕ)
local notation "Y" => policyPath T i R N c C P

/-- Only one positive atom, one horizon and one fixed region are needed.
The region itself can be selected after the atom is fixed. -/
def AtomRetry : Prop :=
  ∃ D : Set (Word), (ProbabilityTheory.cond (words ν (N+1+(hScale (R:ℝ)+1))) (histAtom σ w)).real D ≤ (m:ℝ)^(-7:ℝ) ∧
    ∀ v ∈ histAtom σ w, v ∉ D → ∀ j ≤ m, σ w+j ≤ cutAt v →
      (∀ k < j, (Y) v (σ w+k) ∈ region) →
      ‖recordedOffset T (policyAt P ((List.ofFn w).take (σ w))).1
        ((List.ofFn v).drop (σ w)) j‖ ≤ (m:ℝ)^(0.49:ℝ)

def AtomTrack {Ξ : Type} [MeasurableSpace Ξ] (β : OccupationBrownian d Ξ) : Prop :=
  ∃ (π : Measure ((Word) × Ξ)), IsProbabilityMeasure π ∧
    MeasurePreserving Prod.fst π (ProbabilityTheory.cond (words ν (N+1+(hScale (R:ℝ)+1))) (histAtom σ w)) ∧ MeasurePreserving Prod.snd π β.law ∧
    ∃ A : Set ((Word) × Ξ), MeasurableSet A ∧ π.real A ≤ (m:ℝ)^(-6:ℝ) ∧
      ∀ p ∉ A, tracksUntil β (Y) cutAt region (σ w) m p.1 p.2
end Local

variable [Nonempty L] [Fintype F]

set_option maxHeartbeats 1400000 in
/-- One motion with the exact horizon rate, chosen before every policy, stop,
region and observation. The padding is discarded before returning the walk
marginal. No rows beyond the physical word are asserted to be observed. -/
theorem motion_for_atoms {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₂ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
    ∀ R : ℕ, let ν := tickLaw I L a ha
    Splices T ν (4*R^2) →
    (∀ u : Cell d, 0.9 * ‖u‖^2 ≤ (horizonForm T ν G.root (4*R^2) u : ℝ) ∧
      (horizonForm T ν G.root (4*R^2) u : ℝ) ≤ 1.1 * ‖u‖^2) →
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
    β.rate = horizonForm T ν G.root (4*R^2) ∧
    ∀ (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
      (Tstop : (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L) → ℕ),
      (∀ v, Tstop v ≤ N+1+(hScale (R:ℝ)+1)) →
    ∀ (region : Set (Cell d)) (ρ Jt : ℝ), (∀ y ∈ region, ‖y‖ ≤ ρ) →
      (∀ r z, dist (tick T r z).1 z.1 ≤ Jt) → ρ + Jt ≤ 4*(R:ℝ) →
    ∀ σ, ProposalStoppingRule σ → ∀ w, σ w < Tstop w →
      words ν (N+1+(hScale (R:ℝ)+1)) (histAtom σ w) ≠ 0 →
    ∀ m, m₂ ≤ m → m ≤ 4*R^2 → AtomRetry policy ν Tstop region σ w m →
      AtomTrack policy ν Tstop region σ w m β := by
  classical
  obtain ⟨m₀, pcouple⟩ := padded_fresh_coupling (I := I) (L := L) (F := F) G
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.1 occupationComparisonScalesWeak
  refine ⟨max m₀ m₁, ?_⟩
  intro a ha weak R ν splice spec
  have hreal := Levy.standardRealizationAt_all I L (4 * R ^ 2)
  unfold StandardRealizationAt at hreal
  obtain ⟨Ω₀, mΩ, _, _, P, hP, U, hU0, hcont, hobs, hind, hlaw⟩ := hreal
  let B := occupationBrownianOf G (tickLaw I L a ha) (4 * R ^ 2) P hP U hU0 hcont hobs hind hlaw spec
  refine ⟨Ω₀, mΩ, B, rfl, ?_⟩
  intro i N c C policy Tstop hTstop region ρ Jt hreg hJ hρ σ hrule w hlt hE m hrm hm4 retry
  have hm₀ : m₀ ≤ m := (le_max_left _ _).trans hrm
  have hm₁' : m₁ ≤ m := (le_max_right _ _).trans hrm
  obtain ⟨herr, hmass⟩ := hm₁ m hm₁'
  have hsM : σ w ≤ N + 1 + (hScale (R : ℝ) + 1) := by
    have h1 := hTstop w
    omega
  let i₀ : I := (policyAt policy ((List.ofFn w).take (σ w))).1.2.1
  obtain ⟨π, prob, hfst, hsnd, hSm, hSr⟩ :=
    pcouple m hm₀ a ha weak (4 * R ^ 2) hm4 splice (N + 1 + (hScale (R : ℝ) + 1)) σ hrule w hsM i₀
      hE Ω₀ P U hU0 hcont hobs hind hlaw
  obtain ⟨D, hD, hclose⟩ := retry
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

end OuterEntrance
end ORRW.Theorem11.Coupling
