import PolicyOffsetRetryBridge
import TangentExport
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}
local notation "Row" => Rows I L

/-- Probability transfer from a full fresh block to an observed finite history.
Only the part of the block present on the original word can enter the conclusion. -/
theorem entrance_suffix [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (ν : Measure Row) [IsProbabilityMeasure ν]
    {M m : ℕ} (σ : (Fin M → Row) → ℕ) (stop : ProposalStoppingRule σ)
    (w : Fin M → Row) (bound : σ w ≤ M)
    (pos : words ν M (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0)
    (E : Set (Fin m → Row)) (D : Set (Fin M → Row))
    (ok : ∀ v, stoppedProposalHistory σ v = stoppedProposalHistory σ w →
      ∀ u ∈ E, (∀ j ≤ m, σ w + j ≤ M →
        (List.ofFn u).take j = ((List.ofFn v).drop (σ w)).take j) → v ∈ D) :
    (words ν m).real E ≤
      (cond (words ν M) (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w})).real D := by
  have le := Nat.le_add_right M m
  let rest := restrictWord (A := Row) le
  let A := stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}
  let τ := fun v => σ (rest v)
  let u₀ : Fin (M+m) → Row := fun k => if h : k.val < M then w ⟨k.val,h⟩
    else fun _ => (Classical.arbitrary L,false)
  have ext : rest u₀ = w := by funext k; simp [rest,restrictWord,u₀]
  have eq : τ u₀ = σ w := congrArg σ ext
  have lift := lifted_atom_eq le σ w u₀ ext bound
  have rule : ProposalStoppingRule τ := fun v u h =>
    stop (rest v) (rest u) (fun j hj => h (Fin.castLE le j) hj)
  let C := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ u₀}
  have hC : C = rest ⁻¹' A := lift
  have mp := restrictWord_measurePreserving ν le
  have ma : MeasurableSet A := (Set.to_countable _).measurableSet
  have mass : words ν (M+m) C ≠ 0 := by
    rw [hC,mp.measure_preimage ma.nullMeasurableSet]
    exact pos
  have fit : τ u₀ + m ≤ M+m := by omega
  let read := proposalSuffix (A := Row) (τ u₀) m fit
  let Q := cond (words ν (M+m)) C
  have suffix : MeasurePreserving read Q (words ν m) := stoppedSuffixLaw ν τ rule u₀ fit mass
  have proj : MeasurePreserving rest Q (cond (words ν M) A) := by
    refine ⟨mp.measurable,?_⟩
    unfold Q
    rw [hC]
    exact map_cond_restrictWord ν le A ma
  have use : C ∩ (read ⁻¹' E) ⊆ rest ⁻¹' D := by
    intro v h
    apply ok (rest v) (show v ∈ rest ⁻¹' A from hC ▸ h.1) (read v) h.2
    intro j hj hfit
    exact suffix_take_restrict le v _ m fit j hj (by omega) _ eq.symm
  have low := cond_real_mono_on (words ν (M+m)) (Set.to_countable C).measurableSet mass use
  change Q.real (read ⁻¹' E) ≤ Q.real (rest ⁻¹' D) at low
  rw [Measure.real,Measure.real,suffix.measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet,
    proj.measure_preimage (Set.to_countable D).measurableSet.nullMeasurableSet] at low
  exact low
end OuterEntrance
end ORRW.Theorem11.Coupling
