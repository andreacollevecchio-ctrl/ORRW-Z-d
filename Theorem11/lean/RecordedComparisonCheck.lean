import RecordedAnnulusPadding
import RecordedComparisonBudget
import CheckRemainingTaskExports

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum

/-- Retry windows can be tested using extra iid rows without changing the mass
of the actual comparison failure by the original process horizon. -/
theorem failureBy_prefix_mass {d M N : ℕ} {I L : Type*} [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (ν : Measure (Rows I L))
    [IsProbabilityMeasure ν] (T : Table (Cell d) I L) (i : I) (x : Cell d)
    (cap : ℕ → ℕ) (b n : ℕ) (hn : n ≤ M) (fit : M ≤ N) :
    (iid ν N).real (failureBy T i x cap b n) = (iid ν M).real (failureBy T i x cap b n) := by
  let π := proposalPrefix (A := Rows I L) M fit
  have mp : MeasurePreserving π (iid ν N) (iid ν M) :=
    selectRows ν ⟨Fin.castLE fit, Fin.castLE_injective fit⟩
  have e : failureBy T i x cap b n (N := N) = π ⁻¹' failureBy T i x cap b n := by
    ext w
    have same (t : ℕ) (ht : t≤n) : (List.ofFn (π w)).take t = (List.ofFn w).take t := by
      rw [prefixList, List.take_take, min_eq_left (ht.trans hn)]
    change (∃ t ≤ n, _) ↔ (∃ t ≤ n, _)
    constructor <;> rintro ⟨t, ht, h⟩ <;> refine ⟨t, ht, ?_⟩
    · rwa [same t ht]
    · rwa [← same t ht]
  unfold Measure.real
  rw [e, mp.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]

#print axioms failureBy_prefix_mass
#print axioms recordedStartFail_on_atom
#print axioms recorded_comparison_budget
#print axioms recorded_annulus_crossing
#print axioms crossing_conditional_prefix
end ORRW.Theorem11.Coupling
