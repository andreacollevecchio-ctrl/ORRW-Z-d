import GreenRecordedCrossings
import BrownianStoppedIdentity

/-!
# Task 51: the annulus-law component of `GreenBrownianInput`

`GreenBrownianInput d I L n` asks for a Brownian realization `U` on a standard Borel probability
space together with `StandardBrownianAnnulusLaw d Ω'` on each product space
`Ω' = (((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω) × (Fin N → Rows I L)`.

`StandardBrownianAnnulusLaw d Ω'` is a statement about *every* Brownian motion on *every* measurable
space `Ω'`, so it is supplied by `standardBrownianAnnulusLaw_all` (this task) for `d ≥ 3`.
What remains of `GreenBrownianInput` is the realization of the driving Brownian motion on a
standard Borel space (`GreenBrownianRealization`), which is NOT proved here (Mathlib at the pinned
revision has no Brownian motion); `greenBrownianInput_of_realization` combines the two.


-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
universe uBM

/-- The annulus law on the product spaces of `GreenBrownianInput`, for every driving space `Ω`. -/
theorem standardBrownianAnnulusLaw_green {d : ℕ} (hd : 3 ≤ d) {I L : Type*} [Fintype I]
    [Fintype L] [MeasurableSpace L] (Ω : Type uBM) [MeasurableSpace Ω] (m N : ℕ) :
    StandardBrownianAnnulusLaw d
      ((((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω) × (Fin N → Rows I L)) :=
  standardBrownianAnnulusLaw_all hd _

/-- The data of `GreenBrownianInput` other than the annulus-law component. -/
abbrev GreenBrownianRealization (_d : ℕ) (I L : Type*) [Fintype I] [Fintype L]
    (n : ℕ) : Prop := StandardRealizationAt.{uBM,_,_} I L n

/-- `GreenBrownianInput` from a Brownian realization: the annulus-law component is now proved. -/
theorem greenBrownianInput_of_realization {d : ℕ} (hd : 3 ≤ d) {I L : Type*} [Fintype I]
    [Fintype L] [MeasurableSpace L] {n : ℕ} (h : GreenBrownianRealization.{uBM, _, _} d I L n) :
    GreenBrownianInput.{uBM, _, _} d I L n := by
  obtain ⟨Ω, mΩ, sΩ, neΩ, P, pr, U, zero, cont, meas, ind, law⟩ := h
  exact ⟨Ω, mΩ, sΩ, neΩ, P, pr, U, zero, cont, meas, ind, law,
    fun m N => standardBrownianAnnulusLaw_green hd Ω m N⟩

/-- The `data` hypothesis shape of `greenBound_of_recorded_crossings`, from a realization. -/
theorem greenData_of_realization {d : ℕ} (hd : 3 ≤ d) {I L : Type*} [Fintype I] [Fintype L]
    [MeasurableSpace L] {n : ℕ} {Q : Prop}
    (h : GreenBrownianRealization.{uBM, _, _} d I L n ∧ Q) :
    GreenBrownianInput.{uBM, _, _} d I L n ∧ Q :=
  ⟨greenBrownianInput_of_realization hd h.1, h.2⟩

#print axioms standardBrownianAnnulusLaw_green
#print axioms greenBrownianInput_of_realization
#print axioms greenData_of_realization

end ORRW.Theorem11.Coupling
