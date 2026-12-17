import CatalogueTrialInputs
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)}
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
namespace Family
variable (f : Family d) (P : CoverPolicy T i R N c C)

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Charge each of the two events with an extra power, to fit the exact single-unit
selection budget used by controller_step_of_catalogue. -/
theorem missing_bound (hd : 1 ≤ d) (J : ℝ) (hj : 0 ≤ J) (Jp M : ℕ) (Cp Pc : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d)
      (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (U : Finset (Cell d)),
      f.Enumerates R c U → TableInLattice T f.e →
      (∀ row z, dist (tick T row z).1 z.1 ≤ J) →
      ∀ (μ : Measure (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L)) [IsProbabilityMeasure μ],
      Nonempty (f.TrialInputs P U μ Jp M Cp (Pc+1)) →
      (∀ F ∈ f.catalogue R c U, μ.real (candidateBad P F) ≤
        (R:ℝ)^(-(Pc+5+(f.exponent+1)))) →
      μ.real (missingCandidate P (f.catalogue R c U) (f.paid P U)) ≤ (R:ℝ)^(-Pc-5) := by
  filter_upwards [f.scales hd J hj, f.polynomial, f.list_packing Jp M Cp,
    eventually_ge_atTop 2] with R sc poly pack two
  intro T i N c C P U enum lat step μ prob inputs per
  obtain ⟨A⟩ := inputs
  obtain ⟨b⟩ := pack c U enum A.n A.points
  have rt : (2:ℝ) ≤ R := by exact_mod_cast two
  have pos : (0:ℝ) < R := by linarith
  have all : μ.real (⋃ F ∈ f.catalogue R c U, candidateBad P F) ≤ (R:ℝ)^(-(Pc+1)-5) := by
    apply (measureReal_biUnion_finset_le _ (candidateBad P)).trans
    apply (Finset.sum_le_sum per).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (poly c U enum) (Real.rpow_nonneg pos.le _)).trans
    rw [← Real.rpow_add pos,show f.exponent + -(Pc+5+(f.exponent+1)) = -(Pc+1)-5 by ring]
  apply (measureReal_mono (μ:=μ) (f.missing_subset P sc hj step enum lat A)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add all (f.list_cost P A b)).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right rt (Real.rpow_nonneg pos.le _)).trans
  calc
    _ = (R:ℝ)^(1:ℝ) * (R:ℝ)^(-(Pc+1)-5) := by rw [Real.rpow_one]
    _ ≤ (R:ℝ)^(-Pc-5) := by apply le_of_eq; rw [← Real.rpow_add pos,show (1:ℝ)+(-(Pc+1)-5) = -Pc-5 by ring]

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

