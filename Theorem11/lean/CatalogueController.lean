import CatalogueMissing
import SelectedControllerStep

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

def OuterEntrance.Family.Supply (f : Family d) (Jp den : ℕ) (Cp Pc : ℝ)
    {T : Table (Cell d) I L} {i : I} {R N : ℕ} {x : Cell d}
    (P : CoverPolicy T i R N x (f.tests R x)) (U : Finset (Cell d))
    (μ : Measure (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L)) : Prop :=
  Nonempty (f.TrialInputs P U μ Jp den Cp (Pc+1)) ∧
    ∀ F ∈ f.catalogue R x U, μ.real (candidateBad P F) ≤
      (R:ℝ)^(-(Pc+5+(f.exponent+1)))

/-- The fixed annulus and list catalogues are internal. The trigger input concerns
escape weights and observed trials at each fixed ready list. -/
theorem controller_step_of_candidate_trials (T : Table (Cell d) I L) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (f : Family d) (coords : f.e = matrixCellEquiv W inv)
    (R0 Jp den : ℕ) (Cp J : ℝ) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick (changeCoordinates W T) row z).1 z.1 ≤ J) :
    let S := changeCoordinates W T
    let Pc := Pstar d
    ∀ᶠ R : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1/2 ≤ a.toReal →
      let ν := tickLaw I L a ha
      (∀ j ≥ R0, j < R → ChildPolicyBounds S a ha Pc j (f.tests j)) →
      (∀ n, 100*R^2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
        let N := M+R^2
        let H := N+1+(hScale (R:ℝ)+1)
        ∀ P : CoverPolicy S i R N x (f.tests R x), ∀ U : Finset (Cell d),
        f.Enumerates R x U →
        f.Supply Jp den Cp Pc P U (iid ν H)) →
      ChildPolicyBounds S a ha Pc R (f.tests R) := by
  intro S Pc
  have prev := controller_step_of_catalogue T hd hlat connected rv W inv R0 f.g.Q f.g.q
    f.Cv f.K f.g.k₁ J f.cv (Nat.cast_nonneg _) hj step
  have lat : TableInLattice S f.e := by
    rw [coords]
    exact tableInLattice_changeCoordinates T hlat W inv
  have mb := f.missing_bound (I:=I) (L:=L) (by omega) J hj Jp den Cp Pc
  have ft := f.fits (by omega) J hj
  filter_upwards [prev, f.polynomial, ft, eventually_ge_atTop (1:ℕ), mb]
    with R applyR poly fit one bound
  intro a ha half ν earlier supply
  apply applyR a ha half (fun _ => f.g.k₁) (fun _ => f.lattice) earlier
  intro n hn i x M hm N H P U enum fails paid
  have hu : f.Enumerates R x U := by
    unfold Family.Enumerates Family.lattice
    rw [coords]
    exact enum
  obtain ⟨inputs,per⟩ := supply n hn i x M hm P U hu
  refine ⟨f.catalogue R x U,f.g.holes,f.exponent+1,?_,?_,
    bound S i N x _ P U hu lat step (iid ν H) inputs per,per⟩
  · exact coords ▸ fit x U
  · exact (poly x U hu).trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast one : (1:ℝ) ≤ R) (by linarith))

end ORRW.Theorem11.Coupling
