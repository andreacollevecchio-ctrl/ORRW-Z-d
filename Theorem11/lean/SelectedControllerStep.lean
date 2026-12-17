import SelectedCatalogue
import PeriodicGreenCoordinates

open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
open OuterEntrance

variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

omit [Nonempty L] in
/-- One fixed candidate can use its own interruption clock, constants and comparator. -/
theorem candidateBad_of_inputs {Ξ : Type*} [MeasurableSpace Ξ]
    {T : Table (Cell d) I L} {i : I} {R N : ℕ} {c : Cell d} {C : Conc (Cell d)}
    (P : CoverPolicy T i R N c C) (F : FineData d)
    (μ : Measure (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L)) [IsProbabilityMeasure μ]
    (B : OccupationBrownian d Ξ) (a A C₀ α β κ lam Ke Kb poleExponent : ℝ)
    (poles : Finset (Cell d)) (eq : F.sc.Clog = lemmaClog a Kb)
    (S : LemmaScalars F.sc.r F.sc.R F.sc.t F.sc.ξ F.sc.L F.sc.D a A C₀ α β κ lam Ke Kb poleExponent poles)
    (h : LogOccupationInputs S μ (fun t w => policyHist R w t) (policyPath T i R N c C P)
      (clock P F) B F.centres) :
    μ.real (candidateBad P F) ≤ (F.sc.R:ℝ)^(-A) := by
  have hb := (occupationConclusion_of_inputs μ _ _ _ B _ _ _ _ _ _ a A C₀ α β κ lam Ke Kb
    poleExponent _ poles S h).weighted
  rw [← eq] at hb
  exact hb

/-- The selection probability and the per-candidate occupation bounds suffice at
the two remaining units of the controller budget. -/
theorem controller_step_of_catalogue (T : Table (Cell d) I L) (hd : 4 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (R0 Q : ℕ) (hQ : 2 ≤ Q) (Cv Kc k1 Jt : ℝ) (hCv : 0 ≤ Cv)
    (hk1 : 0 ≤ k1) (hJ : 0 ≤ Jt)
    (hstep : ∀ row z, dist (tick (changeCoordinates W T) row z).1 z.1 ≤ Jt) :
    let e := matrixCellEquiv W inv
    let S := changeCoordinates W T
    let Pc := Pstar d
    ∀ᶠ R : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1/2 ≤ a.toReal →
      ∀ (count : ℕ → ℕ) (lat : ℕ → Set (Cell d)),
      let ν := tickLaw I L a ha
      let tests := fun j x => policyWindowTests j x Cv Kc (count j) (lat j)
      (∀ j ≥ R0, j < R → ChildPolicyBounds S a ha Pc j (tests j)) →
      (∀ n, 100*R^2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
        let N := M+R^2
        let H := N+1+(hScale (R:ℝ)+1)
        ∀ P : CoverPolicy S i R N x (tests R x), ∀ U : Finset (Cell d),
        (∀ y, y ∈ U ↔ dist y x ≤ 2*R ∧ ∃ z : Fin d → ℤ, e.symm y = latticePoint z) →
        let fails := fun j => parentSeparatedFailures S P j (tests j) U H ⌈4/eta d⌉₊
        let paid := fails (R/Q) ∪ fails (rScale d R)
        ∃ (cat : Finset (FineData d)) (Hmax : ℕ) (b : ℝ),
          CatalogueFit (C:=tests R x) (R:=R) (c:=x) cat e Hmax Jt k1 ∧
          (cat.card:ℝ) ≤ (R:ℝ)^b ∧
          (iid ν H).real (missingCandidate P cat paid) ≤ (R:ℝ)^(-Pc-5) ∧
          ∀ F ∈ cat, (iid ν H).real (candidateBad P F) ≤ (R:ℝ)^(-(Pc+5+b))) →
      ChildPolicyBounds S a ha Pc R (tests R) := by
  intro e S Pc
  have prev := controller_step_of_remaining_triggers T hd hlat connected rv W inv e R0 Q hQ
    Cv Kc (packingFactor e) k1 Jt hCv (by unfold packingFactor; positivity) hk1 hJ hstep
  filter_upwards [prev, eventually_ge_atTop 1] with R useR one
  intro a ha half count lat ν tests earlier supply
  apply useR a ha half count lat earlier
  intro n hn i x M hM N H P U hU fails
  let paid := fails (R/Q) ∪ fails (rScale d R)
  obtain ⟨cat,Hmax,b,fit,card,miss,per⟩ := supply n hn i x M hM P U hU
  have pos : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have all : (iid ν H).real (⋃ F ∈ cat, candidateBad P F) ≤ (R:ℝ)^(-Pc-5) := by
    apply (measureReal_biUnion_finset_le cat (candidateBad P)).trans
    apply (Finset.sum_le_sum per).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right card (Real.rpow_nonneg pos.le (-(Pc+5+b)))).trans
    rw [← Real.rpow_add pos,show b + -(Pc+5+b) = -Pc-5 by ring]
  refine ⟨_,?_,inputs_from_catalogue P e (tableInLattice_changeCoordinates T hlat W inv)
    Hmax Jt k1 hJ hstep cat fit paid⟩
  rw [two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add miss all)

end ORRW.Theorem11.Coupling
