import PolicyRecordFields

/-! Instantiate the two policy windows on the transformed periodic table. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling

variable {d : ℕ} {I L : Type*}

/-- Use the manuscript fraction and ordinary/fine lengths at this scale. The lattice and
the cap on the number of flag centres remain parameters of the test. -/
noncomputable def policyWindowTests (R : ℕ) (c : Cell d) (Cv Kc : ℝ)
    (count : ℕ) (lat : Set (Cell d)) : Conc (Cell d) where
  S := {
    u := c
    R := R
    ρ := ((rScale d R : ℕ) : ℝ) ^ d
    k₁ := count
    p := relaxedFraction R
    h := hScale R
    h' := hScale (rScale d R : ℝ)
    lat := lat }
  rho := 1/100
  K := Kc
  M := visitCap Cv R

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [Nonempty L]

/-- For the displayed tests, the marked site bound and a rare trigger with matching
parent inputs give child data. The scale threshold precedes the row law and the policy. -/
theorem childData_of_policyInputs (T : Table (Cell d) I L) (hd : 1 ≤ d)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (Cv Pc Cex k1 : ℝ) (hCv : 0 ≤ Cv) (hPc : 0 ≤ Pc) (hCex : 0 ≤ Cex) (hk1 : 0 ≤ k1) :
    let S := changeCoordinates W T
    ∀ᶠ R : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1) (Kc : ℝ) (count : ℕ) (lat : Set (Cell d)),
      let ν := tickLaw I L a ha
      let C := fun c => policyWindowTests R c Cv Kc count lat
      (∀ z : St (Cell d) I, (iid ν (hScale R + 1)).real
        {w | ∃ u, (hScale R : ℝ) ^ (0.6 : ℝ) <
          cellVisits (markedProposalCell T z w) u (hScale R + 1)} ≤
          (hScale R : ℝ) ^ (-(25 * (Pc + 9)))) →
      (∀ n, 100 * R ^ 2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n + 1 ≤ M →
        ∀ policy : CoverPolicy S i R (M + R ^ 2) x (C x),
        ∃ Trig, (iid ν (M + R ^ 2 + 1 + (hScale R + 1))).real Trig ≤
          3 * (R : ℝ) ^ (-(Pc + 5)) ∧
          PolicyInputs S i R (M + R ^ 2) x (C x) Cex k1 policy Trig) →
      ChildData S a ha Cv Pc Kc R := by
  intro S
  obtain ⟨R₀, hbase, makeCover⟩ := policyCover_of_inputs (I := I) (L := L) hd Cex k1 hCex hk1
  have buf := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (ORRW.ObservedRowController.ordinary_window_buffer S)
  have size := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (max R₀ (Real.exp (4 / eta d)))
  filter_upwards [childData_changeCoordinates_of_cover T W inv Cv Pc hCv hPc, buf, size]
    with R child inside large
  intro a ha Kc count lat ν C site data
  have hR₀ := (le_max_left _ _).trans large
  have hexp := (le_max_right _ _).trans large
  have hlog : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by linarith [hbase, hR₀])
  have hp : (3 / 4 : ℝ) ≤ relaxedFraction R := by
    unfold relaxedFraction
    linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) hlog]
  apply child a ha Kc C (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => le_rfl) (fun _ => hp) (fun _ => rfl) site
  intro n hn i x M hM
  exact makeCover S ν i R (M + R ^ 2) x (C x) Cv Pc hR₀ (inside x)
    rfl rfl rfl rfl rfl le_rfl hexp (data n hn i x M hM)

#print axioms childData_of_policyInputs

end ORRW.Theorem11.Coupling
