import LocalPolicyReadyWindows
import MarkedSitePullback

/-!
# Periodic specializations with the marked-site estimate discharged

* `marked_site_periodic`: for all sufficiently large `R : ℕ` (threshold chosen before `a` and `z`), every
  `a` with `1/2 ≤ a.toReal ≤ 1` and every real start `z = (x, i, H)` with any finite marking `H`,
  the probability that some cell receives more than `h^0.6` visits in the `h+1` counted ticks
  (`h = hScale R`, last tick included) is at most `h^(-A)`.
* `childData_of_policyInputsW_periodic`: `childData_of_policyInputsW` with the `site` premise removed.
* `readyAt_windows_of_local_policies_periodic`: `readyAt_windows_of_local_policies` with the `site`
  premise removed (at `R := freshB m`, `Pc := Pstar d`).

Both add `1/2 ≤ a.toReal` to the quantifier on `a` (the estimate is false near `a = 0`), and
the table hypotheses `3 ≤ d`, `LatticeTable T`, `LatticeConnected T`, `PeriodicReversal T`.
The trigger bound and `PolicyInputsW` stay explicit.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

/-- The uniform marked-site tail on the actual periodic real-cell table, at scale `hScale R`. -/
theorem marked_site_periodic (T : Table (Cell d) I L) (hd : 3 ≤ d) (hlat : LatticeTable T)
    (connected : LatticeConnected T) (rv : PeriodicReversal T) (A : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1 / 2 ≤ a.toReal → ∀ z : St (Cell d) I,
      (iid (tickLaw I L a ha) (hScale R + 1)).real
        {w | ∃ u, (hScale R : ℝ) ^ (0.6 : ℝ) <
          cellVisits (markedProposalCell T z w) u (hScale R + 1)} ≤ (hScale R : ℝ) ^ (-A) := by
  obtain ⟨B, E, B0, E0, pot⟩ := pullback_potentials hd hlat connected rv
  have large : Tendsto (fun R : ℕ => hScale (R : ℝ)) atTop atTop :=
    (tendsto_nat_ceil_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.04))).comp
      tendsto_natCast_atTop_atTop
  exact large.eventually (marked_site_of_pullback_potentials hlat B E A B0 E0 pot)

/-- `childData_of_policyInputsW` on a periodic real-cell table, with the marked-site premise discharged.
The remaining hypotheses are the trigger bound and `PolicyInputsW`. -/
theorem childData_of_policyInputsW_periodic (T : Table (Cell d) I L) (hd : 3 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (Cv Pc Cex k1 : ℝ) (hCv : 0 ≤ Cv) (hPc : 0 ≤ Pc) (hCex : 0 ≤ Cex) (hk1 : 0 ≤ k1)
    (Jt : ℝ) (hJt : 0 ≤ Jt)
    (hstep : ∀ r z, dist (tick (changeCoordinates W T) r z).1 z.1 ≤ Jt) :
    let S := changeCoordinates W T
    ∀ᶠ R : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1 / 2 ≤ a.toReal →
      ∀ (Kc : ℝ) (count : ℕ) (lat : Set (Cell d)),
      let ν := tickLaw I L a ha
      let C := fun c => policyWindowTests R c Cv Kc count lat
      (∀ n, 100 * R ^ 2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n + 1 ≤ M →
        ∀ policy : CoverPolicy S i R (M + R ^ 2) x (C x),
        ∃ Trig, (iid ν (M + R ^ 2 + 1 + (hScale R + 1))).real Trig ≤
          3 * (R : ℝ) ^ (-(Pc + 5)) ∧
          PolicyInputsW S i R (M + R ^ 2) x (C x) Cex k1 Jt policy Trig) →
      ChildData S a ha Cv Pc Kc R := by
  intro S
  have site := marked_site_periodic T hd hlat connected rv (25 * (Pc + 9))
  have child := childData_of_policyInputsW T (by omega) W inv Cv Pc Cex k1 hCv hPc hCex hk1 Jt hJt hstep
  filter_upwards [child, site] with R hc hs
  intro a ha half Kc count lat ν C inputs
  exact hc a ha Kc count lat (hs a ha half) inputs

/-- `readyAt_windows_of_local_policies` on a periodic real-cell table, with the marked-site premise
discharged at `R := freshB m`, `Pc := Pstar d`.  The remaining hypotheses are the trigger bound and
`PolicyInputsW`. -/
theorem readyAt_windows_of_local_policies_periodic (T : Table (Cell d) I L) (hd : 3 ≤ d)
    (hlat : LatticeTable T) (connected : LatticeConnected T) (rv : PeriodicReversal T)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice (changeCoordinates W T) e)
    (Cv Kc Cex k1 : ℝ) (hCv : 0 < Cv) (hKc : 0 ≤ Kc + 1) (hCex : 0 ≤ Cex) (hk1 : 0 ≤ k1) :
    ∃ Jt : ℝ, 0 ≤ Jt ∧ (∀ r z, dist (tick (changeCoordinates W T) r z).1 z.1 ≤ Jt) ∧
    let S := changeCoordinates W T
    ∀ᶠ m : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1 / 2 ≤ a.toReal →
      ∀ (count : ℕ) (centres : Set (Cell d)),
      let R := freshB m
      let ν := tickLaw I L a ha
      let C := fun x => policyWindowTests R x Cv Kc count centres
      (∀ n, 100 * R ^ 2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n + 1 ≤ M →
        ∀ policy : CoverPolicy S i R (M + R ^ 2) x (C x),
        ∃ Trig, (iid ν (M + R ^ 2 + 1 + (hScale R + 1))).real Trig ≤
          3 * (R : ℝ) ^ (-(Pstar d + 5)) ∧
          PolicyInputsW S i R (M + R ^ 2) x (C x) Cex k1 Jt policy Trig) →
      ∀ i, (words ν m).real {w | ¬∀ b, b + freshH m ≤ m → (7 : ℝ) / 10 * freshH m ≤
        rc (ReadyAt (pos S i (List.ofFn w)) (Kc + 1) m) b (freshH m)} ≤ (m : ℝ) ^ (-1000 : ℝ) := by
  obtain ⟨Jt, hJ, step, main⟩ :=
    readyAt_windows_of_local_policies T (by omega) W inv e lat Cv Kc Cex k1 hCv hKc hCex hk1
  refine ⟨Jt, hJ, step, ?_⟩
  intro S
  have site := marked_site_periodic T hd hlat connected rv (25 * (Pstar d + 9))
  have grows : Tendsto freshB atTop atTop := tendsto_atTop.mpr eventually_freshB_ge
  filter_upwards [main, grows.eventually site] with m hm hs
  intro a ha half count centres R ν C inputs
  exact hm a ha count centres (hs a ha half) inputs

#print axioms marked_site_periodic
#print axioms childData_of_policyInputsW_periodic
#print axioms readyAt_windows_of_local_policies_periodic

end ORRW.Theorem11.Coupling
