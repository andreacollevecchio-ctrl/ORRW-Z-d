import PolicyLocalCover
import ReadyAtFromChildEstimates
import PeriodicMarkedGreenFromChild

/-! Convert the child-policy bound on the transformed table, with local
displacement on the tested windows, into the proposal-clock readiness estimate. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

/-- At the actual child radius of horizon m, local policy inputs give the
full-history ordinary readiness estimate with failure probability at most m⁻¹⁰⁰⁰. -/
theorem readyAt_windows_of_local_policies (T : Table (Cell d) I L) (hd : 1 ≤ d)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice (changeCoordinates W T) e)
    (Cv Kc Cex k1 : ℝ) (hCv : 0<Cv) (hKc : 0≤Kc+1) (hCex : 0≤Cex) (hk1 : 0≤k1) :
    ∃ Jt : ℝ, 0≤Jt ∧ (∀ r z, dist (tick (changeCoordinates W T) r z).1 z.1 ≤ Jt) ∧
    let S := changeCoordinates W T
    ∀ᶠ m : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a≤1) (count : ℕ) (centres : Set (Cell d)),
      let R := freshB m
      let ν := tickLaw I L a ha
      let C := fun x => policyWindowTests R x Cv Kc count centres
      (∀ z : St (Cell d) I, (iid ν (hScale R + 1)).real
        {w | ∃ u, (hScale R : ℝ) ^ (0.6 : ℝ) <
            cellVisits (markedProposalCell T z w) u (hScale R + 1)} ≤
          (hScale R : ℝ) ^ (-(25 * (Pstar d + 9)))) →
      (∀ n, 100*R^2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
        ∀ policy : CoverPolicy S i R (M+R^2) x (C x),
        ∃ Trig, (iid ν (M+R^2+1+(hScale R+1))).real Trig ≤ 3*(R:ℝ)^(-(Pstar d+5)) ∧
          PolicyInputsW S i R (M+R^2) x (C x) Cex k1 Jt policy Trig) →
      ∀ i, (words ν m).real {w | ¬∀ b, b+freshH m ≤ m → (7:ℝ)/10*freshH m ≤
        rc (ReadyAt (pos S i (List.ofFn w)) (Kc+1) m) b (freshH m)} ≤ (m:ℝ)^(-1000:ℝ) := by
  obtain ⟨Jt,hJ,step⟩ := exists_stepBound T W
  refine ⟨Jt,hJ,step,?_⟩
  intro S
  have step' : ∀ r z, ‖(tick S r z).1-z.1‖ ≤ Jt := fun r z => by
    rw [← dist_eq_norm]; exact step r z
  have child := childData_of_policyInputsW T hd W inv Cv (Pstar d) Cex k1 hCv.le
    (by unfold Pstar; positivity) hCex hk1 Jt hJ step
  have grows : Tendsto freshB atTop atTop := tendsto_atTop.mpr eventually_freshB_ge
  filter_upwards [grows.eventually child, eventually_ge_atTop 4,
    readyAt_windows_of_child_estimates e lat hd Jt hJ step' (Kc+1) Cv hKc hCv] with m make hm windows
  intro a ha count centres R ν C site inputs
  exact windows ν (spliceChildAt_of_childData S a ha Cv Kc m hm
    (make a ha Kc count centres site inputs))

#print axioms readyAt_windows_of_local_policies
end ORRW.Theorem11.Coupling
