import OuterCertifiedRing
import RetryPremiseCounting

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}

theorem ringWidth_eq (cfg : FineData d) (c : Cell d)
    (lower : (rScale d cfg.sc.R)^2 ≤ cfg.sc.r^2) (upper : cfg.coarse ≤ cfg.sc.R) :
    ringWidth cfg c = hScale cfg.sc.r := by
  apply max_eq_left
  have h := rScale_mono d (Nat.cast_nonneg cfg.coarse) (Nat.cast_le.mpr upper)
  have r : rScale d cfg.sc.R ≤ cfg.sc.r := by nlinarith
  exact hScale_mono (Nat.cast_nonneg _) (Nat.cast_le.mpr (h.trans r))

/-- One cutoff and one scale threshold. The conclusion includes both the weak
discrepancy bound and its stopped Brownian consumer for the narrow region. -/
theorem comparison_of_ring_budget [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e)
    (Bp Cv Kc Cg : ℝ) (hBp : 0 ≤ Bp) (hCv : 0 < Cv) (hK : 0 ≤ Kc+1) (hCg : 0 ≤ Cg)
    (R0 : ℕ) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∃ Rmin : ℕ,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ (cfg : FineData d) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
      (P : CoverPolicy T i cfg.sc.R N c C) (Jstar Q : ℝ),
    let R := cfg.sc.R
    let ν := tickLaw I L a ha
    let region := excRegion cfg.centres cfg.sc.t cfg.sc.ξ cfg.sc.r R
    Rmin ≤ R → cfg.coarse ≤ R → RingBudget cfg c G.step Jstar Q Bp →
    (cfg.sc.t+cfg.sc.ξ)*R + G.step ≤ 4*(R:ℝ) →
    (∀ x, (∃ v : Fin d → ℤ, e.symm x = latticePoint v) → x ∈ cfg.lattice) →
    (∀ j ≥ R0, j < R → ChildData T a ha Cv (Pstar d) Kc j) →
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤ (horizonForm T ν G.root (4*R^2) u : ℝ) ∧
      (horizonForm T ν G.root (4*R^2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
    PolicyOffsetRetryWeak T i R N c C P ν (clock P cfg) region cfg.sc.r ∧
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
      StoppedOccupationComparison (words ν (N+1+(hScale (R:ℝ)+1)))
        (fun s w => policyHist R w s) (policyPath T i R N c C P)
        (clock P cfg) region cfg.sc.r R B := by
  obtain ⟨a₁,half,lt,R₁,retry⟩ := offsetRetryWeak_of_certified_potential hd G noLoop holdHalf
    step e lat Bp Cv Kc Cg hBp hCv hK hCg R0
  obtain ⟨m₂,compare⟩ := comparison_at_fine_clock G
  obtain ⟨m₃,tiles⟩ := eventually_atTop.mp (tile_budget 4 0.02 (by norm_num))
  obtain ⟨Rs,_,grow⟩ := rScale_between hd (max m₂ m₃)
  refine ⟨a₁,half,lt,max R₁ Rs,?_⟩
  intro a ha low cfg i N c C P Jstar Q R ν region large upper budget parent contains early stages spec
  have weak : 2⁻¹ ≤ a := by
    apply (ENNReal.toReal_le_toReal (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top ha)).mp
    simpa using half.trans low
  have hr := (grow R ((le_max_right ..).trans large)).1
  have r : rScale d R ≤ cfg.sc.r := by
    have h : (rScale d R)^2 ≤ cfg.sc.r^2 := budget.lower
    nlinarith
  have one := Nat.one_le_of_lt (Nat.cast_pos.mp budget.ring.rpos)
  have huge : max m₂ m₃ ≤ cfg.sc.r^2 := (hr.trans r).trans (by nlinarith)
  have fit (m : ℕ) (lo : cfg.sc.r^2 ≤ m) (_hi : m ≤ 4*R^2) :
      15*max (hScale cfg.sc.r) (cfg.test cfg.coarse c).S.h' ≤ freshH m := by
    rw [show max _ _ = hScale cfg.sc.r from ringWidth_eq cfg c budget.lower upper]
    have up := hScale_le_of_sq_le one lo
    have tile := tiles m ((le_max_right ..).trans (huge.trans lo))
    exact_mod_cast (show (15:ℝ)*hScale cfg.sc.r ≤ (freshH m:ℝ) by linarith only [up,tile])
  have stepD : ∀ row z, dist (tick T row z).1 z.1 ≤ G.step := fun row z => by
    rw [dist_eq_norm]
    exact step row z
  have lattice := absoluteCell_lattice P cfg e lat contains
  have h := budget.ring
  have ok := retry a ha low cfg i N c C P (5*cfg.sc.ξ) (cfg.test cfg.coarse c).S.h'
    ((le_max_left ..).trans large) budget.lower early stages (.inr ⟨rfl,rfl⟩) fit
    h.hInner h.hOut h.pr h.ps h.rpos (by linarith [h.ξnn]) (by linarith [h.ξnn])
    h.childFit parent lattice (certifiedPotential_of_ring cfg P budget hBp stepD lattice _ _)
  exact ⟨ok,compare a ha weak cfg i N c C P G.step stepD parent ((le_max_left ..).trans huge)
    (splices_of_stages T ν _ (fun j hj => (stages j hj).1)) spec ok⟩

end OuterEntrance
end ORRW.Theorem11.Coupling
