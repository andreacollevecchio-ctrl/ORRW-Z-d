import ExcursionReturnObserved
import CatalogueController
import CatalogueFlux
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

namespace OuterEntrance.Family

/-- One extra power for the occupation and list budgets in missing_bound. -/
noncomputable def target (f : Family d) := Pstar d + 5 + (f.exponent + 1)

/-- A local block construction on the candidate's own stopped record. -/
def BlockInput (f : Family d) {T : Table (Cell d) I L} {i : I} {R N : ℕ} {x : Cell d}
    (P : CoverPolicy T i R N x (f.tests R x))
    (μ : Measure (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L))
    (cfg : FineData d) (a₀ κ ε : ℝ) : Prop :=
  let Y := policyPath T i R N x (f.tests R x) P
  let hist := fun s w => policyHist (N:=N) (I:=I) (L:=L) R w s
  ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ),
    StoppedOccupationComparison μ hist Y (clock P cfg) (trialRegion cfg) cfg.sc.r R B →
    ∀ m0, HoleParams d f.g.holes f.Lh cfg.sc.r R m0 (tubeP d cfg.sc.t f.g.ξ) →
    qHole d f.g.holes f.Lh m0 ≤ ε →
    ∀ poles : Finset (Cell d), (∀ p ∈ poles, ‖p‖ ≤ (cfg.sc.t-f.g.ξ/2)*R) →
    Nonempty (ChronologicalBlocks cfg μ hist Y (clock P cfg) B a₀ κ poles)

/-- Conditions involving only fixed constants. -/
structure Calibrated (f : Family d) (Lmin a₀ κ : ℝ) : Prop where
  cvPos : 0 < f.Cv
  holes : Lmin ≤ f.Lh
  smooth : 1 ≤ f.D
  length : 1 ≤ a₀*f.D^2
  threshold : lemmaClog a₀ (blockCost d f.Cv f.target κ f.g.ξ) ≤ f.Clog

/-- These fixed conditions are compatible for arbitrary positive duration,
visit and drift constants, even with additional lower bounds on L and D. -/
theorem exists_calibrated (g : Mesh d) (e : Cell d ≃L[ℝ] Cell d)
    (Cv Lmin Dmin a₀ κ : ℝ) (hv : 0 < Cv) (ha : 0 < a₀) :
    ∃ f : Family d, f.g = g ∧ f.e = e ∧ f.Cv = Cv ∧ Dmin ≤ f.D ∧ f.Lh < f.D ∧
      f.Calibrated Lmin a₀ κ := by
  let Lh := max 1 Lmin
  let D := max Dmin (max (Lh+1) (1/a₀))
  have l : 1 ≤ Lh := le_max_left .. 
  have dl : Lh+1 ≤ D := (le_max_left ..).trans (le_max_right ..)
  have da : 1/a₀ ≤ D := (le_max_right ..).trans (le_max_right ..)
  have one : 1 ≤ D := by linarith
  have sc : 1 ≤ a₀*D^2 := by
    rw [div_le_iff₀ ha] at da
    exact (da.trans (mul_le_mul_of_nonneg_right (show D ≤ D^2 by nlinarith) ha.le)).trans_eq
      (mul_comm ..)
  let A := Pstar d + 5 + (((d*g.holes+1:ℕ):ℝ) + 1)
  let cost := lemmaClog a₀ (blockCost d Cv A κ g.ξ)
  let Cl := max 0 cost
  let K := 3*(1+D^2/(1/100:ℝ)^2)*Cl+3
  let f : Family d := ⟨g,e,Cv,Lh,D,Cl,K+1,hv.le,l,by linarith,le_max_left ..,
    show K < K+1 by linarith⟩
  exact ⟨f,rfl,rfl,rfl,le_max_left ..,show Lh < D by linarith,
    hv,le_max_right ..,one,sc,show cost ≤ Cl from le_max_right ..⟩

theorem k_nonneg (f : Family d) : 0 ≤ f.K := by
  have := f.clog
  exact (show 0 ≤ 3*(1+f.D^2/(1/100:ℝ)^2)*f.Clog+3 by positivity).trans f.budget.le

end OuterEntrance.Family
end ORRW.Theorem11.Coupling
