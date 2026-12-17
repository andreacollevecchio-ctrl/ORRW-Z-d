import EscapeExport
import TangentExport
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation

namespace Family
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (f : Family d)

structure NetBudget where
  b : f.WeightConstants
  A₀ : ℝ
  ha : 0 ≤ A₀
  hb : A₀ + 5 ≤ b.H
  par : FineEscapeParams
  mass : Option f.g.Tag → ℝ
  cap : Option f.g.Tag → ℝ
  hA : ∀ a, 1 ≤ cap a
  hc : ∀ a, 0 ≤ mass a
  hesc : ∀ a, b.escape a ≤ netEscape d (mass a) (cap a)
  hk : ∀ a, 1 ≤ f.threshold a

/-- Use the same support for the net and all ready lists. -/
def ComparisonSupply (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (R : ℕ)
    (u : f.NetBudget) : Prop :=
  ∀ n : ℕ, ∀ point : Cell d → Fin n → Cell d,
    (∀ a : Option f.g.Tag, ∀ x z : Cell d, dist z x = 16*(f.scale R a:ℝ) →
        ∃ j, dist (point x j) z ≤ (1/(f.scale R a:ℝ)^2)/2 ∧
          dist (point x j) x = 16*(f.scale R a:ℝ)) →
    ∀ m, 100*R^2 < m → ∀ (i : I) (x : Cell d) (M : ℕ), m+1 ≤ M →
    let N := M+R^2
    let μ := iid ν (N+1+(hScale (R:ℝ)+1))
    ∀ P : CoverPolicy T i R N x (f.tests R x), ∀ U : Finset (Cell d),
    f.Enumerates R x U →
    let supports := f.escapeSupport R x u.par (U := U)
    (∀ a w, f.validTag P a w → (f.test P U a).hit (fun j : U => j.val) w →
      let D := f.test P U a
      let flags := D.finalFlags (fun j : U => j.val) w
      Nonempty (TangentNet flags D.ell (u.mass a) (u.cap a) D.threshold (supports a flags))) ∧
    ∀ l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2),
      f.listReady P point l u.b supports →
      ∀ tm : f.Timing P point l u.A₀ u.b,
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ) (J : ℝ),
          f.ComparisonData P point l u.A₀ u.b tm μ β
            (fun a F j z w => supports a F j z w ∧
              ∀ k h, l.2.1 k = some h → h ∈ F) J

set_option maxHeartbeats 1600000 in
theorem weightedInputs_of_comparisonSupply (hd : 4 ≤ d) (u : f.NetBudget) :
    ∀ᶠ R : ℕ in atTop, ∀ (T : Table (Cell d) I L) (ν : Measure (Rows I L))
      [IsProbabilityMeasure ν], f.ComparisonSupply T ν R u →
      f.WeightedInputs T ν R f.g.holes (2*f.g.holes+2) (2*129^d) := by
  filter_upwards [f.weightedInputs_of_local (I:=I) (L:=L) (by omega) u.A₀ u.b u.ha u.hb,
    f.weight_scales (by omega) u.b.cv] with R pack scales
  intro T ν law supply
  apply pack T ν
  intro n point grid m big i x M hm N μ P U enum
  obtain ⟨nets,each⟩ := supply n point grid m big i x M hm P U enum
  refine ⟨f.escapeSupport R x u.par, f.flux_of_tangentNets hd u.b u.mass u.cap
    u.hA u.hc u.hesc P U _ (fun a F j z _ _ => f.escapeSupport_mono R x u.par a F j z)
    (fun a => (scales.2.2 a).1) u.hk nets, ?_⟩
  intro l ready tm
  obtain ⟨Ξ,ms,β,J,h⟩ := each l ready tm
  refine f.local_of_comparisons P point l u.A₀ u.b tm ?_ μ β J h
  obtain ⟨lo,tot,F,tracked,slots,clear,geo,supported⟩ := ready
  exact ⟨lo,tot,F,tracked,slots,clear,geo,fun i => ⟨supported i,slots⟩⟩
end Family
end ORRW.Theorem11.Coupling.OuterEntrance
