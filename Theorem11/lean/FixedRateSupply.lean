import FixedRateEntrance
import DirectedSupply
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation

namespace Family
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (f : Family d)

/-- A single deterministic rate for the candidate flags, all their
rounded weights and every comparison in the list. -/
def ComparisonSupplyAt (rateQ : Cell d → ℝ≥0) (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (R : ℕ)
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
    let supports := f.escapeSupportAt rateQ R x u.par (U := U)
    (∀ a w, f.validTag P a w → (f.test P U a).hit (fun j : U => j.val) w →
      let D := f.test P U a
      let flags := D.finalFlags (fun j : U => j.val) w
      Nonempty (TangentNet flags D.ell (u.mass a) (u.cap a) D.threshold (supports a flags))) ∧
    ∀ l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2),
      f.listReady P point l u.b supports →
      ∀ tm : f.Timing P point l u.A₀ u.b,
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ) (J : ℝ),
          β.rate = rateQ ∧ f.ComparisonData P point l u.A₀ u.b tm μ β
            (fun a F j z w => supports a F j z w ∧
              ∀ k h, l.2.1 k = some h → h ∈ F) J

set_option maxHeartbeats 1600000 in
theorem weightedInputs_of_comparisonSupplyAt (hd : 4 ≤ d) (u : f.NetBudget) :
    ∀ᶠ R : ℕ in atTop, ∀ (T : Table (Cell d) I L) (ν : Measure (Rows I L))
      [IsProbabilityMeasure ν] (rateQ : Cell d → ℝ≥0), f.ComparisonSupplyAt rateQ T ν R u →
      f.WeightedInputs T ν R f.g.holes (2*f.g.holes+2) (2*129^d) := by
  filter_upwards [f.weightedInputs_of_local (I:=I) (L:=L) (by omega) u.A₀ u.b u.ha u.hb,
    f.weight_scales (by omega) u.b.cv] with R pack scales
  intro T ν law rateQ supply
  apply pack T ν
  intro n point grid m big i x M hm N μ P U enum
  obtain ⟨nets,each⟩ := supply n point grid m big i x M hm P U enum
  refine ⟨f.escapeSupportAt rateQ R x u.par, f.flux_of_tangentNets hd u.b u.mass u.cap
    u.hA u.hc u.hesc P U _ (fun a F j z _ _ => f.escapeSupportAt_mono rateQ R x u.par a F j z)
    (fun a => (scales.2.2 a).1) u.hk nets, ?_⟩
  intro l ready tm
  obtain ⟨Ξ,ms,β,J,_,h⟩ := each l ready tm
  refine f.local_of_comparisons P point l u.A₀ u.b tm ?_ μ β J h
  obtain ⟨lo,tot,F,tracked,slots,clear,geo,supported⟩ := ready
  exact ⟨lo,tot,F,tracked,slots,clear,geo,fun i => ⟨supported i,slots⟩⟩

/-- The independent geometric and probabilistic obligations that remain.
The two scale-independent cost restrictions and positivity of the tangent
horizon are supplied once, outside the universal list quantifier. -/
def AfterEntranceSupplyAt (rateQ : Cell d → ℝ≥0) (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (R : ℕ)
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
    let supports := f.escapeSupportAt rateQ R x u.par (U := U)
    (∀ a w, f.validTag P a w → (f.test P U a).hit (fun j : U => j.val) w →
      let D := f.test P U a
      let flags := D.finalFlags (fun j : U => j.val) w
      Nonempty (TangentNet flags D.ell (u.mass a) (u.cap a) D.threshold (supports a flags))) ∧
    ∀ l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2),
      f.listReady P point l u.b supports →
      ∀ tm : f.Timing P point l u.A₀ u.b,
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
          β.rate = rateQ ∧ f.AfterEntrance P point l u.A₀ u.b tm μ β
            (fun a F j z w => supports a F j z w ∧
              ∀ k h, l.2.1 k = some h → h ∈ F)


set_option maxHeartbeats 1200000 in
theorem supply_with_entrance_at_rate {T : Table (Cell d) I L} {ν : Measure (Rows I L)}
    [IsProbabilityMeasure ν] {R : ℕ} {rateQ : Cell d → ℝ≥0} (u : f.NetBudget)
    (ha : 0 < u.A₀) (hc : u.b.c ≤ 1) (hC : 4 ≤ u.b.C)
    (J : ℝ) (entry : f.EntranceInputs T ν R J)
    (rest : f.AfterEntranceSupplyAt rateQ T ν R u) : f.ComparisonSupplyAt rateQ T ν R u := by
  intro n point grid m big i x M hm N μ P U enum support
  obtain ⟨nets,each⟩ := rest n point grid m big i x M hm P U enum
  refine ⟨nets,?_⟩
  intro l ok tm
  obtain ⟨Ξ,ms,β,eq,h⟩ := each l ok tm
  exact ⟨Ξ,ms,β,J,eq,f.comparisons_after_entrance_at_rate P point l u.A₀ u.b tm ν J entry
    rateQ u.par ok ha hc hC β h⟩

theorem weighted_after_entrance_at_rate (hd : 4 ≤ d) (u : f.NetBudget)
    (ha : 0 < u.A₀) (hc : u.b.c ≤ 1) (hC : 4 ≤ u.b.C) :
    ∀ᶠ R : ℕ in atTop, ∀ (T : Table (Cell d) I L) (ν : Measure (Rows I L))
      [IsProbabilityMeasure ν] (rateQ : Cell d → ℝ≥0) (J : ℝ), f.EntranceInputs T ν R J →
      f.AfterEntranceSupplyAt rateQ T ν R u →
      f.WeightedInputs T ν R f.g.holes (2*f.g.holes+2) (2*129^d) := by
  filter_upwards [f.weightedInputs_of_comparisonSupplyAt (I:=I) (L:=L) hd u] with R step
  intro T ν law rateQ J entry rest
  exact step T ν rateQ (f.supply_with_entrance_at_rate u ha hc hC J entry rest)
end Family
end ORRW.Theorem11.Coupling.OuterEntrance
