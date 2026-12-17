import DirectedComparison
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation

namespace Family
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (f : Family d)

/-- The independent geometric and probabilistic obligations that remain.
The two scale-independent cost restrictions and positivity of the tangent
horizon are supplied once, outside the universal list quantifier. -/
def AfterEntranceSupply (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (R : ℕ)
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
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
          f.AfterEntrance P point l u.A₀ u.b tm μ β
            (fun a F j z w => supports a F j z w ∧
              ∀ k h, l.2.1 k = some h → h ∈ F)


set_option maxHeartbeats 1200000 in
theorem supply_with_entrance {T : Table (Cell d) I L} {ν : Measure (Rows I L)}
    [IsProbabilityMeasure ν] {R : ℕ} (u : f.NetBudget)
    (ha : 0 < u.A₀) (hc : u.b.c ≤ 1) (hC : 4 ≤ u.b.C)
    (J : ℝ) (entry : f.EntranceInputs T ν R J)
    (rest : f.AfterEntranceSupply T ν R u) : f.ComparisonSupply T ν R u := by
  intro n point grid m big i x M hm N μ P U enum support
  obtain ⟨nets,each⟩ := rest n point grid m big i x M hm P U enum
  refine ⟨nets,?_⟩
  intro l ok tm
  obtain ⟨Ξ,ms,β,h⟩ := each l ok tm
  exact ⟨Ξ,ms,β,J,f.comparisons_after_entrance P point l u.A₀ u.b tm ν J entry
    u.par ok ha hc hC β h⟩

theorem weighted_after_entrance (hd : 4 ≤ d) (u : f.NetBudget)
    (ha : 0 < u.A₀) (hc : u.b.c ≤ 1) (hC : 4 ≤ u.b.C) :
    ∀ᶠ R : ℕ in atTop, ∀ (T : Table (Cell d) I L) (ν : Measure (Rows I L))
      [IsProbabilityMeasure ν] (J : ℝ), f.EntranceInputs T ν R J →
      f.AfterEntranceSupply T ν R u →
      f.WeightedInputs T ν R f.g.holes (2*f.g.holes+2) (2*129^d) := by
  filter_upwards [f.weightedInputs_of_comparisonSupply (I:=I) (L:=L) hd u] with R step
  intro T ν law J entry rest
  exact step T ν (f.supply_with_entrance u ha hc hC J entry rest)
end Family
end ORRW.Theorem11.Coupling.OuterEntrance
