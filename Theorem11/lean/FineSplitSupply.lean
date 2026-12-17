import FineJoinedEscape
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Metric Filter

namespace OuterEntrance.Family
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction
open ORRW.PolicyRecord ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
variable {I L : Type*} (f : Family d)

/-- Preserve separate mass and cap values for the two kinds of trigger. -/
noncomputable def splitBudget (b : f.WeightConstants) {A₀ : ℝ}
    (ha : 0 ≤ A₀) (hb : A₀ + 5 ≤ b.H) (par : FineEscapeParams)
    {m₀ m₁ c₀ c₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hc₀ : 1 ≤ c₀) (hc₁ : 1 ≤ c₁)
    (coarse : b.escape none ≤ netEscape d m₀ c₀)
    (fine : ∀ t, b.escape (some t) ≤ netEscape d m₁ c₁)
    (k₀ : 1 ≤ f.g.k₀) (k₁ : 1 ≤ f.g.k₁) : f.NetBudget where
  b := b
  A₀ := A₀
  ha := ha
  hb := hb
  par := par
  mass := fun t => if t.isSome then m₁ else m₀
  cap := fun t => if t.isSome then c₁ else c₀
  hA := fun t => by cases t; exact hc₀; exact hc₁
  hc := fun t => by cases t; exact hm₀.le; exact hm₁.le
  hesc := fun t => by cases t; exact coarse; exact fine _
  hk := fun t => by cases t; exact k₀; exact k₁

theorem lists_with_fine_nets [MeasurableSpace L] {R : ℕ} {q : Cell d → ℝ≥0}
    {T : Table (Cell d) I L} {ν : Measure (Rows I L)} {u : f.NetBudget}
    {mass cap : ℝ} (nets : f.FineNetsAt I L R q u.par mass cap)
    (hm : ∀ t, u.mass (some t) ≤ mass) (hc : ∀ t, cap ≤ u.cap (some t))
    (rest : f.ListsAt q T ν R u.b u.A₀ u.par) : f.FineAndListsAt q T ν R u := by
  intro n point grid m big i x M step N μ P V enum supports
  refine ⟨?_,rest n point grid m big i x M step P V enum⟩
  intro tag w _ hit test F
  obtain ⟨net⟩ := nets T i N x _ P V tag w hit
  exact ⟨{ net with
    weight1 := fun z hz => (net.weight1 z hz).trans (hc tag)
    mass := (mul_le_mul_of_nonneg_right (hm tag)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans net.mass }⟩

end OuterEntrance.Family
end ORRW.Theorem11.Coupling
