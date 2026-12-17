import BothEscapeNets
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
namespace OuterEntrance.Family
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
variable {I L : Type*}
variable [MeasurableSpace L] (f : Family d)

/-- Only the observed list comparison remains in this supply condition.
The fine and coarse escape weights need no input from the comparison. -/
def ListsAt (rateQ : Cell d → ℝ≥0) (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (R : ℕ)
    (b : f.WeightConstants) (A₀ : ℝ) (par : FineEscapeParams) : Prop :=
  ∀ n : ℕ, ∀ point : Cell d → Fin n → Cell d,
    (∀ a : Option f.g.Tag, ∀ x z : Cell d, dist z x = 16*(f.scale R a:ℝ) →
        ∃ j, dist (point x j) z ≤ (1/(f.scale R a:ℝ)^2)/2 ∧
          dist (point x j) x = 16*(f.scale R a:ℝ)) →
    ∀ m, 100*R^2 < m → ∀ (i : I) (x : Cell d) (M : ℕ), m+1 ≤ M →
    let N := M+R^2
    let μ := iid ν (N+1+(hScale (R:ℝ)+1))
    ∀ P : CoverPolicy T i R N x (f.tests R x), ∀ U : Finset (Cell d),
    f.Enumerates R x U →
    let supports := f.escapeSupportAt rateQ R x par (U := U)
    ∀ l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2),
      f.listReady P point l b supports →
      ∀ tm : f.Timing P point l A₀ b,
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
          β.rate = rateQ ∧ f.AfterEntrance P point l A₀ b tm μ β
            (fun a F j z w => supports a F j z w ∧
              ∀ k h, l.2.1 k = some h → h ∈ F)

theorem afterEntrance_of_nets_and_lists {R : ℕ} {q : Cell d → ℝ≥0}
    {T : Table (Cell d) I L} {ν : Measure (Rows I L)} {u : f.NetBudget}
    {mass cap : ℝ} (nets : f.EscapeNetsAt I L R q u.par mass cap)
    (hm : ∀ t, u.mass t ≤ mass) (hc : ∀ t, cap ≤ u.cap t)
    (rest : f.ListsAt q T ν R u.b u.A₀ u.par) :
    f.AfterEntranceSupplyAt q T ν R u := by
  intro n point grid m big i x M step N μ P U enum supports
  refine ⟨?_,rest n point grid m big i x M step P U enum⟩
  intro t w _ hit D F
  obtain ⟨net⟩ := nets T i N x _ P U t w hit
  exact ⟨{ net with
    weight1 := fun z hz => (net.weight1 z hz).trans (hc t)
    mass := (mul_le_mul_of_nonneg_right (hm t)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans net.mass }⟩

/-- The same mass and cap work at every tag and every realized rate. -/
noncomputable def sharedBudget (b : f.WeightConstants) {A₀ : ℝ}
    (ha : 0 ≤ A₀) (hb : A₀ + 5 ≤ b.H) (par : FineEscapeParams)
    {mass cap : ℝ} (hm : 0 < mass) (hc : 1 ≤ cap)
    (he : ∀ t, b.escape t ≤ netEscape d mass cap)
    (k₀ : 1 ≤ f.g.k₀) (k₁ : 1 ≤ f.g.k₁) : f.NetBudget where
  b := b
  A₀ := A₀
  ha := ha
  hb := hb
  par := par
  mass := fun _ => mass
  cap := fun _ => cap
  hA := fun _ => hc
  hc := fun _ => hm.le
  hesc := he
  hk := fun t => by cases t; exact k₀; exact k₁

end OuterEntrance.Family
end ORRW.Theorem11.Coupling
