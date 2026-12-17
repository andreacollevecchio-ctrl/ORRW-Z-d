import CoarseTriggerFlux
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
variable [MeasurableSpace L]
  (f : Family d)

/-- Remaining fixed-rate obligations after the coarse net has been supplied. -/
def FineAndListsAt (rateQ : Cell d → ℝ≥0) (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (R : ℕ)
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
    (∀ b w, f.validTag P (some b) w → (f.test P U (some b)).hit (fun j : U => j.val) w →
      let D := f.test P U (some b)
      let flags := D.finalFlags (fun j : U => j.val) w
      Nonempty (TangentNet flags D.ell (u.mass (some b)) (u.cap (some b)) D.threshold (supports (some b) flags))) ∧
    ∀ l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2),
      f.listReady P point l u.b supports →
      ∀ tm : f.Timing P point l u.A₀ u.b,
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
          β.rate = rateQ ∧ f.AfterEntrance P point l u.A₀ u.b tm μ β
            (fun a F j z w => supports a F j z w ∧
              ∀ k h, l.2.1 k = some h → h ∈ F)


theorem afterEntrance_of_fine_and_lists {R : ℕ} {q : Cell d → ℝ≥0}
    {T : Table (Cell d) I L} {ν : Measure (Rows I L)} {u : f.NetBudget}
    (coarse : f.CoarseNetsAt I L R q (u.mass none) (u.cap none))
    (rest : f.FineAndListsAt q T ν R u) :
    f.AfterEntranceSupplyAt q T ν R u := by
  intro n point grid m big i x M hm N μ P U enum supports
  obtain ⟨fine,lists⟩ := rest n point grid m big i x M hm P U enum
  refine ⟨?_,lists⟩
  intro a w valid hit
  cases a with
  | none => exact coarse T i N x _ P U w hit u.par
  | some b => exact fine b w valid hit

/-- End-to-end elimination of the coarse premise. The remaining nets are
required only for actual tagged fine triggers. -/
theorem afterEntrance_without_coarse (hd : 4 ≤ d) :
    ∃ (K : ℕ) (mass cap : ℝ), 1 ≤ K ∧ 0 < mass ∧ 1 ≤ cap ∧
      ∀ g : Family d, 0 < g.Cv → K ≤ g.g.k₀ →
      ∀ᶠ R : ℕ in atTop, ∀ q, RealizedRate q →
        ∀ (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (u : g.NetBudget),
          u.mass none ≤ mass → cap ≤ u.cap none →
          g.FineAndListsAt q T ν R u → g.AfterEntranceSupplyAt q T ν R u := by
  obtain ⟨K,mass,cap,hK,hm,hc,H⟩ := coarse_trigger_tangentNet_at_rate (I:=I) (L:=L) hd
  refine ⟨K,mass,cap,hK,hm,hc,?_⟩
  intro g cv large
  filter_upwards [H g cv large] with R good
  intro q realQ T ν u hm hc
  exact g.afterEntrance_of_fine_and_lists ((good.2 q realQ).relax hm hc)
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
