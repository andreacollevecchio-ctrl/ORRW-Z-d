import CoarseSupportedWeights
import FixedRateControllerInduction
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
/-- The coarse component of the tangent net requirement. The test used to
construct flags need not be conditioned on any list or policy history. -/
def CoarseNetsAt (f : Family d) (I L : Type*) (R : ℕ) (q : Cell d → ℝ≥0)
    (mass cap : ℝ) : Prop :=
  ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (P : CoverPolicy T i R N c C) (U : Finset (Cell d))
    (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
    let D := f.test P U none
    let F := D.finalFlags (fun j : U => j.val) w
    D.hit (fun j : U => j.val) w →
    ∀ par : FineEscapeParams,
    Nonempty (TangentNet F D.ell mass cap D.threshold (f.escapeSupportAt q R c par none F))

/-- Coarse case of the escape estimate for the actual trigger. Uniform
constants precede the choices of family, radius, realized rate and history. -/
theorem coarse_trigger_tangentNet_at_rate (hd : 4 ≤ d) :
    ∃ (K : ℕ) (mass cap : ℝ), 1 ≤ K ∧ 0 < mass ∧ 1 ≤ cap ∧
      ∀ f : Family d, 0 < f.Cv → K ≤ f.g.k₀ →
      ∀ᶠ R : ℕ in atTop,
        1 ≤ R/f.g.Q ∧ ∀ q, RealizedRate q → f.CoarseNetsAt I L R q mass cap := by
  obtain ⟨K,p,hK,hp,raw⟩ := coarse_trigger_raw_weights (I:=I) (L:=L) hd
  obtain ⟨a,ha,pre⟩ := prepended_escape_comparison (d:=d) (by omega)
  obtain ⟨l₀,big⟩ := eventually_atTop.mp pre
  refine ⟨K,a*p,max 1 (a*coarseRawCap d),hK,mul_pos ha hp,le_max_left _ _,?_⟩
  intro f cv large
  have qpos : 0 < f.g.Q := by have := f.g.q; omega
  filter_upwards [raw f cv large,eventually_ge_atTop (l₀*f.g.Q)] with R good far
  refine ⟨good.1,?_⟩
  rintro q ⟨Ξ,mΞ,B,rfl⟩ T i N c C P U w D F hit par
  obtain ⟨net⟩ := good.2.2 T i N c C P U w hit Ξ B
  exact coarse_net_of_raw B ha (big _ ((Nat.le_div_iff_mul_le qpos).mpr far))
    good.1 good.2.1 net

theorem CoarseNetsAt.relax {f : Family d} {R : ℕ} {q : Cell d → ℝ≥0}
    {mass cap m b : ℝ} (cert : f.CoarseNetsAt I L R q mass cap)
    (hm : m ≤ mass) (hb : cap ≤ b) : f.CoarseNetsAt I L R q m b := by
  intro T i N c C P U w D F hit par
  obtain ⟨net⟩ := cert T i N c C P U w hit par
  exact ⟨{ net with
    weight1 := fun z hz => (net.weight1 z hz).trans hb
    mass := (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans net.mass }⟩
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
