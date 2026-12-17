import FineTriggerAtRate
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

def EscapeNetsAt (f : Family d) (I L : Type*) (R : ℕ) (q : Cell d → ℝ≥0)
    (par : FineEscapeParams) (mass cap : ℝ) : Prop :=
  ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (P : CoverPolicy T i R N c C) (U : Finset (Cell d)) (b : Option f.g.Tag)
    (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
    let D := f.test P U b
    let F := D.finalFlags (fun j : U => j.val) w
    D.hit (fun j : U => j.val) w →
    Nonempty (TangentNet F D.ell mass cap D.threshold (f.escapeSupportAt q R c par b F))

theorem all_trigger_nets_at_rate (hd : 4 ≤ d) :
    ∃ (K : ℕ) (mass cap : ℝ), 1 ≤ K ∧ 0 < mass ∧ 1 ≤ cap ∧
      ∀ f : Family d, 0 < f.Cv → K ≤ f.g.k₀ → 1 ≤ f.g.k₁ →
      ∀ᶠ R : ℕ in atTop, ∀ q, RealizedRate q →
        ∀ par, FineFit d f.g.k₁ par → f.EscapeNetsAt I L R q par mass cap := by
  obtain ⟨K,m,b,hK,hm,hb,h⟩ := coarse_trigger_tangentNet_at_rate (I:=I) (L:=L) hd
  obtain ⟨p,c,hp,_,g⟩ := fine_trigger_tangentNet_at_rate (I:=I) (L:=L) hd
  refine ⟨K,min m p,max b c,hK,lt_min hm hp,hb.trans (le_max_left _ _),?_⟩
  intro f cv big kp
  filter_upwards [h f cv big,g f cv kp] with R coarse fine
  intro q realQ par fit T i N x C P U tag w test F hit
  cases tag with
  | none =>
    exact (coarse.2 q realQ).relax (min_le_left _ p) (le_max_left _ c) T i N x C P U w hit par
  | some t =>
    obtain ⟨net⟩ := fine.2 q realQ par fit T i N x C P U t w hit
    exact ⟨{ net with
      weight1 := fun z hz => (net.weight1 z hz).trans (le_max_right _ _)
      mass := (mul_le_mul_of_nonneg_right (min_le_right m p)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans net.mass }⟩

/-- Both triggers have the same lower coefficient after selecting separated
points. The coefficient is fixed before the mesh and the covariance. -/
theorem all_trigger_flux_at_rate (hd : 4 ≤ d) :
    ∃ (K : ℕ) (b : ℝ), 1 ≤ K ∧ 0 < b ∧
      ∀ f : Family d, 0 < f.Cv → K ≤ f.g.k₀ → 1 ≤ f.g.k₁ →
      ∀ᶠ R : ℕ in atTop, ∀ q, RealizedRate q →
      ∀ par, FineFit d f.g.k₁ par →
      ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
        (P : CoverPolicy T i R N c C) (U : Finset (Cell d)) (a : Option f.g.Tag)
        (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
        let D := f.test P U a
        let F := D.finalFlags (fun j : U => j.val) w
        D.hit (fun j : U => j.val) w →
        Nonempty (Flux F D.ell b D.threshold (f.escapeSupportAt q R c par a F)) := by
  obtain ⟨K,m,b,hK,hm,hb,h⟩ := all_trigger_nets_at_rate (I:=I) (L:=L) hd
  have bp := lt_of_lt_of_le one_pos hb
  refine ⟨K,netEscape d m b,hK,by unfold netEscape; positivity,?_⟩
  intro f cv big kp
  filter_upwards [h f cv big kp,f.weight_scales (by omega) cv] with R nets scales
  intro q realQ par fit T i N c C P U a w D F hit
  have lp : 0 < D.ell := lt_of_lt_of_le one_pos (scales.2.2 a).1
  have bound : 1 ≤ D.threshold := by
    change 1 ≤ f.threshold a
    cases a
    · exact hK.trans big
    · exact kp
  obtain ⟨net⟩ := nets q realQ par fit T i N c C P U a w hit
  exact flux_of_tangentNet hd lp hb hm.le bound
    (fun j z _ _ h => f.escapeSupportAt_mono q R c par a F j z h) net
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
