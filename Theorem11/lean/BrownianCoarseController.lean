import BrownianTriggerCover
import CatalogueWeightBudget
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling

namespace OuterEntrance

/-- No change of the existing grid is necessary. It suffices to take the
first flag threshold large in terms of the dimension constant. -/
theorem Mesh.coarse_ratio_of_threshold (g : Mesh d) {C : ℝ}
    (large : C^2 ≤ g.k₀) (R : ℕ) :
    C * Real.sqrt (g.k₀+1) * (R/g.Q:ℕ) ≤ R := by
  have gap : (g.k₀:ℝ)+1 ≤ g.Q := by
    apply le_of_mul_le_mul_left _ g.delta_pos
    linarith only [g.dq,g.small,mul_nonneg g.delta_pos.le
      (show 0 ≤ (g.k₀:ℝ)+1 by positivity)]
  have bound : C ≤ Real.sqrt (g.k₀+1) :=
    le_trans (le_abs_self C) ((Real.sqrt_sq_eq_abs C).symm.le.trans
      (Real.sqrt_le_sqrt (by linarith)))
  have cmp : C * Real.sqrt (g.k₀+1) ≤ g.Q :=
    (mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)).trans
      ((Real.mul_self_sqrt (by positivity)).le.trans gap)
  refine (mul_le_mul_of_nonneg_right cmp (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast Nat.mul_div_le R g.Q

namespace Family

theorem positive_trigger_spend (f : Family d) (hd : 1 ≤ d) (cv : 0 < f.Cv) :
    ∀ᶠ R : ℕ in atTop,
      ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
        (P : CoverPolicy T i R N c C) (U : Finset (Cell d)) (a : Option f.g.Tag),
          0 < (f.test P U a).spend := by
  filter_upwards [f.weight_scales hd cv] with R ready
  intro T i N c C P U a
  have h := (ready.2.2 a).2.2
  have q := spend_ge _ h
  change 0 < ⌈f.Cv * (f.scale R a:ℝ)^2 * Real.log (f.scale R a)⌉₊ / 2
  exact_mod_cast (show (0:ℝ) < ((⌈f.Cv * (f.scale R a:ℝ)^2 *
    Real.log (f.scale R a)⌉₊ / 2 : ℕ):ℝ) by linarith)

/-- Lower bound for an actual trigger, including a tie at a deadline. The
choice of law is arbitrary and no escape data are needed here. -/
def CoarseTriggerMass (f : Family d) (a : ℝ) (R : ℕ) (I L : Type*) : Prop :=
  ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (P : CoverPolicy T i R N c C) (U : Finset (Cell d))
    (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
    let D := f.test P U none
    let F := D.finalFlags (fun j : U => j.val) w
    D.hit (fun j : U => j.val) w →
    ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ),
      ENNReal.ofReal (a * (f.g.k₀:ℝ)^(1-2/(d:ℝ)) *
        ((R/f.g.Q:ℕ):ℝ)^(d-2) * (R:ℝ)^2) ≤
        ∫⁻ y, B.law (coarseApproach B y c R (R/f.g.Q) F) ∂volume

theorem coarse_trigger_mass (hd : 4 ≤ d) :
    ∃ (K : ℕ) (a : ℝ), 1 ≤ K ∧ 0 < a ∧
      ∀ f : Family d, 0 < f.Cv → K ≤ f.g.k₀ →
      ∀ᶠ R : ℕ in atTop, f.CoarseTriggerMass a R I L := by
  obtain ⟨C,a,_,pa,law⟩ := coarse_protected_hit hd
  refine ⟨max 1 ⌈C^2⌉₊,a,le_max_left _ _,pa,?_⟩
  intro f cv large
  have kp : 1 ≤ f.g.k₀ := (le_max_left _ _).trans large
  have mp : C^2 ≤ f.g.k₀ := Nat.ceil_le.mp ((le_max_right _ _).trans large)
  have qp : 0 < f.g.Q := by have := f.g.q; omega
  filter_upwards [law, f.positive_trigger_spend (I:=I) (L:=L) (by omega) cv,
    eventually_ge_atTop (3*f.g.Q)] with R main spend big
  have lp : 3 ≤ R/f.g.Q := (Nat.le_div_iff_mul_le qp).mpr big
  intro T i N c V P U w D F hit Ω _ B
  obtain ⟨S,size,cov⟩ := f.coarse_trigger_cover P U w (by omega) kp (spend T i N c V P U none)
  exact main Ω B c U F (R/f.g.Q) f.g.k₀ f.g.k₀ lp kp
    (f.g.coarse_ratio_of_threshold mp R) (f.trigger_inner_separated P U none w hit) S size cov

end Family
end OuterEntrance
end ORRW.Theorem11.Coupling
