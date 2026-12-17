import FineIntegratedHitMass
import FineTailProbability
import BrownianCoarseController

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
open Metric
variable {d : ℕ} {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter

/-- Least integer meeting both the forward half-window cutoff and
the existing terminal-piece cutoff at the prescribed far distance. -/
noncomputable def fineHitMultiplier (d m : ℕ) (D : ℝ) : ℕ :=
  max (Nat.sqrt (2*fineLateCut d m (fineFar d m D))) (fineLateCut d m (2*D)) + 1

theorem fineHitMultiplier_iff {m a : ℕ} {D : ℝ} :
    fineHitMultiplier d m D ≤ a ↔
    2*fineLateCut d m (fineFar d m D) < a^2 ∧ fineLateCut d m (2*D) < a := by
  unfold fineHitMultiplier
  rw [Nat.succ_le_iff,max_lt_iff,Nat.sqrt_lt,pow_two]

/-- Specialize to the same far distance and multiplier as the checked fine
continuation. Only first-hit mass is asserted here. -/
theorem fine_integrated_hit_mass_at_far (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a k R : ℕ} {D J : ℝ} {c : Cell d}
    (cover : FineCoverAt F m l) (sp : innerSeparated c R l k F)
    (kp : 1 ≤ k) (big : d ≤ l) (hD : 1 ≤ D) (hJ : 20*(d:ℝ) ≤ J)
    (ha : fineHitMultiplier d m D ≤ a) :
    ENNReal.ofReal (fineHitConstant d * (k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) *
      ((a*l:ℕ):ℝ)^2) ≤ ∫⁻ y, B.law (fineApproach B y F l a (fineFar d m D) J) ∂volume := by
  have far : 16 < fineFar d m D := by
    unfold fineFar
    linarith only [hD,show (0:ℝ) ≤ 20*d*fineLateCut d m 8 by positivity]
  exact fine_integrated_hit_mass_of_cut B hd cover sp kp big far hJ
    (fineHitMultiplier_iff.mp ha).1

namespace OuterEntrance.Family
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction
open ORRW.PolicyRecord ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
variable {I L : Type*}

/-- Apply the forward estimate to the complete final flag set at an actual
tagged hit. No tangent net, rounding event or post-hit condition is used. -/
theorem fine_trigger_integrated_hit_mass (hd : 4 ≤ d) (f : Family d)
    (cv : 0 < f.Cv) (kp : 1 ≤ f.g.k₁) :
    ∀ᶠ R : ℕ in atTop,
      ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
        (P : CoverPolicy T i R N c C) (U : Finset (Cell d))
        (tag : f.g.Tag) (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
        let test := f.test P U (some tag)
        let F := test.finalFlags (fun j : U => j.val) w
        let l := rScale d R
        test.hit (fun j : U => j.val) w →
        ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
          (D J : ℝ) (a : ℕ), 1 ≤ D → 20*(d:ℝ) ≤ J → fineHitMultiplier d f.g.k₁ D ≤ a →
          ENNReal.ofReal (fineHitConstant d * (f.g.k₁:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) *
            ((a*l:ℕ):ℝ)^2) ≤
            ∫⁻ y, B.law (fineApproach B y F l a (fineFar d f.g.k₁ D) J) ∂volume := by
  have dp : 1 ≤ d := by omega
  have large : Tendsto (fun R : ℕ => (rScale d R : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun R : ℕ => Nat.le_ceil ((R:ℝ)^eta d))
    exact (tendsto_rpow_atTop (eta_pos dp)).comp tendsto_natCast_atTop_atTop
  filter_upwards [large.eventually_ge_atTop (d:ℝ),
    f.positive_trigger_spend (I:=I) (L:=L) dp cv] with R hr spend
  intro T i N c C P V tag w test F l hit Ω _ B D J a hD hJ ha
  have big : d ≤ l := by exact_mod_cast hr
  have lp : 0 < (rScale d R:ℝ) := Nat.cast_pos.mpr (dp.trans big)
  obtain ⟨S,sz,cov⟩ := f.fine_trigger_cover P V tag w lp kp (spend T i N c C P V (some tag))
  have cover : FineCoverAt F f.g.k₁ l := ⟨S,sz,fun j hj => (cov j hj).2⟩
  have sp : innerSeparated c R l f.g.k₁ F := f.trigger_inner_separated P V (some tag) w hit
  exact fine_integrated_hit_mass_at_far B hd cover sp kp big hD hJ ha

end OuterEntrance.Family
end ORRW.Theorem11.Coupling
