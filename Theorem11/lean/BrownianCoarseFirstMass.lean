import BrownianFirstVolume
import BrownianFirstTangent
import BrownianCoarseController
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter

/-- The price for controlling integer overshoot can be absorbed uniformly
for every polynomially growing auxiliary radius. The mass constant does
not depend on the two positive tolerances. -/
theorem coarse_first_hit_mass (hd : 4 ≤ d) :
    ∃ C a : ℝ, 32 ≤ C ∧ 0 < a ∧ ∀ ε r : ℝ, 0 < ε → 0 < r →
      ∀ᶠ R : ℕ in atTop,
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ) (c : Cell d)
        (U : Finset (Cell d)) (F : Finset U) (l k m : ℕ), 3 ≤ l → 1 ≤ k →
        (R:ℝ)^r ≤ (l:ℝ) → C * Real.sqrt (m+1) * l ≤ R → innerSeparated c R l k F →
        ∀ S : Finset (Cell d), S.card ≤ m → coarseFlagCover c R l F S →
        ENNReal.ofReal (a * (k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) * (R:ℝ)^2) ≤
          ∫⁻ y, B.law (coarseFirstUnion B y c R l F ε) ∂volume := by
  obtain ⟨C,a,large,pa,law⟩ := coarse_protected_hit hd
  refine ⟨C,a/2,large,half_pos pa,?_⟩
  intro ε r ep rp
  filter_upwards [law,grid_jump_budget (by omega : 1 ≤ d) ep rp (half_pos pa),
    eventually_ge_atTop 1] with R low tail big
  intro Ω _ B c U F l k m ll kk grow ratio sep S card cover
  exact coarseFirst_mass_transfer B c F hd pa big (by omega) kk
    (low Ω B c U F l k m ll kk ratio sep S card cover) (tail l grow Ω B)

open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
namespace OuterEntrance.Family
variable {I L : Type*}

theorem trigger_radius_growth (f : Family d) (hd : 1 ≤ d) (cv : 0 < f.Cv) :
    ∀ᶠ R : ℕ in atTop, ∀ a : Option f.g.Tag, (R:ℝ)^(eta d) ≤ (f.scale R a:ℝ) := by
  filter_upwards [f.weight_scales hd cv] with R size
  intro a
  have ep := zero_lt_one.trans size.1
  have lp := zero_lt_one.trans_le (size.2.2 a).1
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos ep (eta d)) lp).mp
  rw [Real.log_rpow ep]
  exact (size.2.2 a).2.1

/-- First-hit mass for the real coarse trigger. Neither a separate
cover nor a separate separation hypothesis is needed. -/
theorem coarse_trigger_first_mass (hd : 4 ≤ d) :
    ∃ (K : ℕ) (a : ℝ), 1 ≤ K ∧ 0 < a ∧
      ∀ f : Family d, 0 < f.Cv → K ≤ f.g.k₀ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ R : ℕ in atTop,
      ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
        (P : CoverPolicy T i R N c C) (U : Finset (Cell d))
        (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
        let D := f.test P U none
        let F := D.finalFlags (fun j : U => j.val) w
        let l := R/f.g.Q
        D.hit (fun j : U => j.val) w →
        ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ),
          ENNReal.ofReal (a * (f.g.k₀:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) * (R:ℝ)^2) ≤
            ∫⁻ y, B.law (coarseFirstUnion B y c R l F ε) ∂volume := by
  obtain ⟨K,a,hk,pa,law⟩ := coarse_trigger_mass (I:=I) (L:=L) hd
  refine ⟨K,a/2,hk,half_pos pa,?_⟩
  intro f cv large ε ep
  have dp : 1 ≤ d := by omega
  filter_upwards [law f cv large, f.trigger_radius_growth dp cv,
    grid_jump_budget dp ep (eta_pos dp) (half_pos pa), eventually_ge_atTop 1] with R low grow tail big
  intro T i N c V P U w D F l hit Ω _ B
  have eg : (R:ℝ)^(eta d) ≤ (l:ℝ) := grow none
  have ll : 1 ≤ l := by exact_mod_cast (Real.one_le_rpow
    (by exact_mod_cast big : (1:ℝ) ≤ R) (eta_pos dp).le).trans eg
  exact coarseFirst_mass_transfer B c F hd pa big ll (hk.trans large)
    (low T i N c V P U w hit Ω B) (tail l eg Ω B)
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
