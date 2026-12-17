import BrownianCoarseApproach
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
/-- Uniform integrated mass in the first case of Lemma flux. The
dimension constants precede all radii, flag sets, covers and motions. -/
def CoarseApproachLower (d : ℕ) (C a : ℝ) (R : ℕ) : Prop :=
  ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ) (c : Cell d)
    (U : Finset (Cell d)) (F : Finset U) (l k m : ℕ), 3 ≤ l → 1 ≤ k →
    C * Real.sqrt (m+1) * l ≤ R → innerSeparated c R l k F →
    ∀ S : Finset (Cell d), S.card ≤ m → coarseFlagCover c R l F S →
    ENNReal.ofReal (a * (k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) * (R:ℝ)^2) ≤
      ∫⁻ y, B.law (coarseApproach B y c R l F) ∂volume

theorem coarse_protected_hit (hd : 4 ≤ d) :
    ∃ C a : ℝ, 32 ≤ C ∧ 0 < a ∧ ∀ᶠ R : ℕ in atTop, CoarseApproachLower d C a R := by
  obtain ⟨η,b,ep,bp,hit⟩ := coarse_integrated_hit hd
  let C := max (coarseSurvivalRatio d) (1/η)
  let p := coarseStartMass d / 2
  have pp : 0 < p := half_pos (coarseStartMass_pos d)
  have large : 32 ≤ C := (coarseSurvivalRatio_ge d).trans (le_max_left _ _)
  refine ⟨C,b*p/3^(d-2),large,by positivity,?_⟩
  filter_upwards [hit,eventually_ge_atTop (tubeR0 d 0 2)] with R mass big
  intro Ω _ B c U F l k m lp kp ratio sp S size cover
  have pl : (3:ℝ) ≤ l := by exact_mod_cast lp
  have rp : 0 < (R:ℝ) := by
    exact_mod_cast (show 0 < R from (tubeR0_ge_one d 0 (by norm_num : (0:ℝ)<2)).trans big)
  have kf : (1:ℝ) ≤ k := by exact_mod_cast kp
  have r₁ : coarseSurvivalRatio d * Real.sqrt (m+1) * l ≤ R :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)).trans ratio
  have r₂ : 1/η * (l:ℝ) ≤ R :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans
      (coarse_ratio_fit large (Nat.cast_nonneg _) ratio).2
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ ep] at r₂
  have small : (l:ℝ)/3 ≤ η*R := by linarith only [pl,r₂]
  obtain ⟨E,ne,sz,loc,sep,sub⟩ := coarse_disjoint_targets sp kp lp
  have h := mass Ω B c _ (measurable_flagNeighbourhood F (16*l)) E ne loc
    ((l:ℝ)/3) (by linarith) small sep sub (coarseHold R) (coarsePrefix c R l F (coarseHold R))
    (measurable_coarsePrefix ..) coarsePrefix_endpoint
  have pre := coarse_prefix_survival B hd cover size big (by omega) r₁ (coarseHold_bounds R).2.1
  have dp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have exponent : 0 ≤ 1-2/(d:ℝ) := by
    rw [sub_nonneg, div_le_iff₀ (by linarith : 0 < (d:ℝ))]
    linarith
  have cardle := Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast sz :
    (k:ℝ) ≤ E.card) exponent
  rw [← coarse_hit_product (by omega : 2 ≤ d) rp, ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ h
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cardle bp.le) (by positivity))) pre
end ORRW.Theorem11.Coupling
