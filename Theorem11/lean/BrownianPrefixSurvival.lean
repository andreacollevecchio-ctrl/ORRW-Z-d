import BrownianPrefixPrice
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
/-- Fixed before the number of covering balls, the radius and the law. -/
noncomputable def coarseSurvivalRatio (d : ℕ) : ℝ :=
  max 32 (Real.sqrt (coarseBallCost d / (coarseStartMass d / 2)))

theorem coarseSurvivalRatio_ge (d : ℕ) : 32 ≤ coarseSurvivalRatio d := le_max_left _ _

theorem coarse_ratio_fit {C l R : ℝ} {m : ℕ} (hc : 32 ≤ C) (hl : 0 ≤ l)
    (ratio : C * Real.sqrt (m+1) * l ≤ R) :
    32*l ≤ R ∧ C*l ≤ R := by
  have hp : 0 ≤ C := by linarith
  have one : 1 ≤ Real.sqrt (m+1) := Real.one_le_sqrt.mpr (by simp)
  have e := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp one) hl).trans ratio
  exact ⟨(mul_le_mul_of_nonneg_right hc hl).trans e,e⟩

/-- At d = 4 the factor (l/R)^(d-4) is exactly one. -/
theorem coarse_price_absorbed (hd : 4 ≤ d) {R l n m : ℕ} (nm : n ≤ m)
    (ratio : coarseSurvivalRatio d * Real.sqrt (m+1) * l ≤ R) :
    n * (coarseBallCost d * (l:ℝ)^(d-2) * (R:ℝ)^2) ≤
      coarseStartMass d / 2 * (R:ℝ)^d := by
  let a := coarseStartMass d / 2
  let b := coarseBallCost d
  have ap : 0 < a := half_pos (coarseStartMass_pos d)
  have bp : 0 < b := coarseBallCost_pos d
  have nl : (n:ℝ) ≤ m+1 := le_trans (by exact_mod_cast nm : (n:ℝ) ≤ m) (by linarith)
  have fit := (coarse_ratio_fit (coarseSurvivalRatio_ge d) (Nat.cast_nonneg l) ratio).1
  have lr : (l:ℝ) ≤ R := by linarith
  have e : Real.sqrt (b/a) * Real.sqrt (m+1) * l ≤ R :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 32 (Real.sqrt (b/a))) (Real.sqrt_nonneg _))
        (Nat.cast_nonneg _)).trans ratio
  have q := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at q
  have small : (n:ℝ) * b * (l:ℝ)^2 ≤ a*(R:ℝ)^2 := by
    calc
      _ ≤ ((m:ℝ)+1)*b*(l:ℝ)^2 := by gcongr
      _ = a * (b/a * ((m:ℝ)+1) * (l:ℝ)^2) := by field_simp; exact Or.inl (mul_comm _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left q ap.le
  have p : (l:ℝ)^(d-2) = (l:ℝ)^2 * (l:ℝ)^(d-4) := by rw [← pow_add,show 2+(d-4)=d-2 by omega]
  have r : (R:ℝ)^d = (R:ℝ)^2 * (R:ℝ)^(d-4) * (R:ℝ)^2 := by
    rw [← pow_add,← pow_add,show 2+(d-4)+2=d by omega]
  calc
    _ = (n*b*(l:ℝ)^2) * (l:ℝ)^(d-4) * (R:ℝ)^2 := by rw [p]; unfold b; ring
    _ ≤ (a*(R:ℝ)^2) * (R:ℝ)^(d-4) * (R:ℝ)^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul small
        (pow_le_pow_left₀ (by positivity) lr _) (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [r]; unfold a; ring

/-- Coarse initial survival with strictly positive integrated mass, including
the last prefix tick. This works at any shorter deterministic horizon too. -/
theorem coarse_prefix_survival {Ξ : Type} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) {c : Cell d} {R l h m : ℕ} {U : Finset (Cell d)}
    {F : Finset U} {S : Finset (Cell d)}
    (cover : coarseFlagCover c R l F S) (size : S.card ≤ m)
    (big : tubeR0 d 0 2 ≤ R) (lp : 1 ≤ l)
    (ratio : coarseSurvivalRatio d * Real.sqrt (m+1) * l ≤ R) (time : h ≤ R^2) :
    ENNReal.ofReal (coarseStartMass d / 2 * (R:ℝ)^d) ≤
      ∫⁻ y, B.law (gridFrom B y 0 h ⁻¹' coarsePrefix c R l F h) ∂volume := by
  have fit := (coarse_ratio_fit (coarseSurvivalRatio_ge d) (Nat.cast_nonneg l) ratio).1
  have price := coarse_prefix_price B (by omega) cover big lp fit time
  have cost := ENNReal.ofReal_le_ofReal (coarse_price_absorbed hd size ratio)
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal
    (coarseStartMass d / 2 * (R:ℝ)^d)) ENNReal.ofReal_ne_top
  have pos := coarseStartMass_pos d
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),show
    coarseStartMass d / 2 * (R:ℝ)^d + coarseStartMass d / 2 * (R:ℝ)^d =
      coarseStartMass d * (R:ℝ)^d by ring]
  exact price.trans (add_le_add le_rfl cost)
end ORRW.Theorem11.Coupling
