import FineIntegratedOccupation

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
open Metric
variable {d : ℕ} {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- At a fixed starting point, compare the far-start occupation sum with the
confined first-hit probability. In the near-start case the entire sum is zero. -/
theorem fine_occupation_at_start (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    (y : Cell d) (F : Finset U) (l a : ℕ) (H J : ℝ) (E : Finset (Cell d))
    (ne : E.Nonempty) {ρ : ℝ} (rp : 0 < ρ)
    (sub : ∀ x ∈ E, closedBall x ρ ⊆ flagNeighbourhood F (16*l)) :
    (∑ n ∈ Finset.range ((a*l)^2+1), B.law
      {b | (fun i => y+B.path (i.val:ℝ) b) ∈ fineVisitGrid F l a n H J (fineTargets E ρ)}) ≤
      ENNReal.ofReal (2+(1+Real.exp (1/2))*(E.card:ℝ)^(2/(d:ℝ))*(ρ^2/0.9)) *
        B.law (fineApproach B y F l a H J) := by
  haveI := B.probability
  let N := (a*l)^2
  let D := closedBall y (J*(a*l:ℕ))
  let A := flagNeighbourhood F (16*l)
  let V := fun n => {b | (fun i => y+B.path (i.val:ℝ) b) ∈
    fineVisitGrid F l a n H J (fineTargets E ρ)}
  change (∑ n ∈ Finset.range (N+1), B.law (V n)) ≤ _
  by_cases far : ∀ u ∈ F, H*l ≤ dist y u.val
  · have eq (n) : V n = nearSet B y E ρ n ∩ stayInside B y D n := by
      ext b
      rw [show b ∈ V n ↔ _ from fineVisitGrid_forward B y F l a n H J _ b]
      rw [and_iff_right far]
      simp only [fineTargets,mem_iUnion,exists_prop,mem_closedBall,dist_eq_norm,
        mem_inter_iff,nearSet,mem_setOf_eq,D]
    have he : fineApproach B y F l a H J = hitInside B y A D N := by
      ext b
      exact ⟨fun h => h.2,fun h => ⟨far,h⟩⟩
    have one : 1 ≤ (E.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr ne : 1 ≤ E.card)
    have occ := first_hit_inside_mass B y (measurable_flagNeighbourhood F (16*l))
      (show MeasurableSet D from measurableSet_closedBall) E rp sub N
    have le := occ.trans (mul_le_mul_of_nonneg_right (gb_sum_le hd one rp N) measureReal_nonneg)
    have conv := ENNReal.ofReal_le_ofReal le
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg),
      ENNReal.ofReal_mul (by positivity)] at conv
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at conv
    simp only [eq,he]
    exact conv
  · have empty (n) : V n = ∅ := by
      ext b
      rw [show b ∈ V n ↔ _ from fineVisitGrid_forward B y F l a n H J _ b]
      simp only [far,false_and,mem_empty_iff_false]
    simp only [empty,measure_empty,Finset.sum_const_zero,zero_le]

/-- Compare the integrated lower and upper estimates. The occupation bound
includes its additive 2, hence also visits at time zero. -/
theorem fine_integrated_occupation_ratio (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a : ℕ} {H J : ℝ} (cover : FineCoverAt F m l) (big : d ≤ l)
    (hH : 0 ≤ H) (hJ : 20*(d:ℝ) ≤ J) (cut : 2*fineLateCut d m H < a^2)
    (E : Finset (Cell d)) (ne : E.Nonempty) {ρ : ℝ} (rp : 0 < ρ)
    (sep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → 2*ρ < dist x y)
    (sub : ∀ x ∈ E, closedBall x ρ ⊆ flagNeighbourhood F (16*l)) :
    (7/16 * ((a*l:ℕ):ℝ)^2) * ((E.card:ℝ) * (ρ^d * cellUnitVol d)) ≤
      (2+(1+Real.exp (1/2))*(E.card:ℝ)^(2/(d:ℝ))*(ρ^2/0.9)) *
        (∫⁻ y, B.law (fineApproach B y F l a H J) ∂volume).toReal := by
  have lower := fine_integrated_occupation B hd cover big hH hJ cut (measurable_fineTargets E ρ)
  have pay := lower.trans (lintegral_mono fun y =>
    fine_occupation_at_start B hd y F l a H J E ne rp sub)
  rw [fineTargets_volume E rp.le sep,← ENNReal.ofReal_mul (by positivity),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at pay
  have finite := fineApproach_mass_finite B cover a H J
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite) pay
  have cv := cellUnitVol_pos d
  rwa [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at real

end ORRW.Theorem11.Coupling
