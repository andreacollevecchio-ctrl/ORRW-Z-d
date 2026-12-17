import FineReverseVolume
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

noncomputable def price (d e : ℕ) (ρ : ℝ) : ℝ :=
  2+(1+Real.exp (1/2)) * (e:ℝ)^(2/(d:ℝ)) * (ρ^2/0.9)

theorem visit_price (B : OccupationBrownian d Ξ) (hd : 4 ≤ d) (y : Cell d)
    (F : Finset U) (l a : ℕ) (H J : ℝ)
    {E : Finset (Cell d)} (ep : 1 ≤ E.card) {ρ : ℝ} (rp : 0 < ρ)
    (sub : ∀ x ∈ E, closedBall x ρ ⊆ flagNeighbourhood F (16*l))
    (W : Finset ℕ) (hw : ∀ i ∈ W, i ≤ (a*l)^2) :
    ∑ n ∈ W, B.law (visit B y F (targets E ρ) l a H J n) ≤
      ENNReal.ofReal (price d E.card ρ) * B.law (approach B y F l a H J) := by
  haveI := B.probability
  let D := closedBall y (J*(a*l:ℕ))
  let W' := Finset.range ((a*l)^2+1)
  by_cases far : ∀ u ∈ F, H*l ≤ dist y u.val
  · have e (n : ℕ) : visit B y F (targets E ρ) l a H J n =
        nearSet B y E ρ n ∩ stayInside B y D n := by
      ext b
      rw [visit_iff,and_iff_right far]
    have f : approach B y F l a H J =
        hitInside B y (flagNeighbourhood F (16*l)) D ((a*l)^2) := by
      ext b
      exact and_iff_right far
    have h : ∑ n ∈ W, B.law.real (nearSet B y E ρ n ∩ stayInside B y D n) ≤
        price d E.card ρ * B.law.real (hitInside B y (flagNeighbourhood F (16*l)) D ((a*l)^2)) := by
      have ss : W ⊆ W' := fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hw i hi))
      refine (Finset.sum_le_sum_of_subset_of_nonneg ss (fun _ _ _ => measureReal_nonneg)).trans ?_
      exact (first_hit_inside_mass B y (measurable_flagNeighbourhood _ _) measurableSet_closedBall
        E rp sub ((a*l)^2)).trans (mul_le_mul_of_nonneg_right
          (gb_sum_le hd (by exact_mod_cast ep) rp _) measureReal_nonneg)
    have z := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg),
      ENNReal.ofReal_mul (show 0 ≤ price d E.card ρ by unfold price; positivity)] at z
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at z
    simpa only [e,f] using z
  · have e (n : ℕ) : visit B y F (targets E ρ) l a H J n = ∅ := by
      ext b
      simp only [visit_iff,far,false_and]; rfl
    simp [e]

theorem integrated_ratio (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a : ℕ} (cover : FineCoverAt F m l) (big : d ≤ l)
    {H J : ℝ} (hh : 0 ≤ H) (hj : 20*(d:ℝ) ≤ J)
    (ha : 2*fineLateCut d m H ≤ a^2)
    {E : Finset (Cell d)} (ep : 1 ≤ E.card) {ρ : ℝ} (rp : 0 < ρ)
    (sep : ∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 2*ρ < dist x x')
    (sub : ∀ x ∈ E, closedBall x ρ ⊆ flagNeighbourhood F (16*l)) :
    ENNReal.ofReal ((((a*l:ℕ):ℝ)/2)^2 * (E.card * (cellUnitVol d * ρ^d))) ≤
      ENNReal.ofReal (price d E.card ρ) *
        ∫⁻ y, B.law (approach B y F l a H J) ∂volume := by
  let N := (a*l)^2
  let W := Finset.Ico (N/2+1) (N+1)
  let S := targets E ρ
  have hi (i) (h : i ∈ W) : i ≤ (a*l)^2 := Nat.le_of_lt_succ (Finset.mem_Ico.mp h).2
  have lo (i) (h : i ∈ W) : fineLateCut d m H*l^2 < i := by
    have t : 2*(fineLateCut d m H*l^2) ≤ N := by
      unfold N
      rw [mul_pow,← mul_assoc]
      exact Nat.mul_le_mul_right _ ha
    have g := (Finset.mem_Ico.mp h).1
    omega
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono (fun y => visit_price B hd y F l a H J ep rp sub W hi))
  rw [lintegral_finset_sum _ (fun i _ => visit_meas B F (targets_meas E ρ) l a H J i)]
  refine le_trans ?_ (Finset.sum_le_sum fun i h =>
    visit_volume B hd cover big hh hj (lo i h) (hi i h) (targets_meas E ρ))
  rw [Finset.sum_const,nsmul_eq_mul,targets_volume E rp.le sep,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7/8),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have sz : N ≤ 2*W.card := by simp only [W,Nat.card_Ico]; omega
  have sz' : ((a*l:ℕ):ℝ)^2 ≤ 2*(W.card:ℝ) := by exact_mod_cast sz
  have hV := cellUnitVol_pos d
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (cellUnitVol d),← mul_assoc (W.card:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
end FineBridge
end ORRW.Theorem11.Coupling
