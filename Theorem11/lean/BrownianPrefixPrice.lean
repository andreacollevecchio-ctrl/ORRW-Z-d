import BrownianProtectedGrid
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
noncomputable def coarseStartMass (d : ℕ) : ℝ :=
  tubeP d 0 2 * (0.4:ℝ)^d * cellUnitVol d

theorem coarseStartMass_pos (d : ℕ) : 0 < coarseStartMass d := by
  have := cellUnitVol_pos d
  have := tubeP_pos d 0 2
  unfold coarseStartMass
  positivity

variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- Price the forbidden visits on the same initial segment that supplies
the terminal position for the subsequent hit. -/
theorem coarse_prefix_price (B : OccupationBrownian d Ξ) (hd : 2 ≤ d)
    {c : Cell d} {R l h : ℕ} {F : Finset U} {S : Finset (Cell d)}
    (cover : coarseFlagCover c R l F S) (big : tubeR0 d 0 2 ≤ R)
    (lp : 1 ≤ l) (fit : 32*(l:ℝ) ≤ R) (time : h ≤ R^2) :
    ENNReal.ofReal (coarseStartMass d * (R:ℝ)^d) ≤
      (∫⁻ y, B.law (gridFrom B y 0 h ⁻¹' coarsePrefix c R l F h) ∂volume) +
      ENNReal.ofReal (S.card * (coarseBallCost d * (l:ℝ)^(d-2) * (R:ℝ)^2)) := by
  haveI := B.probability
  let D := Metric.closedBall c (0.4*R)
  let g := fun y => B.law (gridFrom B y 0 h ⁻¹' coarsePrefix c R l F h)
  let v := fun x y => B.law (ballVisitBy B y x (26*l) h)
  have rp : 0 < (R:ℝ) := by
    exact_mod_cast (show 0 < R from (tubeR0_ge_one d 0 (by norm_num : (0:ℝ)<2)).trans big)
  have lr : l ≤ R := by
    exact_mod_cast (show (l:ℝ) ≤ R by linarith)
  have mv (x) (_ : x ∈ S) : Measurable (v x) := measurable_ballVisitBy_mass B x _ _
  have price (y : Cell d) :
      D.indicator (fun _ => ENNReal.ofReal (tubeP d 0 2)) y ≤ g y + ∑ x ∈ S, v x y := by
    by_cases sy : y ∈ D
    · rw [Set.indicator_of_mem sy]
      have p := ENNReal.ofReal_le_ofReal
        (tubeMass_uniform (by omega : 1 ≤ d) (by norm_num) B big 0 (by simp))
      rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at p
      refine (p.trans (measure_mono (coarsePrefix_or_visit B cover rp fit time sy))).trans ?_
      exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    · rw [Set.indicator_of_not_mem sy]
      exact zero_le _
  have vbound : (∫⁻ y, ∑ x ∈ S, v x y ∂volume) ≤
      ENNReal.ofReal (S.card * (coarseBallCost d * (l:ℝ)^(d-2) * (R:ℝ)^2)) := by
    rw [lintegral_finset_sum S mv]
    refine (Finset.sum_le_sum (s:=S) (fun x _ =>
      coarse_ball_visit_loss B hd x time lp lr)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg S.card), ENNReal.ofReal_natCast]
  have iv : Measurable (fun y => ∑ x ∈ S, v x y) := Finset.measurable_sum _ mv
  calc
    _ = ∫⁻ y, D.indicator (fun _ => ENNReal.ofReal (tubeP d 0 2)) y ∂volume := by
      rw [lintegral_indicator_const (show MeasurableSet D from measurableSet_closedBall),
        cell_closedBall_volume _ (by positivity : 0 ≤ 0.4*(R:ℝ)),
        ← ENNReal.ofReal_mul (tubeP_pos d 0 2).le]
      unfold coarseStartMass
      rw [mul_pow]
      congr 1
      ring
    _ ≤ ∫⁻ y, (g y + ∑ x ∈ S, v x y) ∂volume := lintegral_mono price
    _ ≤ _ := by rw [lintegral_add_right _ iv]; exact add_le_add le_rfl vbound
end ORRW.Theorem11.Coupling
