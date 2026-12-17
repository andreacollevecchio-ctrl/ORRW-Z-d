import BrownianBallVolume
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
/-- The price of a single 26ℓ-ball, with the volume of the unit ball
absorbed in the dimension constant. -/
noncomputable def coarseBallCost (d : ℕ) : ℝ :=
  4 * (2 * (26 + 3 * (d:ℝ)))^d * cellUnitVol d

theorem coarseBallCost_pos (d : ℕ) : 0 < coarseBallCost d := by
  have := cellUnitVol_pos d
  unfold coarseBallCost
  positivity

theorem coarse_grid_count {h R l : ℕ} (time : h ≤ R^2) (lr : l ≤ R) :
    ((h/l^2+1:ℕ):ℝ) * (l:ℝ)^2 ≤ 2*(R:ℝ)^2 := by
  have h1 := Nat.div_mul_le_self h (l^2)
  have h2 := Nat.pow_le_pow_left lr 2
  have : (h/l^2 + 1) * l^2 ≤ 2*R^2 := by rw [Nat.add_mul,one_mul]; omega
  exact_mod_cast this

theorem coarse_loss_arith {R l h : ℕ} (hd : 2 ≤ d) (time : h ≤ R^2)
    (lr : l ≤ R) :
    2 * ((h/l^2+1:ℕ):ℝ) * ((2 * ((26 + 3*(d:ℝ))*l))^d * cellUnitVol d) ≤
      coarseBallCost d * (l:ℝ)^(d-2) * (R:ℝ)^2 := by
  have v := cellUnitVol_pos d
  have eq : (l:ℝ)^d = (l:ℝ)^2 * (l:ℝ)^(d-2) := by rw [← pow_add,Nat.add_sub_of_le hd]
  have r := coarse_grid_count time lr
  calc
    _ = (((h/l^2+1:ℕ):ℝ) * (l:ℝ)^2) *
        (2 * (2 * (26 + 3*(d:ℝ)))^d * (l:ℝ)^(d-2) * cellUnitVol d) := by
          rw [← mul_assoc (2:ℝ) (26 + 3*(d:ℝ)),mul_pow _ (l:ℝ),eq]
          ring
    _ ≤ (2*(R:ℝ)^2) * (2 * (2 * (26 + 3*(d:ℝ)))^d * (l:ℝ)^(d-2) * cellUnitVol d) :=
        mul_le_mul_of_nonneg_right r (by positivity)
    _ = _ := by unfold coarseBallCost; ring

/-- Integrated cost of ever visiting a ball, over all initial positions.
The bound is uniform over all rates and includes the endpoints 0 and h. -/
theorem coarse_ball_visit_loss {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (hd : 2 ≤ d) (x : Cell d) {R l h : ℕ} (time : h ≤ R^2) (lp : 1 ≤ l) (lr : l ≤ R) :
    (∫⁻ y, B.law (ballVisitBy B y x (26*l) h) ∂volume) ≤
      ENNReal.ofReal (coarseBallCost d * (l:ℝ)^(d-2) * (R:ℝ)^2) := by
  let b : ℝ := (26 + 3*(d:ℝ))*l
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have pl : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have bp : 0 < b := by unfold b; positivity
  have bl : 26*(l:ℝ) ≤ b := mul_le_mul_of_nonneg_right (by linarith) pl.le
  have fit : ((l^2:ℕ):ℝ) ≤ b^2 / (9*(d:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity),Nat.cast_pow]
    calc
      _ = (3*(d:ℝ)*l)^2 := by ring
      _ ≤ b^2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) pl.le) _
  refine le_trans ?_ ((integrated_ball_visit B (by omega) x h (l^2)
    (by exact one_le_pow₀ lp) bp fit).trans ?_)
  · refine lintegral_mono fun y => measure_mono ?_
    rintro z ⟨i,hi,hit⟩
    exact ⟨i,hi,hit.trans bl⟩
  · rw [cell_closedBall_volume _ (show 0 ≤ 2*b by positivity)]
    have cost := ENNReal.ofReal_le_ofReal (coarse_loss_arith hd time lr)
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_natCast] at cost
    simpa only [b,ENNReal.ofReal_ofNat] using cost
end ORRW.Theorem11.Coupling
