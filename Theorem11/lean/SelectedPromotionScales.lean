import SelectedParentInputs

open Filter
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.Theorem11.Occupation ORRW.ParentWindowTiling
namespace OuterEntrance

/-- The promotion scale threshold precedes the annulus, the choice of the
flag set, the policy horizon and the value of the reinforcement parameter. -/
theorem promotionFit_eventually {d : ℕ} (hd : 2 ≤ d) (e : Cell d ≃L[ℝ] Cell d)
    (Hmax : ℕ) (J Lmax : ℝ) (hJ : 0 ≤ J) :
    ∀ᶠ R : ℕ in atTop, ∀ F : FineData d, F.sc.R = R → F.sc.r = rScale d R →
      1.18 ≤ F.sc.t → F.sc.ξ < 0.1 → 1.01 ≤ F.sc.t-2*F.sc.ξ →
      1 ≤ F.sc.L → F.sc.L ≤ Lmax → 0 ≤ F.sc.Clog →
      3*(1+F.sc.D^2/(1/100:ℝ)^2)*F.sc.Clog+3 < F.K →
      PromotionFit F e Hmax J := by
  have hd1 : 1 ≤ d := by omega
  have large : Tendsto (fun R : ℕ => (rScale d R : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun R : ℕ => Nat.le_ceil ((R:ℝ)^eta d))
    exact (tendsto_rpow_atTop (eta_pos hd1)).comp tendsto_natCast_atTop_atTop
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.96)).comp large
  have base := (tendsto_rpow_atTop (eta_pos hd1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Rs,rs,smaller⟩ := rScale_between hd1 1
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop Rs, logs.eventually_ge_atTop 1,
    large.eventually_ge_atTop (2*(1+J+Lmax)),
    large.eventually_ge_atTop (4*((Hmax:ℝ)*packingFactor e)*(2*Lmax)^d),
    grow.eventually_ge_atTop (2*(1+J)), base.eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (hr_disp_eventually hd1 J)]
    with R hRs logR big cnt g b disp
  intro F radius fine ht hx tr hL hLm hc hk
  have hr := smaller R hRs
  have hR : (1:ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have one := one_le_rScale hd1 hR.le
  have rp : (0:ℝ) < rScale d R := by linarith
  change 2*(1+J) ≤ (rScale d R:ℝ)^(0.96:ℝ) at g
  change 2 ≤ (R:ℝ)^eta d at b
  change 4*((Hmax:ℝ)*packingFactor e)*(2*Lmax)^d ≤ (rScale d R:ℝ) at cnt
  have s : (1+J)*(hScale (rScale d R):ℝ) ≤ (rScale d R:ℝ) := by
    calc
      _ ≤ (1+J)*(2*(rScale d R:ℝ)^(0.04:ℝ)) :=
        mul_le_mul_of_nonneg_left (ceil_rpow_le one (by norm_num)) (by positivity)
      _ = 2*(1+J)*(rScale d R:ℝ)^(0.04:ℝ) := by ring
      _ ≤ (rScale d R:ℝ)^(0.96:ℝ)*(rScale d R:ℝ)^(0.04:ℝ) :=
        mul_le_mul_of_nonneg_right g (by positivity)
      _ = _ := by rw [← Real.rpow_add rp]; norm_num
  refine ⟨hd, by rwa [radius], by rw [fine,radius], ?_, ?_, ht,hx,tr,?_,?_,hL,hc,
    ?_,?_,?_,by rw [radius]; exact logR,hk⟩
  · rw [fine,radius]
    exact_mod_cast hr.2.le
  · rw [fine]
    exact Nat.cast_le (α:=ℝ) |>.mp (by nlinarith [Nat.cast_nonneg (α:=ℝ) (hScale (rScale d R))])
  · rw [fine,radius]
    exact disp
  · rw [fine]
    linarith [Nat.cast_nonneg (α:=ℝ) (hScale (rScale d R))]
  · rw [fine]
    exact le_trans (by linarith : 2*(1+J+F.sc.L) ≤ 2*(1+J+Lmax)) big
  · rw [fine]
    apply le_trans _ (cnt.trans (show (rScale d R:ℝ) ≤ (rScale d R:ℝ)^d by
      simpa only [pow_one] using pow_le_pow_right₀ one hd1))
    apply mul_le_mul_of_nonneg_left _ (by unfold packingFactor; positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · rw [fine,radius]
    have up : (rScale d R:ℝ) ≤ (R:ℝ)^(2*eta d) := by
      rw [two_mul,Real.rpow_add (by linarith : (0:ℝ)<R)]
      exact (rScale_le hd1 hR.le).trans (mul_le_mul_of_nonneg_right b (by positivity))
    have hl := Real.log_le_log rp up
    rwa [Real.log_rpow (by linarith : (0:ℝ)<R)] at hl

end OuterEntrance
end ORRW.Theorem11.Coupling
