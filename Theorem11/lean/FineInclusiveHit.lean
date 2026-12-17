import FineEventAgreement
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Metric Filter

/-- Compare the two verified dimension-only constants. -/
theorem fineHitConstant_eq (d : ℕ) :
    fineHitConstant d = 7/4 * FineBridge.hitCoeff d := by
  unfold fineHitConstant FineBridge.hitCoeff
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Keep the larger first-hit constant even when the multiplier squared
equals twice the late cutoff. Skip the midpoint itself to obtain strict
lateness at each observation while retaining at least half the ticks. -/
theorem fine_integrated_hit_mass_inclusive (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a k R : ℕ} {H J : ℝ} {c : Cell d}
    (cover : FineCoverAt F m l) (sp : innerSeparated c R l k F)
    (kp : 1 ≤ k) (big : d ≤ l) (hH : 16 < H) (hJ : 20*(d:ℝ) ≤ J)
    (cut : 2*fineLateCut d m H ≤ a^2) :
    FineBridge.target d k l a (fineHitConstant d) ≤
      ∫⁻ y, B.law (fineApproach B y F l a H J) ∂volume := by
  rcases cut.eq_or_lt with mid | lt
  · have lr : (3:ℝ) ≤ l := by exact_mod_cast (show 3 ≤ l by omega)
    let ρ := (l:ℝ)/3
    have rp : 0 < ρ := by unfold ρ; linarith
    obtain ⟨T,_,sz,_,sep,sub⟩ := coarse_disjoint_targets sp kp (by omega)
    obtain ⟨E,et,card⟩ := Finset.exists_subset_card_eq sz
    let S := FineBridge.targets E ρ
    let W := Finset.Ico (fineLateCut d m H*l^2+1) ((a*l)^2+1)
    have eql : 2*(fineLateCut d m H*l^2) = (a*l)^2 := by rw [← mul_assoc,mid,mul_pow]
    have len : 2*W.card = (a*l)^2 := by simp only [W,Nat.card_Ico]; omega
    have hi : ∀ i ∈ W, i ≤ (a*l)^2 := fun _ h => Nat.le_of_lt_succ (Finset.mem_Ico.mp h).2
    have low : ENNReal.ofReal (7/16 * ((a*l:ℕ):ℝ)^2) * volume S ≤
        ∫⁻ y, ∑ n ∈ W, B.law (FineBridge.visit B y F S l a H J n) ∂volume := by
      have ms : MeasurableSet S := FineBridge.targets_meas _ _
      have len' : 2*(W.card:ℝ) = ((a*l:ℕ):ℝ)^2 := by exact_mod_cast len
      rw [show 7/16 * ((a*l:ℕ):ℝ)^2 = W.card * (7/8:ℝ) by linarith only [len'],
        ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc,
        ← nsmul_eq_mul,← Finset.sum_const,lintegral_finset_sum _
          (fun n _ => FineBridge.visit_meas B F ms l a H J n)]
      exact Finset.sum_le_sum fun n hn =>
        fine_integrated_visit B hd cover big (by linarith : 0 ≤ H) hJ
          (Finset.mem_Ico.mp hn).1 (hi n hn) ms
    have pay := low.trans (lintegral_mono fun y =>
      FineBridge.visit_price B hd y F l a H J (E:=E) (by omega) rp
        (fun x hx => sub x (et hx)) W hi)
    have finite := fineApproach_mass_finite B cover a H J
    have vol : volume S = ENNReal.ofReal ((E.card:ℝ)*(ρ^d*cellUnitVol d)) :=
      FineBridge.targets_volume E rp.le fun x hx y hy => sep x (et hx) y (et hy)
    rw [vol,← ENNReal.ofReal_mul (by positivity),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      card] at pay
    have real := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite) pay
    have cv := cellUnitVol_pos d
    rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by unfold FineBridge.price; positivity)] at real
    exact ENNReal.ofReal_le_of_le_toReal
      (fine_hit_ratio hd lr (by exact_mod_cast kp) ENNReal.toReal_nonneg real)
  · exact fine_integrated_hit_mass_of_cut B hd cover sp kp big hH hJ lt
end ORRW.Theorem11.Coupling
