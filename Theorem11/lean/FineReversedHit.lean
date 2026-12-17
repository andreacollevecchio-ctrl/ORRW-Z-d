import FineVisitRatio
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

/-- A dimension-only coefficient, prior to buffering. -/
noncomputable def hitCoeff (d : ℕ) : ℝ :=
  cellUnitVol d / (4*(2+(1+Real.exp (1/2))/0.9)*3^(d-2))

theorem hitCoeff_pos (d : ℕ) : 0 < hitCoeff d := by
  have h := cellUnitVol_pos d
  unfold hitCoeff
  positivity

theorem ratio_to_hit (hd : 4 ≤ d) {k e l a : ℕ} (kp : 1 ≤ k)
    (ke : k ≤ e) (lp : 3 ≤ l) {P : ℝ≥0∞}
    (h : ENNReal.ofReal ((((a*l:ℕ):ℝ)/2)^2 * (e * (cellUnitVol d * ((l:ℝ)/3)^d))) ≤
      ENNReal.ofReal (price d e ((l:ℝ)/3)) * P) :
    target d k l a (hitCoeff d) ≤ P := by
  by_cases fin : P = ∞
  · exact fin.symm ▸ le_top
  have hV := cellUnitVol_pos d
  have z := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) h
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by unfold price; positivity)] at z
  have hl : 1 ≤ (l:ℝ)/3 := by linarith [(show (3:ℝ) ≤ l by exact_mod_cast lp)]
  have ep : (1:ℝ) ≤ e := by exact_mod_cast kp.trans ke
  have r := coarse_ratio hd (R:=1) (η:=((a*l:ℕ):ℝ)/2) (c₀:=cellUnitVol d)
    ep one_pos hl ENNReal.toReal_nonneg (p:=P.toReal) (by simpa only [div_one,mul_one] using z)
  simp only [div_one,div_pow] at r
  have power : (k:ℝ)^(1-2/(d:ℝ)) ≤ (e:ℝ)^(1-2/(d:ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast ke)
      (sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr (by
        linarith [(show (4:ℝ) ≤ d by exact_mod_cast hd)])))
  unfold target
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_toReal_le
  refine le_trans ?_ r
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left power (hitCoeff_pos d).le) (by positivity)) (by positivity)) ?_
  unfold hitCoeff
  exact le_of_eq (by field_simp; ring)

/-- Unbuffered integrated first-hit estimate for the actual fine cover.
The multiplier a sets the Brownian time scale. -/
theorem integrated_hit_mass (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a k R : ℕ} {c : Cell d}
    (cover : FineCoverAt F m l) (sp : innerSeparated c R l k F)
    (kp : 1 ≤ k) (big : d ≤ l)
    {H J : ℝ} (hh : 0 ≤ H) (hj : 20*(d:ℝ) ≤ J)
    (ha : 2*fineLateCut d m H ≤ a^2) :
    target d k l a (hitCoeff d) ≤ ∫⁻ y, B.law (approach B y F l a H J) ∂volume := by
  obtain ⟨E,_,ke,_,sep,sub⟩ := coarse_disjoint_targets sp kp (by omega)
  have lp : 0 < l := by omega
  exact ratio_to_hit hd kp ke (by omega)
    (integrated_ratio B hd cover big hh hj ha (kp.trans ke) (by positivity) sep sub)

theorem fine_grid_mass (hd : 4 ≤ d) (m : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ (a k R : ℕ) (c : Cell d), 1 ≤ k →
      ∀ (U : Finset (Cell d)) (F : Finset U), FineCoverAt F m l → innerSeparated c R l k F →
      ∀ H J : ℝ, 16 < H → 20*(d:ℝ) ≤ J → 2*fineLateCut d m H ≤ a^2 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (B : OccupationBrownian d Ω),
      FineGridMass B F l a k H J (tubeP d 0 2*(hitCoeff d/2)) := by
  filter_upwards [grid_mass_of_hit hd (hitCoeff_pos d) m,eventually_ge_atTop d] with l go big
  intro a k R c kp V F cover sp H J far hj ha Ω _ B
  have ap : 1 ≤ a := by
    by_contra! h
    rw [show a = 0 by omega] at ha
    have h₀ := (fineLateCut_spec d m H).1
    norm_num at ha
    omega
  exact go a k ap kp V F cover H J far Ω B
    (integrated_hit_mass B hd cover sp kp big (by linarith) hj ha)
end FineBridge
end ORRW.Theorem11.Coupling
