import FineInclusiveHit
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Metric Filter

open FineBridge

/-- Any fixed positive loss is sufficient. The lower cutoff for l is
uniform in the duration, the flag geometry and the comparison law. -/
theorem fine_buffer_from_hit (hd : 4 ≤ d) {p κ : ℝ} (hp : 0 < p) (loss : p < κ) (m : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ (a k : ℕ), 1 ≤ k →
      ∀ (V : Finset (Cell d)) (F : Finset V), FineCoverAt F m l →
      ∀ H J : ℝ, 16 < H →
      ∀ (Ω : Type) [MeasurableSpace Ω] (B : OccupationBrownian d Ω),
      target d k l a κ ≤ (∫⁻ y, B.law (fineApproach B y F l a H J) ∂volume) →
      target d k l a (tubeP d 0 2*p) ≤
        ∫⁻ y, B.law (fineBuffered B F l a H J y) ∂volume := by
  have ep := sub_pos.mpr loss
  filter_upwards [unitCost_small (by omega : 1 ≤ d) m ep,
    eventually_ge_atTop (tubeR0 d 0 2),eventually_ge_atTop 1] with l cost big lp
  intro a k kp V F cover H J far Ω _ B hit
  have err := ENNReal.ofReal_le_ofReal (rejected_budget hd lp kp ep cost a)
  have pay := (hit.trans (landing_loss B (by omega) lp cover a far J)).trans
    (add_le_add le_rfl err)
  have eq : target d k l a p + target d k l a (κ-p) = target d k l a κ := by
    unfold target
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have keep := ENNReal.le_of_add_le_add_right (a:=target d k l a (κ-p))
    ENNReal.ofReal_ne_top (eq.le.trans pay)
  simp only [fineBuffered_eq_buffered,target_mul d k l a (tubeP_pos d 0 2).le]
  exact (mul_le_mul' le_rfl keep).trans (buffer_volume B (by omega) F big a H J)

/-- The probability bound in the exact event used by the strict
rounding proof, with the inclusive multiplier range of the controller. -/
theorem fine_integrated_buffered_mass (hd : 4 ≤ d) {p : ℝ}
    (hp : 0 < p) (small : p < fineHitConstant d) (m : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ (a k R : ℕ) (c : Cell d), 1 ≤ k →
      ∀ (V : Finset (Cell d)) (F : Finset V), FineCoverAt F m l → innerSeparated c R l k F →
      ∀ H J : ℝ, 16 < H → 20*(d:ℝ) ≤ J → 2*fineLateCut d m H ≤ a^2 →
      ∀ (Ω : Type) [MeasurableSpace Ω] (B : OccupationBrownian d Ω),
        target d k l a (tubeP d 0 2*p) ≤
          ∫⁻ y, B.law (fineBuffered B F l a H J y) ∂volume := by
  filter_upwards [fine_buffer_from_hit hd hp small m,eventually_ge_atTop d] with l stage big
  intro a k R c kp V F cover sp H J far hj ha Ω _ B
  exact stage a k kp V F cover H J far Ω B
    (fine_integrated_hit_mass_inclusive B hd cover sp kp big far hj ha)

/-- Both rounding conventions accept one and the same mass certificate.
Keeping on-grid hits at the hit tick preserves the whole coefficient. -/
theorem fine_grid_both_roundings (B : OccupationBrownian d Ξ) (hd : 2 ≤ d)
    (F : Finset U) {l a k : ℕ} (lp : 1 ≤ l) (ap : 1 ≤ a) {H J κ : ℝ}
    (hj : 0 ≤ J) (hk : 0 ≤ κ)
    (mass : target d k l a κ ≤ ∫⁻ y, B.law (fineBuffered B F l a H J y) ∂volume) :
    FineGridMass B F l a k H J (κ/2) ∧ FineGridMass B F l a k H J κ := by
  refine ⟨fine_grid_mass_of_buffered_mass B hd F lp ap hj mass,?_⟩
  simp only [fineBuffered_eq_buffered] at mass
  exact grid_of_buffered hd B F lp ap hk mass

/-- A concrete choice retaining three times the earlier grid coefficient. -/
noncomputable def fineRetained (d : ℕ) : ℝ := 3/2 * hitCoeff d

theorem fineRetained_spec (d : ℕ) :
    0 < fineRetained d ∧ fineRetained d < fineHitConstant d ∧
    tubeP d 0 2 * fineRetained d = 3 * (tubeP d 0 2 * (hitCoeff d / 2)) := by
  have pos := hitCoeff_pos d
  unfold fineRetained
  rw [fineHitConstant_eq]
  exact ⟨by positivity,by linarith only [pos],by ring⟩
end ORRW.Theorem11.Coupling
