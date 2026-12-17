import FineRoundedSlice
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

/-- Exactly a² slices cancel exactly the a² in the target. The result
does not use a radius or a bound on the number of flags. -/
theorem grid_of_buffered (hd : 2 ≤ d) (B : OccupationBrownian d Ξ)
    (F : Finset U) {l a k : ℕ} (lp : 1 ≤ l) (ap : 1 ≤ a) {H J p : ℝ}
    (hp : 0 ≤ p) (mass : target d k l a p ≤
      ∫⁻ y, B.law (buffered B y F l a H J) ∂volume) :
    FineGridMass B F l a k H J p := by
  obtain ⟨Z,q,sep,level,time,total⟩ := best_slices B F lp ap H J
  refine ⟨Z,fun z => q z*l^2,sep,level,fun z _ =>
    (rounded_time_le (time z)).trans (Nat.le_add_right _ _),?_⟩
  let w := fun z => slice B F l a H J z (q z)
  have finite (z) (_ : z ∈ Z) : w z ≠ ∞ := slice_finite B F l a H J z (q z)
  have cap : (↑(a^2:ℕ):ℝ≥0∞) * ∑ z ∈ Z, w z ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.mpr finite)
  have h := ENNReal.toReal_mono cap (mass.trans total)
  unfold target at h
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_sum finite] at h
  push_cast at h
  change p*(k:ℝ)^(1-2/(d:ℝ)) ≤ ∑ z ∈ Z, ((l:ℝ)^d)⁻¹ * (w z).toReal
  rw [← Finset.mul_sum,le_inv_mul_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (a:ℝ)^2)
  refine le_trans (le_of_eq ?_) h
  rw [show (l:ℝ)^d = (l:ℝ)^(d-2)*(l:ℝ)^2 by rw [← pow_add,Nat.sub_add_cancel hd]]
  ring

/-- Direct consumer for an unbuffered hitting theorem. -/
theorem grid_mass_of_hit (hd : 4 ≤ d) {p : ℝ} (pp : 0 < p) (m : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ (a k : ℕ), 1 ≤ a → 1 ≤ k →
      ∀ (U : Finset (Cell d)) (F : Finset U), FineCoverAt F m l →
      ∀ H J : ℝ, 16 < H →
      ∀ (Ω : Type) [MeasurableSpace Ω] (B : OccupationBrownian d Ω),
      target d k l a p ≤ (∫⁻ y, B.law (approach B y F l a H J) ∂volume) →
      FineGridMass B F l a k H J (tubeP d 0 2*(p/2)) := by
  filter_upwards [buffered_mass_of_hit hd pp m,eventually_ge_atTop 1] with l keep lp
  intro a k ap kp V F cover H J far Ω _ B hit
  exact grid_of_buffered (by omega) B F lp ap
    (mul_nonneg (tubeP_pos d 0 2).le (half_pos pp).le)
    (keep a k kp V F cover H J far Ω B hit)
end FineBridge
end ORRW.Theorem11.Coupling
