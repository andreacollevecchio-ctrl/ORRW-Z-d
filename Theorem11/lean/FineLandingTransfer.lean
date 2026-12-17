import FineLandingBuffer
import FineLandingBudget
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

/-- The target mass at horizon (a*l)², with coefficient p. -/
noncomputable def target (d k l a : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (p*(k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) * ((a*l:ℕ):ℝ)^2)

theorem landed_mass (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l k a : ℕ} (cover : FineCoverAt F m l) (lp : 1 ≤ l)
    (kp : 1 ≤ k) {H J p : ℝ} (far : 16 < H) (pp : 0 < p)
    (cost : unitCost d m l ≤ p/2)
    (hit : target d k l a p ≤ ∫⁻ y, B.law (approach B y F l a H J) ∂volume) :
    target d k l a (p/2) ≤ ∫⁻ y, B.law (landed B y F l a H J) ∂volume := by
  have err := ENNReal.ofReal_le_ofReal (rejected_budget hd lp kp (half_pos pp) cost a)
  have pay := (hit.trans (landing_loss B (by omega) lp cover a far J)).trans
    (add_le_add le_rfl err)
  have eq : target d k l a (p/2) + target d k l a (p/2) = target d k l a p := by
    unfold target
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact ENNReal.le_of_add_le_add_right (a:=target d k l a (p/2))
    ENNReal.ofReal_ne_top (eq.le.trans pay)

theorem target_mul (d k l a : ℕ) {q : ℝ} (hq : 0 ≤ q) (p : ℝ) :
    target d k l a (q*p) = ENNReal.ofReal q * target d k l a p := by
  unfold target
  rw [mul_assoc q p,mul_assoc q,mul_assoc q,ENNReal.ofReal_mul hq]

/-- All sufficiently large meshes at once, before choosing the duration
multiplier, flags, confinement parameters, rate or realization. -/
theorem buffered_mass_of_hit (hd : 4 ≤ d) {p : ℝ} (pp : 0 < p) (m : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ (a k : ℕ), 1 ≤ k →
      ∀ (U : Finset (Cell d)) (F : Finset U), FineCoverAt F m l →
      ∀ H J : ℝ, 16 < H →
      ∀ (Ω : Type) [MeasurableSpace Ω] (B : OccupationBrownian d Ω),
      target d k l a p ≤ (∫⁻ y, B.law (approach B y F l a H J) ∂volume) →
      target d k l a (tubeP d 0 2*(p/2)) ≤
        ∫⁻ y, B.law (buffered B y F l a H J) ∂volume := by
  filter_upwards [unitCost_small (by omega : 1 ≤ d) m (half_pos pp),
    eventually_ge_atTop (tubeR0 d 0 2), eventually_ge_atTop 1] with l cost big lp
  intro a k kp V F cover H J far Ω _ B hit
  rw [target_mul _ _ _ _ (tubeP_pos d 0 2).le]
  exact (mul_le_mul' le_rfl (landed_mass B hd cover lp kp far pp cost hit)).trans
    (buffer_volume B (by omega) F big a H J)
end FineBridge
end ORRW.Theorem11.Coupling
