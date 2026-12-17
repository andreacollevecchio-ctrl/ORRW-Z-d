import FineHitOccupation

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
open Metric
variable {d : ℕ} {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- The single coefficient from the late half-window, the two exclusions,
the volume of radius-ℓ/3 targets and the post-hit occupation bound. -/
noncomputable def fineHitConstant (d : ℕ) : ℝ :=
  (7/16 * cellUnitVol d) / (2 + (1 + Real.exp (1/2)) / 0.9) / 3^(d-2)

theorem fineHitConstant_pos (d : ℕ) : 0 < fineHitConstant d := by
  have vol := cellUnitVol_pos d
  unfold fineHitConstant
  positivity

/-- Reuse the dimension-sensitive occupation division at unit reference
radius. L is the length scale, and the counted window has order L². -/
theorem fine_hit_ratio (hd : 4 ≤ d) {l L k p : ℝ} (lp : 3 ≤ l)
    (kp : 1 ≤ k) (hp : 0 ≤ p)
    (pay : (7/16 * L^2) * (k * ((l/3)^d * cellUnitVol d)) ≤
      (2+(1+Real.exp (1/2))*k^(2/(d:ℝ))*((l/3)^2/0.9)) * p) :
    fineHitConstant d * k^(1-2/(d:ℝ)) * l^(d-2) * L^2 ≤ p := by
  have ratio := coarse_ratio hd kp (R:=1) zero_lt_one
    (ρ:=l/3) (by linarith) hp (η:=L) (c₀:=7/16 * cellUnitVol d)
    (by rw [mul_one,div_one]; exact (le_of_eq (by ring)).trans pay)
  rw [div_one,div_pow] at ratio
  unfold fineHitConstant
  exact (le_of_eq (by ring)).trans ratio

/-- Explicit version for a fixed motion. Select exactly k of the separated
targets, keeping the hitting neighbourhood and starting exclusion on all of F. -/
theorem fine_integrated_hit_mass_of_cut (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a k R : ℕ} {H J : ℝ} {c : Cell d}
    (cover : FineCoverAt F m l) (sp : innerSeparated c R l k F)
    (kp : 1 ≤ k) (big : d ≤ l) (hH : 16 < H) (hJ : 20*(d:ℝ) ≤ J)
    (cut : 2*fineLateCut d m H < a^2) :
    ENNReal.ofReal (fineHitConstant d * (k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) *
      ((a*l:ℕ):ℝ)^2) ≤ ∫⁻ y, B.law (fineApproach B y F l a H J) ∂volume := by
  have lp : 3 ≤ l := by omega
  have lr : (3:ℝ) ≤ l := by exact_mod_cast lp
  obtain ⟨T,_,sz,_,sep,sub⟩ := coarse_disjoint_targets sp kp lp
  obtain ⟨E,et,card⟩ := Finset.exists_subset_card_eq sz
  have ne : E.Nonempty := Finset.card_pos.mp (by omega)
  have paid := fine_integrated_occupation_ratio B hd cover big (by linarith : 0 ≤ H)
    hJ cut E ne (by linarith : 0 < (l:ℝ)/3)
    (fun x hx y hy => sep x (et hx) y (et hy)) (fun x hx => sub x (et hx))
  rw [card] at paid
  exact ENNReal.ofReal_le_of_le_toReal
    (fine_hit_ratio hd lr (by exact_mod_cast kp) ENNReal.toReal_nonneg paid)

/-- Integrated fine first hit in case 2 of Lemma flux. The strictly late
cutoff depends only on d,m,H. Every ℓ ≥ d works, with no condition on R/ℓ. -/
theorem fine_integrated_hit_mass (hd : 4 ≤ d) :
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (m : ℕ) (H J : ℝ), 16 < H → 20*(d:ℝ) ≤ J →
    ∀ a : ℕ, 2*fineLateCut d m H < a^2 →
    ∀ l : ℕ, d ≤ l →
    ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ) (c : Cell d)
      (R k : ℕ) (U : Finset (Cell d)) (F : Finset U),
      1 ≤ k → FineCoverAt F m l → innerSeparated c R l k F →
      ENNReal.ofReal (κ * (k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) *
        ((a*l:ℕ):ℝ)^2) ≤ ∫⁻ y, B.law (fineApproach B y F l a H J) ∂volume := by
  refine ⟨fineHitConstant d,fineHitConstant_pos d,?_⟩
  intro m H J hH hJ a cut l big Ω _ B c R k V F kp cov sp
  exact fine_integrated_hit_mass_of_cut B hd cov sp kp big hH hJ cut

/-- A positive multiplier threshold before J, the lattice parameters, the
motion and all flag data. -/
theorem fine_integrated_hit_mass_uniform (hd : 4 ≤ d) (m : ℕ) (H : ℝ) (hH : 16 < H) :
    ∃ a₀ : ℕ, 0 < a₀ ∧ ∀ a ≥ a₀, ∀ l ≥ d, ∀ J : ℝ, 20*(d:ℝ) ≤ J →
    ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ) (c : Cell d)
      (R k : ℕ) (U : Finset (Cell d)) (F : Finset U),
      1 ≤ k → FineCoverAt F m l → innerSeparated c R l k F →
      ENNReal.ofReal (fineHitConstant d * (k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) *
        ((a*l:ℕ):ℝ)^2) ≤ ∫⁻ y, B.law (fineApproach B y F l a H J) ∂volume := by
  refine ⟨Nat.sqrt (2*fineLateCut d m H) + 1,by omega,?_⟩
  intro a ha l big J hJ Ω _ B c R k V F kp cov sp
  have cut : 2*fineLateCut d m H < a^2 := by
    simpa only [pow_two] using (Nat.sqrt_lt.mp (show Nat.sqrt (2*fineLateCut d m H) < a from ha))
  exact fine_integrated_hit_mass_of_cut B hd cov sp kp big hH hJ cut

/-- Exactly the square-root exponent at the critical dimension. -/
theorem fine_integrated_hit_mass_four {V : Finset (Cell 4)} (B : OccupationBrownian 4 Ξ)
    {F : Finset V} {m l a k R : ℕ} {H J : ℝ} {c : Cell 4}
    (cover : FineCoverAt F m l) (sp : innerSeparated c R l k F)
    (kp : 1 ≤ k) (big : 4 ≤ l) (hH : 16 < H) (hJ : 80 ≤ J)
    (cut : 2*fineLateCut 4 m H < a^2) :
    ENNReal.ofReal (fineHitConstant 4 * Real.sqrt k * (l:ℝ)^2 *
      ((a*l:ℕ):ℝ)^2) ≤ ∫⁻ y, B.law (fineApproach B y F l a H J) ∂volume := by
  have h := fine_integrated_hit_mass_of_cut B le_rfl cover sp kp big hH
    (show 20*((4:ℕ):ℝ) ≤ J by norm_num; exact hJ) cut
  rw [Real.sqrt_eq_rpow]
  rw [show (1:ℝ)-2/((4:ℕ):ℝ) = 1/2 by norm_num] at h
  exact h

end ORRW.Theorem11.Coupling
