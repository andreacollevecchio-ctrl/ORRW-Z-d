/-
  Task 75, part 3.  From integrated retained fine first-hit mass to `FineGridMass`.


  * `forward_cover`: a finite cover of `H x` by forward grid events gives
    `∫⁻ P(H x) dx ≤ Σ_i ∫⁻ P(grid event i from x) dx` (union bound, Tonelli for the
    finite sum; measurability of each integrand from joint measurability).
  * `fineMass`, `fineGridWeight_eq_mass`: the extended integral inside `fineGridWeight`.
  * `measurable_fineMass`, `fineMass_le`, `fineMass_ne_top`: measurability in the start,
    the bound by the volume of `closedBall z (2l)`, and finiteness.
  * `buffered_tangent_mass`: `∫⁻ P(fineBuffered) ≤ (a²+1) Σ_{z∈Z} fineMass z (n z)`, with
    `n z` a maximizing rounded time chosen separately for each net point.
  * `half_of_count`: elementary real inequality used for the coefficient `κ/2`.
  * `fine_grid_mass_of_buffered_mass`: the main export.

  Arithmetic: with `A = a² ≥ 1`, `L² = A l²`, `l^{d-2} l² = l^d`, the hypothesis gives
  `κ k^{1-2/d} A l^d ≤ (A+1) S`, where `S = Σ_z (fineMass z (n z)).toReal`; since
  `A/(A+1) ≥ 1/2`, `κ/2 · k^{1-2/d} ≤ l^{-d} S = Σ_z fineGridWeight z (n z)`.
-/
import FineTangentNet
import FineGridMass
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Metric

/-- Forward finite cover: the union bound integrated against Lebesgue measure. -/
theorem forward_cover {ι : Type*} (B : OccupationBrownian d Ξ)
    (I : Finset ι) (n : ι → ℕ) (Γ : ∀ i, Set (Fin (n i + 1) → Cell d))
    (mg : ∀ i ∈ I, MeasurableSet (Γ i)) (E : Cell d → Set Ξ)
    (cover : ∀ x, E x ⊆ ⋃ i ∈ I, {b | (fun j => x + B.path (j.val : ℝ) b) ∈ Γ i}) :
    (∫⁻ x, B.law (E x) ∂volume) ≤ ∑ i ∈ I,
      ∫⁻ x : Cell d, B.law {b | (fun j => x + B.path (j.val : ℝ) b) ∈ Γ i} ∂volume := by
  haveI := B.probability
  let g := fun i x => B.law {b | (fun j => x + B.path (j.val : ℝ) b) ∈ Γ i}
  have m (i) (hi : i ∈ I) : Measurable (g i) := by
    have h : Measurable (fun z (j : Fin (n i + 1)) => B.path (j.val : ℝ) z) :=
      measurable_pi_lambda _ fun _ => B.measurablePath _
    exact measurable_measure_prodMk_left (ν := B.law) (translated_grid_measurable _ h (mg i hi))
  refine le_trans (b := ∫⁻ x, ∑ i ∈ I, g i x ∂volume) ?_ ?_
  · exact lintegral_mono fun x => (measure_mono (cover x)).trans (measure_biUnion_finset_le _ _)
  exact (lintegral_finset_sum I m).le

/-- The extended integral appearing in `fineGridWeight`. -/
noncomputable def fineMass (B : OccupationBrownian d Ξ) (F : Finset U) (z : Cell d)
    (l a n : ℕ) (H J : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, B.law {b | (fun j => x + B.path (j.val : ℝ) b) ∈ fineTangentGrid F z l a n H J}
    ∂volume

theorem fineGridWeight_eq_mass (B : OccupationBrownian d Ξ) (F : Finset U) (z : Cell d)
    (l a n : ℕ) (H J : ℝ) :
    fineGridWeight B F z l a n H J = ((l : ℝ) ^ d)⁻¹ * (fineMass B F z l a n H J).toReal :=
  rfl

theorem measurable_fineMass (B : OccupationBrownian d Ξ) (F : Finset U) (z : Cell d)
    (l a n : ℕ) (H J : ℝ) :
    Measurable (fun x : Cell d =>
      B.law {b | (fun j => x + B.path (j.val : ℝ) b) ∈ fineTangentGrid F z l a n H J}) := by
  haveI := B.probability
  have h : Measurable (fun b (j : Fin (n + 1)) => B.path (j.val : ℝ) b) :=
    measurable_pi_lambda _ fun _ => B.measurablePath _
  exact measurable_measure_prodMk_left (ν := B.law)
    (translated_grid_measurable _ h (measurable_fineTangentGrid F z l a n H J))

theorem fineMass_le (B : OccupationBrownian d Ξ) (F : Finset U) (z : Cell d)
    (l a n : ℕ) (H J : ℝ) :
    fineMass B F z l a n H J ≤ volume (closedBall z (2 * (l : ℝ))) := by
  unfold fineMass
  calc _ ≤ ∫⁻ x, B.law {b | x + B.path (n : ℝ) b ∈ closedBall z (2 * (l : ℝ))} ∂volume :=
        lintegral_mono fun _ => measure_mono fun _ h => mem_closedBall.mpr h.1
    _ = volume (closedBall z (2 * (l : ℝ))) :=
        integrated_endpoint_volume B n measurableSet_closedBall

theorem fineMass_ne_top (B : OccupationBrownian d Ξ) (F : Finset U) (z : Cell d)
    (l a n : ℕ) (H J : ℝ) : fineMass B F z l a n H J ≠ ∞ :=
  ((fineMass_le B F z l a n H J).trans_lt measure_closedBall_lt_top).ne

/-- **Aggregate fine tangent mass.** On the fine tangent net, with one maximizing rounded time
per net point, the integrated retained mass is at most `(a²+1)` times the sum of the
maximal forward integrals. -/
theorem buffered_tangent_mass (B : OccupationBrownian d Ξ) (F : Finset U) {l a : ℕ}
    (lp : 1 ≤ l) (ap : 1 ≤ a) {H J : ℝ} (hJ : 0 ≤ J) (Z : Finset (Cell d))
    (net : ∀ s ∈ boundaryPiece (F.image Subtype.val) 0 (fineRadius F l) (16 * (l : ℝ)),
      ∃ z ∈ Z, dist s z < 5 / 4 * (l : ℝ))
    (n : Cell d → ℕ)
    (hmax : ∀ z, ∀ m ∈ fineRoundTimes l a, fineMass B F z l a m H J ≤ fineMass B F z l a (n z) H J) :
    (∫⁻ y, B.law (fineBuffered B F l a H J y) ∂volume) ≤
      ((a ^ 2 + 1 : ℕ) : ℝ≥0∞) * ∑ z ∈ Z, fineMass B F z l a (n z) H J := by
  let T := fineRoundTimes l a
  have up : (∫⁻ y, B.law (fineBuffered B F l a H J y) ∂volume) ≤
      ∑ i ∈ Z ×ˢ T, fineMass B F i.1 l a i.2 H J :=
    forward_cover B (Z ×ˢ T) (fun i => i.2) (fun i => fineTangentGrid F i.1 l a i.2 H J)
      (fun i _ => measurable_fineTangentGrid F i.1 l a i.2 H J) _
      (fun y => fineBuffered_cover B F lp ap hJ Z net y)
  have split : ∑ i ∈ Z ×ˢ T, fineMass B F i.1 l a i.2 H J =
      ∑ z ∈ Z, ∑ m ∈ T, fineMass B F z l a m H J :=
    Finset.sum_product Z T (fun i => fineMass B F i.1 l a i.2 H J)
  have each : ∀ z ∈ Z, ∑ m ∈ T, fineMass B F z l a m H J ≤
      ((a ^ 2 + 1 : ℕ) : ℝ≥0∞) * fineMass B F z l a (n z) H J := by
    intro z _
    have h1 : ∑ m ∈ T, fineMass B F z l a m H J ≤ T.card • fineMass B F z l a (n z) H J :=
      Finset.sum_le_card_nsmul T (fun m => fineMass B F z l a m H J)
        (fineMass B F z l a (n z) H J) (fun m hm => hmax z m hm)
    rw [nsmul_eq_mul] at h1
    have h2 : (T.card : ℝ≥0∞) ≤ ((a ^ 2 + 1 : ℕ) : ℝ≥0∞) := Nat.mono_cast (fineRoundTimes_card l a)
    exact h1.trans (mul_le_mul_right' h2 _)
  calc (∫⁻ y, B.law (fineBuffered B F l a H J y) ∂volume)
      ≤ ∑ z ∈ Z, ∑ m ∈ T, fineMass B F z l a m H J := up.trans_eq split
    _ ≤ ∑ z ∈ Z, ((a ^ 2 + 1 : ℕ) : ℝ≥0∞) * fineMass B F z l a (n z) H J :=
        Finset.sum_le_sum each
    _ = ((a ^ 2 + 1 : ℕ) : ℝ≥0∞) * ∑ z ∈ Z, fineMass B F z l a (n z) H J :=
        (Finset.mul_sum _ _ _).symm

/-- Elementary real inequality: if `P A Ld ≤ (A+1) S` with `A ≥ 1`, `Ld > 0`, `S ≥ 0`,
then `P/2 ≤ Ld⁻¹ S`. -/
theorem half_of_count {P A Ld S : ℝ} (hA : 1 ≤ A) (hLd : 0 < Ld) (hS : 0 ≤ S)
    (h : P * A * Ld ≤ (A + 1) * S) : P / 2 ≤ Ld⁻¹ * S := by
  rw [le_inv_mul_iff₀ hLd]
  by_cases hP : P ≤ 0
  · have h1 : 0 ≤ Ld * (-P) := mul_nonneg hLd.le (by linarith)
    linarith
  · have hP' : 0 < P := not_le.mp hP
    have h1 : 0 ≤ P * Ld * (A - 1) := mul_nonneg (mul_pos hP' hLd).le (by linarith)
    by_contra hc
    have hc' : S < Ld * (P / 2) := not_le.mp hc
    have h2 : (A + 1) * S < (A + 1) * (Ld * (P / 2)) :=
      mul_lt_mul_of_pos_left hc' (by linarith)
    linarith

/-- **Fine tangent weights from integrated retained first-hit mass.**

The only probabilistic input is the integrated lower bound
`∫ P_y(fineBuffered) dy ≥ κ k^{1-2/d} l^{d-2} L²`, `L = a l`. The conclusion is the existing
`FineGridMass` predicate with coefficient `κ/2`; the net, its separation and level property,
and the rounded times are constructed here. The coefficient does not depend on
`a, k, H, J, l`, the flag set or the motion `B`. -/
theorem fine_grid_mass_of_buffered_mass (B : OccupationBrownian d Ξ) (hd : 2 ≤ d)
    (F : Finset U) {l a k : ℕ} (lp : 1 ≤ l) (ap : 1 ≤ a) {H J κ : ℝ} (hJ : 0 ≤ J)
    (mass : ENNReal.ofReal (κ * (k : ℝ) ^ (1 - 2 / (d : ℝ)) * (l : ℝ) ^ (d - 2) *
        ((a * l : ℕ) : ℝ) ^ 2) ≤ ∫⁻ y, B.law (fineBuffered B F l a H J y) ∂volume) :
    FineGridMass B F l a k H J (κ / 2) := by
  obtain ⟨Z, hZ, sep, net⟩ := exists_fine_tangent_net F lp
  have Tne := fineRoundTimes_nonempty l a
  choose n hnT hmax using fun z : Cell d =>
    (fineRoundTimes l a).exists_max_image (fun m => fineMass B F z l a m H J) Tne
  have up := buffered_tangent_mass B F lp ap hJ Z net n (fun z m hm => hmax z m hm)
  have fin : ∀ z, fineMass B F z l a (n z) H J ≠ ∞ := fun z => fineMass_ne_top B F z l a (n z) H J
  have hne : ((a ^ 2 + 1 : ℕ) : ℝ≥0∞) * ∑ z ∈ Z, fineMass B F z l a (n z) H J ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.mpr fun z _ => fin z)
  have real := (ENNReal.ofReal_le_iff_le_toReal hne).mp (mass.trans up)
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun z _ => fin z), ENNReal.toReal_natCast] at real
  refine ⟨Z, n, sep, fun z hz => (hZ (Finset.mem_coe.mpr hz)).2,
    fun z _ => fineRoundTimes_le (hnT z), ?_⟩
  set S : ℝ := ∑ z ∈ Z, (fineMass B F z l a (n z) H J).toReal with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have sum_eq : ∑ z ∈ Z, fineGridWeight B F z l a (n z) H J = ((l : ℝ) ^ d)⁻¹ * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => fineGridWeight_eq_mass B F z l a (n z) H J
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hLd : (0 : ℝ) < (l : ℝ) ^ d := pow_pos hl d
  have hA : (1 : ℝ) ≤ (a : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast ap)
  have e1 : (l : ℝ) ^ (d - 2) * (l : ℝ) ^ 2 = (l : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have c1 : ((a * l : ℕ) : ℝ) ^ 2 = (a : ℝ) ^ 2 * (l : ℝ) ^ 2 := by
    rw [Nat.cast_mul, mul_pow]
  have c2 : ((a ^ 2 + 1 : ℕ) : ℝ) = (a : ℝ) ^ 2 + 1 := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  rw [c1, c2] at real
  have key : κ * (k : ℝ) ^ (1 - 2 / (d : ℝ)) * (a : ℝ) ^ 2 * (l : ℝ) ^ d ≤
      ((a : ℝ) ^ 2 + 1) * S := by
    calc κ * (k : ℝ) ^ (1 - 2 / (d : ℝ)) * (a : ℝ) ^ 2 * (l : ℝ) ^ d
        = κ * (k : ℝ) ^ (1 - 2 / (d : ℝ)) * (l : ℝ) ^ (d - 2) * ((a : ℝ) ^ 2 * (l : ℝ) ^ 2) := by
          rw [← e1]; ring
      _ ≤ ((a : ℝ) ^ 2 + 1) * S := real
  rw [sum_eq]
  have goal := half_of_count hA hLd S0 key
  calc κ / 2 * (k : ℝ) ^ (1 - 2 / (d : ℝ)) = κ * (k : ℝ) ^ (1 - 2 / (d : ℝ)) / 2 := by ring
    _ ≤ ((l : ℝ) ^ d)⁻¹ * S := goal

end ORRW.Theorem11.Coupling
