/-
  Task 74, part E.  The aggregate weight inequality in the manuscript's normalisation.

  Integrated against the cumulative sources. See the compiler and axiom logs in the bundle.

  With `a_z = l^{-d} w_z` (`w_z = tangentWeight … z = max_n ∫ g_{z,n}`), and the integrated mass of good
  histories at least `κ k^{1-2/d} l^{d-2} R²` (the manuscript's `c k^{1-2/d} l^{d-2} L²` with `L = R`), the
  rounding unit `L ≥ l²/2`, `K₀ + W ≤ R²` and `l ≤ R`:

    `Σ_z a_z ≥ (κ/4) k^{1-2/d}`,   `a_z ≤ (7/4)^d vol(B(0,1))`.

  * `count_le`: `(K₀+W)/L + 2 ≤ 4R²/l²`.
  * `aggregate_weight_lower`: the displayed lower bound.
  * `weight_upper`: the displayed upper bound (dimension only).
-/
import TangentReversal

open Set MeasureTheory Metric
open scoped Classical ENNReal

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.PathMaximum ORRW.Theorem11.Occupation

variable {d : ℕ}

theorem count_le {R : ℕ} {ell : ℝ} (hell : 0 < ell) (hlR : ell ≤ R) (K0 W L : ℕ) (hL : 1 ≤ L)
    (hLl : ell ^ 2 ≤ 2 * L) (hKW : K0 + W ≤ R ^ 2) :
    ((((K0 + W) / L + 2 : ℕ)) : ℝ) ≤ 4 * (R : ℝ) ^ 2 / ell ^ 2 := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hdiv : (((K0 + W) / L : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 / L := by
    have h1 : (((K0 + W) / L : ℕ) : ℝ) ≤ ((K0 + W : ℕ) : ℝ) / L := Nat.cast_div_le
    have h2 : ((K0 + W : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hKW
    exact h1.trans (div_le_div_of_nonneg_right h2 hLpos.le)
  have hl2 : 0 < ell ^ 2 := pow_pos hell 2
  have h3 : (R : ℝ) ^ 2 / L ≤ 2 * (R : ℝ) ^ 2 / ell ^ 2 := by
    rw [div_le_div_iff₀ hLpos hl2]
    linarith only [mul_le_mul_of_nonneg_left hLl (sq_nonneg (R : ℝ))]
  have h4 : (2 : ℝ) ≤ 2 * (R : ℝ) ^ 2 / ell ^ 2 := by
    rw [le_div_iff₀ hl2]
    have := pow_le_pow_left₀ hell.le hlR 2
    linarith
  push_cast
  exact (add_le_add (hdiv.trans h3) h4).trans_eq (by ring)

/-- **The aggregate tangent-weight lower bound** (coarse case, manuscript normalisation). -/
theorem aggregate_weight_lower {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
    (hd : 2 ≤ d) (B : OccupationBrownian d Ξ) (c : Cell d) (R : ℕ) {ell : ℝ} (hell : 0 < ell)
    (hlR : ell ≤ R) (K0 W L : ℕ) (hL : 1 ≤ L) (hLl : ell ^ 2 ≤ 2 * L) (hKW : K0 + W ≤ R ^ 2)
    (hK : (R : ℝ) ^ 2 / 25 ≤ K0) (F : Finset U) {ρK : ℝ}
    (hρ : 1.6 * (R : ℝ) + ell / 4 ≤ ρK) (hconf : 1.6 * (R : ℝ) + ell / 4 ≤ 1.7 * R)
    (Z : Finset (Cell d))
    (net : ∀ s ∈ boundaryPiece (F.image Subtype.val) c ρK (16 * ell), ∃ z ∈ Z, dist s z < 5 / 4 * ell)
    {κ : ℝ} (hκ : 0 ≤ κ) (k : ℕ)
    (mass : ENNReal.ofReal (κ * (k : ℝ) ^ (1 - 2 / (d : ℝ)) * ell ^ (d - 2) * (R : ℝ) ^ 2) ≤
      ∫⁻ x, B.law (goodHit B c R ell K0 W L F x) ∂volume) :
    κ / 4 * (k : ℝ) ^ (1 - 2 / (d : ℝ)) ≤
      ∑ z ∈ Z, (ell ^ d)⁻¹ * (tangentWeight B c R ell K0 W L F z).toReal := by
  obtain ⟨up, wb⟩ := aggregate_tangent_weights B c R hell K0 W L hL hK F hρ hconf Z net
  have fin : ∀ z, tangentWeight B c R ell K0 W L F z ≠ ∞ := fun z =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) (wb z)
  set S : ℝ := ∑ z ∈ Z, (tangentWeight B c R ell K0 W L F z).toReal with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg (fun z _ => ENNReal.toReal_nonneg)
  -- pass to real numbers
  have hm0 : 0 ≤ κ * (k : ℝ) ^ (1 - 2 / (d : ℝ)) * ell ^ (d - 2) * (R : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hκ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (pow_nonneg hell.le _)) (sq_nonneg _)
  have real : κ * (k : ℝ) ^ (1 - 2 / (d : ℝ)) * ell ^ (d - 2) * (R : ℝ) ^ 2 ≤
      ((((K0 + W) / L + 2 : ℕ)) : ℝ) * S := by
    have h := mass.trans up
    have hfin : (((K0 + W) / L + 2 : ℕ) : ℝ≥0∞) * ∑ z ∈ Z, tangentWeight B c R ell K0 W L F z ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.mpr (fun z _ => fin z))
    have h2 := ENNReal.toReal_mono hfin h
    rw [ENNReal.toReal_ofReal hm0, ENNReal.toReal_mul, ENNReal.toReal_sum (fun z _ => fin z),
      ENNReal.toReal_natCast] at h2
    exact h2
  have cnt := count_le hell hlR K0 W L hL hLl hKW
  have hl2 : 0 < ell ^ 2 := pow_pos hell 2
  have hld : 0 < ell ^ d := pow_pos hell d
  have hR2 : 0 < (R : ℝ) ^ 2 := by
    have : (0 : ℝ) < R := lt_of_lt_of_le hell hlR
    exact pow_pos this 2
  have bound : κ * (k : ℝ) ^ (1 - 2 / (d : ℝ)) * ell ^ (d - 2) * (R : ℝ) ^ 2 ≤
      4 * (R : ℝ) ^ 2 / ell ^ 2 * S :=
    real.trans (mul_le_mul_of_nonneg_right cnt S0)
  have pw : ell ^ d = ell ^ (d - 2) * ell ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  -- divide
  have key : κ / 4 * (k : ℝ) ^ (1 - 2 / (d : ℝ)) * ell ^ d ≤ S := by
    have e : 4 * (R : ℝ) ^ 2 / ell ^ 2 * S = (R : ℝ) ^ 2 * (4 * S / ell ^ 2) := by ring
    rw [e] at bound
    have b2 : κ * (k : ℝ) ^ (1 - 2 / (d : ℝ)) * ell ^ (d - 2) ≤ 4 * S / ell ^ 2 := by
      have := bound
      rw [mul_comm _ ((R : ℝ) ^ 2)] at this
      exact le_of_mul_le_mul_left this hR2
    rw [le_div_iff₀ hl2] at b2
    rw [pw]
    nlinarith [b2]
  rw [← Finset.mul_sum, ← hS]
  rw [le_inv_mul_iff₀ hld]
  linarith [key]

/-- **Upper bound on each raw weight**: `a_z ≤ (7/4)^d vol(B(0,1))`. -/
theorem weight_upper {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (c : Cell d) (R : ℕ) {ell : ℝ} (hell : 0 < ell) (K0 W L : ℕ) (hK : (R : ℝ) ^ 2 / 25 ≤ K0)
    (F : Finset U) (z : Cell d) :
    (ell ^ d)⁻¹ * (tangentWeight B c R ell K0 W L F z).toReal ≤
      (7 / 4 : ℝ) ^ d * (volume (ball (0 : Cell d) 1)).toReal := by
  have h : tangentWeight B c R ell K0 W L F z ≤
      ENNReal.ofReal ((7 / 4 * ell) ^ d) * volume (ball (0 : Cell d) 1) :=
    Finset.sup_le (fun n _ => lintegral_reversedMass_le B c R hell.le K0 hK F z n)
  have hfin : ENNReal.ofReal ((7 / 4 * ell) ^ d) * volume (ball (0 : Cell d) 1) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have h2 := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg (by norm_num) hell.le) d),
    mul_pow] at h2
  have hld : 0 < ell ^ d := pow_pos hell d
  rw [inv_mul_le_iff₀ hld]
  calc (tangentWeight B c R ell K0 W L F z).toReal
      ≤ (7 / 4 : ℝ) ^ d * ell ^ d * (volume (ball (0 : Cell d) 1)).toReal := h2
    _ = ell ^ d * ((7 / 4 : ℝ) ^ d * (volume (ball (0 : Cell d) 1)).toReal) := by ring

end ORRW.Theorem11.Coupling
