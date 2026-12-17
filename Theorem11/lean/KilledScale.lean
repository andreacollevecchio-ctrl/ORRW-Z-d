import KilledSplit
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation

noncomputable def densityFactor (d : ℕ) := Real.exp (1 / 2) * (4 : ℝ) ^ ((d : ℝ) / 2)
noncomputable def exitFactor (d : ℕ) (A : ℝ) :=
  (2 * d : ℝ) * Real.exp (-((5 / (11 * d)) * A ^ 2))

theorem balanced_cost {d m k n : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hmn : n ≤ 3*m) (hkn : k ≤ n) {ρ A : ℝ} (hr : 0 < ρ) :
    endCost d m ρ * exitCost d k (A * Real.sqrt n) ≤
      densityFactor d * exitFactor d A * (ρ / Real.sqrt n) ^ d := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hn := hk'.trans_le hkn'
  have hn' : (n:ℝ) ≤ 3*m := by exact_mod_cast hmn
  have a : endCost d m ρ ≤ densityFactor d * (ρ / Real.sqrt n) ^ d := by
    have e : ρ ^ 2 / (0.9 * (m:ℝ)) ≤ 4 * (ρ / Real.sqrt n)^2 := by
      rw [div_pow, Real.sq_sqrt hn.le, ← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) hn).2
      nlinarith [mul_le_mul_of_nonneg_left hn' (sq_nonneg ρ),
        mul_pos (sq_pos_of_pos hr) hm']
    unfold endCost densityFactor
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) e
      (show (0:ℝ) ≤ d / 2 by positivity)) (Real.exp_pos _).le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc,
      ← Real.rpow_two (ρ / Real.sqrt n), ← Real.rpow_mul (by positivity),
      show (2:ℝ) * (d / 2) = d by ring, Real.rpow_natCast]
  have b : exitCost d k (A * Real.sqrt n) ≤ exitFactor d A := by
    unfold exitCost exitFactor
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hn.le]
    exact (le_div_iff₀ hk').2 (mul_le_mul_of_nonneg_left hkn' (sq_nonneg _))
  exact (mul_le_mul a b (by unfold exitCost; positivity)
    (by unfold densityFactor; positivity)).trans_eq (by ring)

theorem choose_exit_scale {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ 2 * densityFactor d * exitFactor d A ≤ c / 2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ht : Tendsto (fun A : ℝ => 5 / (11 * (d:ℝ)) * A^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop (by positivity)
  have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul (2 * (d:ℝ))
  have g : Tendsto (fun A => 2 * densityFactor d * exitFactor d A) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero, exitFactor] using h.const_mul (2 * densityFactor d)
  exact ((eventually_gt_atTop (0:ℝ)).and (g.eventually (ge_mem_nhds (half_pos hc)))).exists

/-- The confinement radius depends only on dimension and the free lower constant.
The hypothesis about the endpoint can be supplied separately for each centre. -/
theorem killed_of_free {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
      (n : ℕ), 2 ≤ n → ∀ (ρ : ℝ), 0 < ρ → ∀ x : EuclideanSpace ℝ (Fin d),
      c * (ρ / Real.sqrt n)^d ≤ B.law.real {b | ‖B.path n b - x‖ ≤ ρ} →
      (c / 2) * (ρ / Real.sqrt n)^d ≤ B.law.real {b | ‖B.path n b - x‖ ≤ ρ ∧
        ∀ j ≤ n, ‖B.path j b‖ ≤ K * Real.sqrt n} := by
  obtain ⟨A,hA,ha⟩ := choose_exit_scale hd hc
  refine ⟨2*A, by positivity, ?_⟩
  intro Ξ _ B n hn ρ hr x hfree
  let a := n/2
  let l := n-a
  have hp : 1 ≤ a := by unfold a; omega
  have hq : 1 ≤ l := by unfold l a; omega
  have he : a+l = n := by unfold l a; omega
  have hv : n ≤ 3*a := by unfold a; omega
  have hw : n ≤ 3*l := by unfold l a; omega
  have ht := split_exit B hd hp hq (show 0 < A * Real.sqrt n by positivity) hr x
  rw [he, ← mul_assoc] at ht
  have h₁ := balanced_cost (d := d) (A := A) hq hp hw (by omega) hr
  have h₂ := balanced_cost (d := d) (A := A) hp hq hv (by omega) hr
  have h₃ := mul_le_mul_of_nonneg_right ha (show 0 ≤ (ρ / Real.sqrt n)^d by positivity)
  linarith only [hfree, ht, h₁, h₂, h₃]
end ORRW.Theorem11.Coupling
