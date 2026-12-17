import ExcursionCandidateBound
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
namespace OuterEntrance

/-- Strengthening of budget_choice from HoleMassBudget. The block estimate
can choose a still larger hole scale after fixing its error tolerance. -/
theorem budget_for_larger_holes (d J : ℕ) (hd : 4 ≤ d) {p : ℝ} (hp : 0 < p) :
    ∃ Lmin : ℝ, 500 ≤ Lmin ∧ ∀ Lh ≥ Lmin, ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r →
      d ≤ r ∧ ∃ m0 : ℕ, Lh * (r : ℝ) ^ 2 ≤ m0 ∧ (m0 : ℝ) ≤ 2 * Lh * (r : ℝ) ^ 2 ∧
        (m0 : ℝ) ^ (0.492 : ℝ) ≤ r ∧ (40 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ) ∧
        qHole d J Lh m0 ≤ p / 16 := by
  obtain ⟨Lmin,hmin,h1,h2⟩ := exists_Lh d J hp
  refine ⟨Lmin,hmin,?_⟩
  intro Lh hL
  have hL500 := hmin.trans hL
  have hL1 := h1.trans (mul_le_mul_of_nonneg_right hL hp.le)
  have hL2 := h2.trans (mul_le_mul_of_nonneg_right hL hp.le)
  have hLpos : 0 < Lh := by linarith
  have hd1 : 1 ≤ d := by omega
  obtain ⟨N1, hN1⟩ := exists_nat_rpow_ge (a := 0.016) (by norm_num)
    (max 40 (32 * (3 + 4 * (J : ℝ) * cHit d * cTheta) / p))
  obtain ⟨N2, hN2⟩ := exists_nat_rpow_ge (a := 0.016) (by norm_num) ((2 * Lh) ^ (0.492 : ℝ))
  refine ⟨max (max N1 N2) d, fun r hr => ?_⟩
  have hr1 : N1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hr2 : N2 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hrd : d ≤ r := le_trans (le_max_right _ _) hr
  refine ⟨hrd, ?_⟩
  have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast le_trans hd hrd
  have hrpos : (0 : ℝ) < r := by linarith
  have hrsq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hLr : 500 * (r : ℝ) ^ 2 ≤ Lh * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hL500 (sq_nonneg _)
  obtain ⟨m0, hlo, hhi⟩ : ∃ m0 : ℕ, Lh * (r : ℝ) ^ 2 ≤ m0 ∧ (m0 : ℝ) ≤ 2 * Lh * (r : ℝ) ^ 2 := by
    refine ⟨⌈Lh * (r : ℝ) ^ 2⌉₊, Nat.le_ceil _, ?_⟩
    have h1 := Nat.ceil_lt_add_one (mul_nonneg hLpos.le (sq_nonneg (r : ℝ)))
    linarith
  have hm0r : (r : ℝ) ≤ m0 := by linarith
  have hm0pos : (0 : ℝ) < m0 := by linarith
  have hm0one : (1 : ℝ) ≤ m0 := by linarith
  have hm016 : (r : ℝ) ^ (0.016 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ) :=
    Real.rpow_le_rpow hrpos.le hm0r (by norm_num)
  have hbig : (40 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ) :=
    (le_max_left _ _).trans ((hN1 r hr1).trans hm016)
  have hM : 32 * (3 + 4 * (J : ℝ) * cHit d * cTheta) / p ≤ (m0 : ℝ) ^ (0.016 : ℝ) :=
    (le_max_right _ _).trans ((hN1 r hr1).trans hm016)
  have hsq : ((r : ℝ) ^ 2) ^ (0.492 : ℝ) = (r : ℝ) ^ (0.984 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    norm_num
  have hε : (m0 : ℝ) ^ (0.492 : ℝ) ≤ r := by
    calc (m0 : ℝ) ^ (0.492 : ℝ) ≤ (2 * Lh * (r : ℝ) ^ 2) ^ (0.492 : ℝ) :=
          Real.rpow_le_rpow hm0pos.le hhi (by norm_num)
      _ = (2 * Lh) ^ (0.492 : ℝ) * ((r : ℝ) ^ 2) ^ (0.492 : ℝ) :=
          Real.mul_rpow (by linarith) (sq_nonneg _)
      _ = (2 * Lh) ^ (0.492 : ℝ) * (r : ℝ) ^ (0.984 : ℝ) := by rw [hsq]
      _ ≤ (r : ℝ) ^ (0.016 : ℝ) * (r : ℝ) ^ (0.984 : ℝ) :=
          mul_le_mul_of_nonneg_right (hN2 r hr2) (Real.rpow_nonneg hrpos.le _)
      _ = r := by
          rw [← Real.rpow_add hrpos]
          norm_num
  have hx : 0 < (m0 : ℝ) ^ (0.016 : ℝ) := Real.rpow_pos_of_pos hm0pos _
  have hneg : (m0 : ℝ) ^ (-0.016 : ℝ) = ((m0 : ℝ) ^ (0.016 : ℝ))⁻¹ := Real.rpow_neg hm0pos.le _
  have h6 : (m0 : ℝ) ^ (-6 : ℝ) ≤ (m0 : ℝ) ^ (-0.016 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hm0one (by norm_num)
  have hC : (3 + 4 * (J : ℝ) * cHit d * cTheta) * (m0 : ℝ) ^ (-0.016 : ℝ) ≤ p / 32 := by
    rw [hneg, ← div_eq_mul_inv, div_le_iff₀ hx]
    have h1 : 32 * (3 + 4 * (J : ℝ) * cHit d * cTheta) ≤ (m0 : ℝ) ^ (0.016 : ℝ) * p :=
      (div_le_iff₀ hp).1 hM
    linarith
  have hA := term_exp (J := J) hd1 hp hLpos hL1
  have hB := term_hit (d := d) (J := J) hp hLpos hL2
  have hq : qHole d J Lh m0 ≤ p / 16 := by
    unfold qHole
    linarith
  exact ⟨m0, hlo, hhi, hε, hbig, hq⟩

theorem tube_uniform_in_annulus (d : ℕ) {t ξ : ℝ} (hx : 0 < ξ) (ht : 0 ≤ t) (ht2 : t ≤ 2) :
    tubeP d 2 ξ ≤ tubeP d t ξ ∧ tubeR0 d t ξ ≤ tubeR0 d 2 ξ := by
  have m : tubeKappa d 2 ξ ≤ tubeKappa d t ξ := by
    unfold tubeKappa
    exact min_le_min le_rfl (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have le (A : ℝ) (hA : 0 ≤ A) : ⌈A/tubeKappa d t ξ⌉₊ ≤ ⌈A/tubeKappa d 2 ξ⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_left hA (tubeKappa_pos d 2 hx) m)
  exact ⟨pow_le_pow_of_le_one (half_pos tubeC0_pos).le (by linarith [tubeC0_le_one])
    (le 4 (by norm_num)),le 2 (by norm_num)⟩

/-- Uniform in the location of the selected annulus. The error tolerance
is independent of the tube probability and may be chosen for block trials. -/
theorem annulus_hole_budget (d J : ℕ) (hd : 4 ≤ d) {ξ ε : ℝ} (hx : 0 < ξ) (he : 0 < ε) :
    ∃ Lmin : ℝ, 500 ≤ Lmin ∧ ∀ Lh ≥ Lmin, ∀ᶠ R : ℕ in atTop,
      ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8 ∧
      ∃ m0 : ℕ, qHole d J Lh m0 ≤ ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
        tubeR0 d t ξ ≤ R ∧ HoleParams d J Lh (rScale d R) R m0 (tubeP d t ξ) := by
  let p := min (tubeP d 2 ξ) ε
  have hp : 0 < p := lt_min (tubeP_pos ..) he
  obtain ⟨Lmin,low,choice⟩ := budget_for_larger_holes d J hd hp
  refine ⟨Lmin,low,?_⟩
  intro Lh hl
  have lp : 0 ≤ Lh := by linarith
  have hd1 : 1 ≤ d := by omega
  obtain ⟨r0,data⟩ := choice Lh hl
  obtain ⟨R₀,_,sizes⟩ := rScale_between hd1 r0
  obtain ⟨R₁,tail⟩ := tail_small hp
  obtain ⟨R₂,track⟩ := tubeTrackingScale hx
  filter_upwards [eventually_ge_atTop R₀,eventually_ge_atTop R₁,eventually_ge_atTop R₂,
    eventually_ge_atTop (tubeR0 d 2 ξ),ring_radius_eventually hd1 Lh 1 lp one_pos]
    with R s₀ s₁ s₂ tube radius
  obtain ⟨small,smaller⟩ := sizes R s₀
  obtain ⟨dr,m0,lo,hi,ep,big,hole⟩ := data _ small
  have fit : m0 ≤ 2*R^2 := by
    rw [one_mul] at radius
    have rle : (rScale d R:ℝ) ≤ R := by exact_mod_cast smaller.le
    have h := mul_le_mul radius rle (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have z : (m0:ℝ) ≤ 2*(R:ℝ)^2 := by linarith only [hi,h]
    exact_mod_cast z
  refine ⟨track R s₂,m0,hole.trans (by linarith [show p ≤ ε from min_le_right ..]),?_⟩
  intro t ht ht2
  obtain ⟨pp,tr⟩ := tube_uniform_in_annulus d hx ht ht2
  have le : p/16 ≤ tubeP d t ξ/16 := by linarith [(show p ≤ tubeP d 2 ξ from min_le_left ..)]
  exact ⟨tr.trans tube,low.trans hl,dr,smaller.le,lo,hi,fit,ep,big,hole.trans le,(tail R s₁).trans le⟩

end OuterEntrance
end ORRW.Theorem11.Coupling
