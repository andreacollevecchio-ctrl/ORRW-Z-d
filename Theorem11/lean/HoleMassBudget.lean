/-
  Task 64, part 3.  The conditional hole-hit bound at the policy level, the numerical budget, and the exported
  excursion consumer with the hole probability supplied.

  Contents.
  1. `hole_at_stop`, `holeMassFirst_of_comparison`: from `StoppedOccupationComparison` (for the region
     `excRegion`) and the atom bound `hole_atom_bound`, the corrected hole mass `HoleMassFirst` with
     `q = qHole d J Lh m0`, on every positive-mass observed-history atom of every excursion start.
  2. Numerics: `exists_Lh`, `term_exp`, `term_hit`, `budget_choice`, `tail_small`, `HoleParams`,
     `exists_holeParams`, `hole_budget_exists`: the choice order `Lh` (depends on `d, J, p`), then `r0`, then
     `R0`, so that `qHole ≤ p/16` and `(2R²)^{-6} ≤ p/16`; with `κ = p/2`, `q = p/16`:
     `κ + 4((2R²)^{-6} + q) ≤ p/2 + 4(p/16 + p/16) = p`.
  3. `policy_excursion_inputs_tube_of_window_tests_hole`: the consumer of `PolicyExcursionTubeCap` with the hole
     probability proved.  The remaining explicit hypotheses are `StoppedOccupationComparison` (existing consumer:
     `cmp_of_offsetRetry`; its input `PolicyOffsetRetry` is open and outside this task), the measurability of all
     sets of the finite policy space (`hall`; see `hall_of_countable`), `centres.card ≤ J`, `4 ≤ d`, and the
     scale condition `hε`.
-/
import HoleHitProbability

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

/-! ## 1. The hole mass at one atom and at the excursion starts -/

section Atom

variable {d : ℕ} {Ω H Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- A countable space with measurable singletons: every set is measurable. -/
theorem hall_of_countable {Ω' : Type*} [MeasurableSpace Ω'] [Countable Ω'] [MeasurableSingletonClass Ω'] :
    ∀ S : Set Ω', MeasurableSet S :=
  fun S => (Set.to_countable S).measurableSet

/-- **The conditional hole bound at one stopped atom.**  `σ` is a stopping rule of the observed history that
starts an excursion in the entrance region `excEntry`; on its positive-mass atom the conditional probability
of the first-exit hole event is at most `qHole d J Lh m0`. -/
theorem hole_at_stop_through (hall : ∀ S : Set Ω, MeasurableSet S)
    {μ : Measure Ω} {hist : ℕ → Ω → H} {Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)} {T : Ω → ℕ}
    (hd : HistData hist Y T) (B : OccupationBrownian d Ξ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh : ℝ) (r R : ℕ) (hξ : 0 ≤ ξ)
    (hcmp : StoppedOccupationComparison μ hist Y T (excRegion centres t ξ r R) r R B)
    (hd4 : 4 ≤ d) (J : ℕ) (hJ : centres.card ≤ J) (hLh : 500 ≤ Lh) (hdr : d ≤ r)
    (m0 : ℕ) (hm0lo : Lh * (r : ℝ) ^ 2 ≤ m0) (hm0hi : (m0 : ℝ) ≤ 2 * Lh * (r : ℝ) ^ 2)
    (horizon : ℕ) (hm0R : m0 ≤ horizon) (hcap : horizon ≤ 4 * R ^ 2) (hε : (m0 : ℝ) ^ (0.492 : ℝ) ≤ r)
    (hbig : (40 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ))
    (σ : Ω → ℕ) (hσ : occupationStop hist σ) (w : Ω) (hs : σ w < T w)
    (hentry : Y w (σ w) ∈ excEntry centres t Lh r R)
    (hμ : μ (observedAt hist σ ⁻¹' {observedAt hist σ w}) ≠ 0) :
    (cond μ (observedAt hist σ ⁻¹' {observedAt hist σ w})).real
      (excHoleFirst centres r Y T (excRegion centres t ξ r R) (σ w) horizon) ≤
        qHole d J Lh m0 := by
  have hL5 : (5 : ℝ) ≤ Lh := by linarith
  have hreg : Y w (σ w) ∈ excRegion centres t ξ r R := excEntry_subset centres r R hξ hL5 hentry
  have hcoup : AtomCoupling (cond μ (observedAt hist σ ⁻¹' {observedAt hist σ w})) B Y T
      (excRegion centres t ξ r R) (σ w) r R := by
    intro m h1 h2
    exact hcmp σ hσ w hs hreg hμ m h1 h2
  have hE : (cond μ (observedAt hist σ ⁻¹' {observedAt hist σ w})).real
      (observedAt hist σ ⁻¹' {observedAt hist σ w})ᶜ = 0 := by
    rw [measureReal_def, cond_apply (hall _)]
    simp
  have hx : ∀ v ∈ observedAt hist σ ⁻¹' {observedAt hist σ w}, Y v (σ w) = Y w (σ w) := by
    intro v hv
    have hv' : observedAt hist σ v = observedAt hist σ w := hv
    have hvs : σ v = σ w := congrArg Prod.fst hv'
    have h2' : hist (σ v) v = hist (σ w) w := congrArg Prod.snd hv'
    rw [hvs] at h2'
    exact hd.walk _ v w h2' _ le_rfl
  have hxd : ∀ u ∈ centres, Lh * (r : ℝ) < dist (Y w (σ w)) u := fun u hu => hentry.2 u hu
  exact hole_atom_bound_through hall B Y T (excRegion centres t ξ r R) (σ w) r R centres (Y w (σ w))
    (observedAt hist σ ⁻¹' {observedAt hist σ w}) hx hE hcoup hd4 J hJ hLh hdr m0 hm0lo hm0hi horizon hm0R hcap hε hbig hxd

/-- The conditional first-hit estimate at the excursion horizon. -/
theorem hole_at_stop (hall : ∀ S : Set Ω, MeasurableSet S)
    {μ : Measure Ω} {hist : ℕ → Ω → H} {Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)} {T : Ω → ℕ}
    (hd : HistData hist Y T) (B : OccupationBrownian d Ξ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh : ℝ) (r R : ℕ) (hξ : 0 ≤ ξ)
    (hcmp : StoppedOccupationComparison μ hist Y T (excRegion centres t ξ r R) r R B)
    (hd4 : 4 ≤ d) (J : ℕ) (hJ : centres.card ≤ J) (hLh : 500 ≤ Lh) (hdr : d ≤ r)
    (m0 : ℕ) (hm0lo : Lh * (r : ℝ) ^ 2 ≤ m0) (hm0hi : (m0 : ℝ) ≤ 2 * Lh * (r : ℝ) ^ 2)
    (hm0R : m0 ≤ 2 * R ^ 2) (hε : (m0 : ℝ) ^ (0.492 : ℝ) ≤ r)
    (hbig : (40 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ))
    (σ : Ω → ℕ) (hσ : occupationStop hist σ) (w : Ω) (hs : σ w < T w)
    (hentry : Y w (σ w) ∈ excEntry centres t Lh r R)
    (hμ : μ (observedAt hist σ ⁻¹' {observedAt hist σ w}) ≠ 0) :
    (cond μ (observedAt hist σ ⁻¹' {observedAt hist σ w})).real
      (excHoleFirst centres r Y T (excRegion centres t ξ r R) (σ w) (2 * R ^ 2)) ≤
        qHole d J Lh m0 :=
  hole_at_stop_through hall hd B centres t ξ Lh r R hξ hcmp hd4 J hJ hLh hdr m0 hm0lo hm0hi
    _ hm0R (by omega) hε hbig σ hσ w hs hentry hμ

/-- **`HoleMassFirst` with `q = qHole d J Lh m0`** for the excursion starts of the entrance region
`excEntry centres t Lh r R`, from `StoppedOccupationComparison` for `excRegion`. -/
theorem holeMassFirst_of_comparison (hall : ∀ S : Set Ω, MeasurableSet S)
    {μ : Measure Ω} {hist : ℕ → Ω → H} {Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)} {T : Ω → ℕ}
    (hd : HistData hist Y T) (B : OccupationBrownian d Ξ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh ρ : ℝ) (r R : ℕ) (hξ : 0 ≤ ξ)
    (hcmp : StoppedOccupationComparison μ hist Y T (excRegion centres t ξ r R) r R B)
    (hd4 : 4 ≤ d) (J : ℕ) (hJ : centres.card ≤ J) (hLh : 500 ≤ Lh) (hdr : d ≤ r)
    (m0 : ℕ) (hm0lo : Lh * (r : ℝ) ^ 2 ≤ m0) (hm0hi : (m0 : ℝ) ≤ 2 * Lh * (r : ℝ) ^ 2)
    (hm0R : m0 ≤ 2 * R ^ 2) (hε : (m0 : ℝ) ^ (0.492 : ℝ) ≤ r)
    (hbig : (40 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ)) :
    HoleMassFirst μ hist Y T centres r R (excRegion centres t ξ r R) (excEntry centres t Lh r R) ρ
      (qHole d J Lh m0) := by
  intro j w hμ hs
  have hq := excStart_spec (excEntry centres t Lh r R) ρ Y T j w
  have hentry : Y w (excStart (excEntry centres t Lh r R) ρ Y T j w) ∈ excEntry centres t Lh r R := by
    rcases hq with ⟨_, h⟩ | h
    · exact h
    · exact absurd h (not_le.2 hs)
  exact hole_at_stop hall hd B centres t ξ Lh r R hξ hcmp hd4 J hJ hLh hdr m0 hm0lo hm0hi hm0R hε hbig
    (excStart (excEntry centres t Lh r R) ρ Y T j)
    (excStart_stop (excEntry centres t Lh r R) ρ Y T hd j) w hs hentry hμ

end Atom

/-! ## 2. The numerical budget -/

section Budget

theorem tubeP_le_one (d : ℕ) (t ξ : ℝ) : tubeP d t ξ ≤ 1 := by
  unfold tubeP
  have h := tubeC0_le_one
  exact pow_le_one₀ (half_pos tubeC0_pos).le (by linarith)

theorem exp_neg_le_inv {a : ℝ} (ha : 0 < a) : Real.exp (-a) ≤ a⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ ha (by linarith [Real.add_one_le_exp a])

theorem exists_nat_rpow_ge {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C ≤ (n : ℝ) ^ a := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_ge_atTop C)
  exact ⟨N, hN⟩

/-- The choice of the entrance distance `Lh`: depends only on `d`, the number `J` of centres and `p`. -/
theorem exists_Lh (d J : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ Lh : ℝ, 500 ≤ Lh ∧ 2253 * (J : ℝ) * (d : ℝ) ^ 2 ≤ Lh * p ∧
      6400 * (J : ℝ) * cHit d ≤ Lh * p := by
  have h1 : 0 ≤ 2253 * (J : ℝ) * (d : ℝ) ^ 2 / p := div_nonneg (by positivity) hp.le
  have h2 : 0 ≤ 6400 * (J : ℝ) * cHit d / p :=
    div_nonneg (mul_nonneg (by positivity) (cHit_nonneg d)) hp.le
  refine ⟨500 + 2253 * (J : ℝ) * (d : ℝ) ^ 2 / p + 6400 * (J : ℝ) * cHit d / p, by linarith, ?_, ?_⟩
  · have h3 : 2253 * (J : ℝ) * (d : ℝ) ^ 2 / p ≤
        500 + 2253 * (J : ℝ) * (d : ℝ) ^ 2 / p + 6400 * (J : ℝ) * cHit d / p := by linarith
    rwa [div_le_iff₀ hp] at h3
  · have h3 : 6400 * (J : ℝ) * cHit d / p ≤
        500 + 2253 * (J : ℝ) * (d : ℝ) ^ 2 / p + 6400 * (J : ℝ) * cHit d / p := by linarith
    rwa [div_le_iff₀ hp] at h3

/-- The exponential term of `qHole`. -/
theorem term_exp {d J : ℕ} (hd : 1 ≤ d) {p Lh : ℝ} (hp : 0 < p) (hLh : 0 < Lh)
    (h : 2253 * (J : ℝ) * (d : ℝ) ^ 2 ≤ Lh * p) :
    (J : ℝ) * (2 * d * Real.exp (-(5 * Lh / (88 * d)))) ≤ p / 64 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : 0 < 5 * Lh / (88 * (d : ℝ)) :=
    div_pos (mul_pos (by norm_num) hLh) (mul_pos (by norm_num) hd0)
  have h1 := exp_neg_le_inv ha
  have h2 : (5 * Lh / (88 * (d : ℝ)))⁻¹ = 88 * d * (5 * Lh)⁻¹ := by
    rw [inv_div, div_eq_mul_inv]
  rw [h2] at h1
  have h5 : 0 < 5 * Lh := mul_pos (by norm_num) hLh
  have hu : (5 * Lh)⁻¹ * (5 * Lh) = 1 := inv_mul_cancel₀ h5.ne'
  have hu0 : 0 < (5 * Lh)⁻¹ := inv_pos.2 h5
  generalize (5 * Lh)⁻¹ = u at hu hu0 h1
  have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
  have h3 : (J : ℝ) * (2 * d * Real.exp (-(5 * Lh / (88 * d)))) ≤ (J : ℝ) * (2 * d * (88 * d * u)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hJ
  have h6 := mul_le_mul_of_nonneg_right h hu0.le
  have h7 : Lh * p * u = p / 5 := by linear_combination (p / 5) * hu
  refine h3.trans ?_
  linarith

/-- The `100/Lh` term of `qHole`. -/
theorem term_hit {d J : ℕ} {p Lh : ℝ} (_hp : 0 < p) (hLh : 0 < Lh)
    (h : 6400 * (J : ℝ) * cHit d ≤ Lh * p) :
    (J : ℝ) * (cHit d * (100 / Lh)) ≤ p / 64 := by
  have hu : Lh⁻¹ * Lh = 1 := inv_mul_cancel₀ hLh.ne'
  have hu0 : 0 < Lh⁻¹ := inv_pos.2 hLh
  rw [div_eq_mul_inv (100 : ℝ) Lh]
  generalize Lh⁻¹ = u at hu hu0 ⊢
  have h6 := mul_le_mul_of_nonneg_right h hu0.le
  have h7 : Lh * p * u = p := by linear_combination p * hu
  linarith

/-- **The choice of `Lh` and `r0`, and of `m0` for each `r ≥ r0`.**  `qHole ≤ p/16`. -/
theorem budget_choice (d J : ℕ) (hd : 4 ≤ d) {p : ℝ} (hp : 0 < p) :
    ∃ Lh : ℝ, 500 ≤ Lh ∧ ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r →
      d ≤ r ∧ ∃ m0 : ℕ, Lh * (r : ℝ) ^ 2 ≤ m0 ∧ (m0 : ℝ) ≤ 2 * Lh * (r : ℝ) ^ 2 ∧
        (m0 : ℝ) ^ (0.492 : ℝ) ≤ r ∧ (40 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ) ∧
        qHole d J Lh m0 ≤ p / 16 := by
  obtain ⟨Lh, hL500, hL1, hL2⟩ := exists_Lh d J hp
  have hLpos : 0 < Lh := by linarith
  have hd1 : 1 ≤ d := by omega
  obtain ⟨N1, hN1⟩ := exists_nat_rpow_ge (a := 0.016) (by norm_num)
    (max 40 (32 * (3 + 4 * (J : ℝ) * cHit d * cTheta) / p))
  obtain ⟨N2, hN2⟩ := exists_nat_rpow_ge (a := 0.016) (by norm_num) ((2 * Lh) ^ (0.492 : ℝ))
  refine ⟨Lh, hL500, max (max N1 N2) d, fun r hr => ?_⟩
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

/-- `(2R²)^{-6} ≤ p/16` for all large `R`. -/
theorem tail_small {p : ℝ} (hp : 0 < p) :
    ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) ≤ p / 16 := by
  refine ⟨⌈16 / p⌉₊ + 1, fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hRc : 16 / p ≤ (R : ℝ) := by
    have h1 : 16 / p ≤ (⌈16 / p⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈16 / p⌉₊ : ℝ) ≤ R := by exact_mod_cast (by omega : ⌈16 / p⌉₊ ≤ R)
    linarith
  have hX : ((2 * R ^ 2 : ℕ) : ℝ) = 2 * (R : ℝ) ^ 2 := by simp
  rw [hX]
  have hX1 : (1 : ℝ) ≤ 2 * (R : ℝ) ^ 2 := by nlinarith
  have hXpos : (0 : ℝ) < 2 * (R : ℝ) ^ 2 := by linarith
  rw [rpow_neg_six _ hXpos]
  have h5 : 1 ≤ (2 * (R : ℝ) ^ 2) ^ 5 := one_le_pow₀ hX1
  have h6 : (2 * (R : ℝ) ^ 2) ≤ (2 * (R : ℝ) ^ 2) ^ 6 := by
    calc 2 * (R : ℝ) ^ 2 = 2 * (R : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ 2 * (R : ℝ) ^ 2 * (2 * (R : ℝ) ^ 2) ^ 5 := mul_le_mul_of_nonneg_left h5 hXpos.le
      _ = (2 * (R : ℝ) ^ 2) ^ 6 := by ring
  have h7 : 1 / (2 * (R : ℝ) ^ 2) ^ 6 ≤ 1 / (2 * (R : ℝ) ^ 2) := one_div_le_one_div_of_le hXpos h6
  have h8 : 16 ≤ (R : ℝ) * p := by
    have := (div_le_iff₀ hp).1 hRc
    linarith
  have h9 : 1 / (2 * (R : ℝ) ^ 2) ≤ p / 16 := by
    rw [div_le_iff₀ hXpos]
    nlinarith [mul_nonneg hp.le (mul_nonneg (by linarith : (0 : ℝ) ≤ R) (by linarith : (0 : ℝ) ≤ (R : ℝ) - 1))]
  exact h7.trans h9

/-- The numerical side conditions of the hole bound and of the budget, for one scale pair `(r, R)`. -/
structure HoleParams (d J : ℕ) (Lh : ℝ) (r R m0 : ℕ) (p : ℝ) : Prop where
  Lh500 : 500 ≤ Lh
  dr : d ≤ r
  rR : r ≤ R
  lo : Lh * (r : ℝ) ^ 2 ≤ m0
  hi : (m0 : ℝ) ≤ 2 * Lh * (r : ℝ) ^ 2
  m0R : m0 ≤ 2 * R ^ 2
  eps : (m0 : ℝ) ^ (0.492 : ℝ) ≤ r
  big : (40 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ)
  hole : qHole d J Lh m0 ≤ p / 16
  tail : ((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) ≤ p / 16

/-- **The scale thresholds.**  `Lh` depends only on `(d, J, p)`; then `r0`; then, for each `r ≥ r0`, `R0`.
For every `R ≥ R0` (and `R ≥ R1`) there is `m0` with all conditions of `HoleParams`. -/
theorem exists_holeParams (d J : ℕ) (hd : 4 ≤ d) (R1 : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ Lh : ℝ, 500 ≤ Lh ∧ ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → ∃ R0 : ℕ, ∀ R : ℕ, R0 ≤ R →
      R1 ≤ R ∧ ∃ m0 : ℕ, HoleParams d J Lh r R m0 p := by
  obtain ⟨Lh, hL500, r0, hr0⟩ := budget_choice d J hd hp
  obtain ⟨N3, hN3⟩ := tail_small hp
  refine ⟨Lh, hL500, r0, fun r hr => ?_⟩
  obtain ⟨hdr, m0, hlo, hhi, heps, hbig, hq⟩ := hr0 r hr
  refine ⟨max (max (r * ⌈Lh⌉₊) N3) R1, fun R hR => ⟨?_, m0, ?_⟩⟩
  · exact le_trans (le_max_right _ _) hR
  have hRa : r * ⌈Lh⌉₊ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hRb : N3 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hLpos : 0 < Lh := by linarith
  have hceil : 1 ≤ ⌈Lh⌉₊ := Nat.ceil_pos.2 hLpos
  have hrR : r ≤ R := by
    have : r ≤ r * ⌈Lh⌉₊ := by
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * ⌈Lh⌉₊ := Nat.mul_le_mul_left r hceil
    exact le_trans this hRa
  have hr0' : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hRr : (r : ℝ) * Lh ≤ R := by
    have h1 : ((r * ⌈Lh⌉₊ : ℕ) : ℝ) ≤ R := by exact_mod_cast hRa
    push_cast at h1
    have h2 : (r : ℝ) * Lh ≤ (r : ℝ) * ⌈Lh⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil Lh) hr0'
    linarith
  have hsq1 : ((r : ℝ) * Lh) ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (mul_nonneg hr0' hLpos.le) hRr 2
  have hsq2 : Lh * (r : ℝ) ^ 2 ≤ ((r : ℝ) * Lh) ^ 2 := by
    have h3 : 0 ≤ (r : ℝ) ^ 2 * Lh * (Lh - 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg (r : ℝ)) hLpos.le) (by linarith)
    nlinarith [h3]
  have hm0R : m0 ≤ 2 * R ^ 2 := by
    have h4 : (m0 : ℝ) ≤ ((2 * R ^ 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h4
  exact ⟨hL500, hdr, hrR, hlo, hhi, hm0R, heps, hbig, hq, hN3 R hRb⟩

/-- The scale thresholds for the tube probability `p = tubeP d t ξ`, together with `tubeR0 d t ξ ≤ R`. -/
theorem hole_budget_exists (d J : ℕ) (hd4 : 4 ≤ d) (t ξ : ℝ) :
    ∃ Lh : ℝ, 500 ≤ Lh ∧ ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → ∃ R0 : ℕ, ∀ R : ℕ, R0 ≤ R →
      tubeR0 d t ξ ≤ R ∧ ∃ m0 : ℕ, HoleParams d J Lh r R m0 (tubeP d t ξ) :=
  exists_holeParams d J hd4 (tubeR0 d t ξ) (tubeP_pos d t ξ)

/-- Every set of policy words is measurable under the finite label and type
assumptions used by the marked policy comparison. -/
theorem policyWord_measurableSet {I L : Type*} [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (n : ℕ)
    (S : Set (Fin n → Rows I L)) : MeasurableSet S :=
  S.to_countable.measurableSet

/-- For each fixed positive tube width, the tracking error fits inside the
tube at all sufficiently large radii. -/
theorem tubeTrackingScale {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ R0 : ℕ, ∀ R : ℕ, R0 ≤ R →
      ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8 := by
  obtain ⟨N, hN⟩ := exists_nat_rpow_ge (a := 0.016) (by norm_num)
    (8 * (2 : ℝ) ^ (0.492 : ℝ) / ξ)
  refine ⟨max 1 N, fun R hR => ?_⟩
  have hpos : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_left _ _).trans hR))
  have hcoeff := (div_le_iff₀ hξ).1 (hN R ((le_max_right _ _).trans hR))
  have hmul := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hpos.le (0.984 : ℝ))
  have hid : (R : ℝ) ^ (0.016 : ℝ) * (R : ℝ) ^ (0.984 : ℝ) = R := by
    rw [← Real.rpow_add hpos]
    norm_num
  push_cast
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  rw [show ((2 : ℕ) : ℝ) * (0.492 : ℝ) = 0.984 by norm_num]
  calc (2 : ℝ) ^ (0.492 : ℝ) * (R : ℝ) ^ (0.984 : ℝ) ≤
      ξ * ((R : ℝ) ^ (0.016 : ℝ) * (R : ℝ) ^ (0.984 : ℝ)) / 8 := by linarith only [hmul]
    _ = ξ * R / 8 := by rw [hid]

/-- The numerical budget along the manuscript's prescribed inner radius.
The entrance distance and the outer threshold are chosen before the radius. -/
theorem hole_budget_at_rScale (d J : ℕ) (hd : 4 ≤ d) (t ξ : ℝ) (hξ : 0 < ξ) :
    ∃ Lh : ℝ, 500 ≤ Lh ∧ ∃ R0 : ℕ, ∀ R : ℕ, R0 ≤ R →
      tubeR0 d t ξ ≤ R ∧ ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8 ∧
        ∃ m0 : ℕ, HoleParams d J Lh (rScale d R) R m0 (tubeP d t ξ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨Lh, hL, r0, hb⟩ := budget_choice d J hd (tubeP_pos d t ξ)
  obtain ⟨N, hN⟩ := exists_nat_rpow_ge (eta_pos hd1) (r0 : ℝ)
  obtain ⟨M, hM⟩ := tail_small (tubeP_pos d t ξ)
  obtain ⟨S, hS⟩ := tubeTrackingScale hξ
  refine ⟨Lh, hL, max (max N M) (max (max S (tubeR0 d t ξ)) ⌈4 * Lh⌉₊), ?_⟩
  intro R hR
  have hceil : ⌈4 * Lh⌉₊ ≤ R := by omega
  have hlarge : 4 * Lh ≤ (R : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hr0 : r0 ≤ rScale d R := by
    exact_mod_cast (hN R (by omega)).trans (Nat.le_ceil ((R : ℝ) ^ eta d))
  obtain ⟨hdr, m0, hlo, hhi, he, hbig, hq⟩ := hb _ hr0
  have hr : (rScale d R : ℝ) ≤ 2 * Real.sqrt R := by
    rw [Real.sqrt_eq_rpow]
    exact (rScale_le hd1 hR1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [eta_le hd1])) (by norm_num))
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (rScale d R) : (0 : ℝ) ≤ _) hr 2
  have hr2 : (rScale d R : ℝ) ^ 2 ≤ 4 * R := by
    nlinarith only [hsq, Real.sq_sqrt (Nat.cast_nonneg R)]
  have hrR : rScale d R ≤ R := by
    by_contra! h
    have hl : (R : ℝ) < rScale d R := by exact_mod_cast h
    have hs := pow_lt_pow_left₀ hl (Nat.cast_nonneg R) (by decide : (2 : ℕ) ≠ 0)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ R by positivity) (show (0 : ℝ) ≤ (R : ℝ) - 4 by linarith)]
  have hm : m0 ≤ 2 * R ^ 2 := by
    have haux := mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg R)
    have hreal : (m0 : ℝ) ≤ 2 * (R : ℝ) ^ 2 := by
      linarith only [hhi, mul_le_mul_of_nonneg_left hr2 (show 0 ≤ 2 * Lh by linarith), haux]
    exact_mod_cast hreal
  exact ⟨by omega, hS R (by omega), m0, hL, hdr, hrR, hlo, hhi, hm, he, hbig, hq, hM R (by omega)⟩

end Budget

/-! ## 3. The excursion consumer with the hole probability supplied -/

section Export

variable {d : ℕ} {I L : Type*} [MeasurableSpace L]

/-- **`policy_excursion_inputs_tube_of_window_tests` with the hole probability proved.**

With `p = tubeP d t ξ`: `κ = p/2`, `q = p/16`, so that `κ + 4((2R²)^{-6} + q) ≤ p` follows from
`HoleParams.tail` and the hole bound `qHole ≤ p/16` (`HoleParams.hole`).  Remaining hypotheses:
`hall` (all sets of the finite policy space are measurable), `StoppedOccupationComparison` for the region
`excRegion` (consumer `cmp_of_offsetRetry`; input `PolicyOffsetRetry` open), `centres.card ≤ J`, `4 ≤ d`,
and the scale condition `hε`. -/
theorem policy_excursion_inputs_tube_of_window_tests_hole {Ξ : Type*} [MeasurableSpace Ξ]
    (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (Cv Kc : ℝ)
    (count : ℕ) (lat : Set (Cell d)) (hCv : 0 ≤ Cv) (J : ℕ) (hd4 : 4 ≤ d) :
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (policy : CoverPolicy T i R N c C)
      (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) (B : OccupationBrownian d Ξ)
      (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh D Clog : ℝ) (r m0 : ℕ),
      centres.card ≤ J → 0 < ξ → ξ ≤ 1 → tubeR0 d t ξ ≤ R →
      HoleParams d J Lh r R m0 (tubeP d t ξ) →
      ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8 →
      (∀ S : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L), MeasurableSet S) →
      StoppedOccupationComparison μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
        (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
          (policyHorizon T i R N c C policy) centres)
        (excRegion centres t ξ r R) r R B →
      ∃ (exc : OccupationTrials μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
          (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
            (policyHorizon T i R N c C policy) centres)
          (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B (tubeP d t ξ / 2))
        (Nn : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
        (visits : ℕ → (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℝ),
        (∀ n w, n < Nn w →
          (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
            (∑ j ∈ Finset.range n, visits j w) + 2 * (R : ℝ) ^ 2) ∧
        (∀ n w, n < Nn w →
          (∑ j ∈ Finset.range n, visits j w) ≤ (R : ℝ) ^ 2 * ((Cv + 1) * Real.log R)) := by
  intro C policy μ B centres t ξ Lh D Clog r m0 hcard hξ hξ1 hR0 hP hε hall hcmp
  have hp := tubeP_pos d t ξ
  have hR2 : 2 ≤ R := by
    have h1 := hP.dr
    have h2 := hP.rR
    omega
  have hd := policyHistData T i R N c C policy ⟨t, ξ, Lh, D, Clog, r, R⟩ centres
  have hhole : HoleMassFirst μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
      (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
        (policyHorizon T i R N c C policy) centres)
      centres r R (excRegion centres t ξ r R) (excEntry centres t Lh r R) ((t + ξ / 2) * R)
      (tubeP d t ξ / 16) := by
    intro j w hμ hs
    exact (holeMassFirst_of_comparison hall hd B centres t ξ Lh ((t + ξ / 2) * R) r R hξ.le hcmp hd4 J
      hcard hP.Lh500 hP.dr m0 hP.lo hP.hi hP.m0R hP.eps hP.big j w hμ hs).trans hP.hole
  have hbudget : tubeP d t ξ / 2 + 4 * (((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) + tubeP d t ξ / 16) ≤
      tubeP d t ξ := by
    have := hP.tail
    linarith
  exact policy_excursion_inputs_tube_of_window_tests_first T i R N c Cv Kc count lat hCv hR2 policy μ B
    centres t ξ Lh D Clog (tubeP d t ξ / 2) (tubeP d t ξ / 16) r (by omega) hR0 hP.rR hξ hξ1
    (by linarith [hP.Lh500]) (by linarith [tubeP_le_one d t ξ]) hε hhole hbudget

/-- On finite policy words, first choose the entrance distance and inner scale
threshold. For each admissible inner radius choose the outer threshold.
These choices work for every policy and every family of at most J centres. -/
theorem policy_excursion_inputs_tube_at_scales [Fintype I] [Fintype L] [MeasurableSingletonClass L]
    {Ξ : Type*} [MeasurableSpace Ξ] (J : ℕ) (hd4 : 4 ≤ d) (t ξ : ℝ)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ Lh : ℝ, 500 ≤ Lh ∧ ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → ∃ R0 : ℕ, ∀ R : ℕ, R0 ≤ R →
    ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (Cv Kc : ℝ)
      (count : ℕ) (lat : Set (Cell d)), 0 ≤ Cv →
      let C := policyWindowTests R c Cv Kc count lat
      ∀ (policy : CoverPolicy T i R N c C)
        (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) (B : OccupationBrownian d Ξ)
        (centres : Finset (EuclideanSpace ℝ (Fin d))) (D Clog : ℝ), centres.card ≤ J →
      StoppedOccupationComparison μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
        (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
          (policyHorizon T i R N c C policy) centres)
        (excRegion centres t ξ r R) r R B →
      ∃ (exc : OccupationTrials μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
          (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
            (policyHorizon T i R N c C policy) centres)
          (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B (tubeP d t ξ / 2))
        (Nn : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
        (visits : ℕ → (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℝ),
        (∀ n w, n < Nn w →
          (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
            (∑ j ∈ Finset.range n, visits j w) + 2 * (R : ℝ) ^ 2) ∧
        (∀ n w, n < Nn w →
          (∑ j ∈ Finset.range n, visits j w) ≤ (R : ℝ) ^ 2 * ((Cv + 1) * Real.log R)) := by
  obtain ⟨Lh, hL, r0, hrs⟩ := hole_budget_exists d J hd4 t ξ
  obtain ⟨Rε, ht⟩ := tubeTrackingScale hξ
  refine ⟨Lh, hL, r0, fun r hr => ?_⟩
  obtain ⟨R1, hR1⟩ := hrs r hr
  refine ⟨max R1 Rε, ?_⟩
  intro R hR T i N c Cv Kc count lat hCv C policy μ B centres D Clog hcard hcmp
  obtain ⟨hTube, m0, hP⟩ := hR1 R ((le_max_left _ _).trans hR)
  exact policy_excursion_inputs_tube_of_window_tests_hole T i R N c Cv Kc count lat hCv J hd4
    policy μ B centres t ξ Lh D Clog r m0 hcard hξ hξ1 hTube hP
    (ht R ((le_max_right _ _).trans hR)) (policyWord_measurableSet _) hcmp

end Export

#print axioms hole_at_stop
#print axioms holeMassFirst_of_comparison
#print axioms tubeP_le_one
#print axioms budget_choice
#print axioms tail_small
#print axioms exists_holeParams
#print axioms hole_budget_exists
#print axioms policy_excursion_inputs_tube_of_window_tests_hole

end ORRW.Theorem11.Coupling
