/-
  Task 64, part 3.  The conditional hole-hit bound at one entrance atom.

  Setting (one atom).  `ν` is the conditional law of the walk given the observed history of an excursion
  start `s`; all walks of the atom sit at the same point `x` at tick `s`; every centre is farther than
  `Lh · r` from `x`.  For each `m ∈ [r², 4R²]` there is a coupling `π_m` of `ν` with the Brownian law `B`, failing
  with mass `≤ m^{-6}`, off which the walk tracks `x + B` up to `m^{0.492}` until the first exit of the region
  (this is exactly the content of `StoppedOccupationComparison` at the atom; see `AtomCoupling`).

  Bound (`hole_atom_bound`): with `m0 ∈ [Lh r², 2 Lh r²]`, `Lh ≥ 500`, `d ≤ r`, `m0 ≤ 2R²`,
  `m0^{0.492} ≤ r`, `40 ≤ m0^{0.016}`, and `J ≥ #centres`,
      `ν(excHoleFirst centres r Y T region s (2R²))
          ≤ qHole d J Lh m0
          := 3 m0^{-6} + J · ( 2d e^{-5 Lh/(88 d)} + cHit d · (100/Lh + 4 cθ m0^{-0.016}) )`.
  The time range `0 ≤ i ≤ 2R²` is covered by `[0, m0]` (one comparison of length `m0`, maximal tail of `B`)
  and the dyadic windows `[m0 2^j, m0 2^{j+1}]` (comparison of length `m_j = m0 2^{j+1} ∈ [r², 4R²]`, window-hit
  bound `window_hit` for the ball of radius `5r + m_j^{0.492}`); the failure masses `m_j^{-6}` are summed with the
  Brownian probabilities, over the finite list of centres.

  
-/
import BrownianWindowHit
import ExcHoleFirst

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

/-! ## 1. Numerical helpers -/

section Numerics

theorem lt_two_pow' : ∀ j : ℕ, j < 2 ^ j
  | 0 => by norm_num
  | j + 1 => by
    have := lt_two_pow' j
    rw [pow_succ]
    omega

theorem rpow_neg_six (x : ℝ) (hx : 0 < x) : x ^ (-6 : ℝ) = 1 / x ^ 6 := by
  rw [Real.rpow_neg hx.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

/-- `(m^{0.492})² = m · m^{-0.016}`. -/
theorem eps_sq (m : ℕ) (hm : 0 < m) :
    ((m : ℝ) ^ (0.492 : ℝ)) ^ 2 = (m : ℝ) * (m : ℝ) ^ (-0.016 : ℝ) := by
  have hpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  have h : (0.492 : ℝ) * ((2 : ℕ) : ℝ) = 1 + (-0.016) := by norm_num
  rw [h, Real.rpow_add hpos, Real.rpow_one]

/-- `θ = 2^{-0.016} ∈ (0,1)`. -/
noncomputable def theta : ℝ := (2 : ℝ) ^ (-0.016 : ℝ)

theorem theta_pos : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _

theorem theta_lt_one : theta < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- The constant `cθ = 1/(1 − θ)` of the geometric sum of the `m^{-0.016}` terms. -/
noncomputable def cTheta : ℝ := (1 - theta)⁻¹

theorem cTheta_pos : 0 < cTheta := inv_pos.2 (sub_pos.2 theta_lt_one)

theorem geom_theta (n : ℕ) : ∑ j ∈ Finset.range n, theta ^ j ≤ cTheta := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) theta_pos.le theta_lt_one
  rw [← Finset.range_eq_Ico] at h
  rw [cTheta]
  simpa [div_eq_mul_inv] using h

/-- `(m0 · 2^{j+1})^{-6} ≤ m0^{-6} · (1/2)^j`. -/
theorem m6_le (m0 j : ℕ) (hm0 : 0 < m0) :
    ((m0 * 2 ^ (j + 1) : ℕ) : ℝ) ^ (-6 : ℝ) ≤ (m0 : ℝ) ^ (-6 : ℝ) * (1 / 2) ^ j := by
  have hm : (0 : ℝ) < m0 := Nat.cast_pos.2 hm0
  have h2 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.mul_rpow hm.le h2.le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hm.le _)
  have h3 : (2 : ℝ) ^ j ≤ (2 ^ (j + 1)) ^ 6 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [rpow_neg_six _ h2, one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) h3

/-- `(m0 · 2^{j+1})^{-0.016} ≤ m0^{-0.016} · θ^j`. -/
theorem m016_le (m0 j : ℕ) (hm0 : 0 < m0) :
    ((m0 * 2 ^ (j + 1) : ℕ) : ℝ) ^ (-0.016 : ℝ) ≤ (m0 : ℝ) ^ (-0.016 : ℝ) * theta ^ j := by
  have hm : (0 : ℝ) < m0 := Nat.cast_pos.2 hm0
  have h2 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.mul_rpow hm.le h2.le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hm.le _)
  have e : ((2 : ℝ) ^ (j + 1)) ^ (-0.016 : ℝ) = theta ^ (j + 1) :=
    (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) (-0.016 : ℝ) (j + 1)).symm
  rw [e, pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg theta_pos.le j) theta_lt_one.le

end Numerics

/-! ## 2. The hole bound as a function of the parameters -/

/-- The explicit hole probability: `J` centres, entrance distance `Lh · r`, first comparison length `m0`. -/
noncomputable def qHole (d J : ℕ) (Lh : ℝ) (m0 : ℕ) : ℝ :=
  3 * (m0 : ℝ) ^ (-6 : ℝ) + (J : ℝ) * (2 * d * Real.exp (-(5 * Lh / (88 * d))) +
    cHit d * (100 / Lh + 4 * cTheta * (m0 : ℝ) ^ (-0.016 : ℝ)))

/-! ## 3. Coupling transfer -/

section Transfer

variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- One coupling: `ν(G) ≤ π(F) + P_B(A)` when off `F` the walk event `G` forces the Brownian event `A`. -/
theorem coupling_transfer {ν : Measure Ω} (B : OccupationBrownian d Ξ) (π : Measure (Ω × Ξ))
    [IsProbabilityMeasure π] (hfst : MeasurePreserving Prod.fst π ν)
    (hsnd : MeasurePreserving Prod.snd π B.law) (F : Set (Ω × Ξ)) (G : Set Ω) (A : Set Ξ)
    (hGm : MeasurableSet G) (hAm : MeasurableSet A)
    (hGA : ∀ p : Ω × Ξ, p ∉ F → p.1 ∈ G → p.2 ∈ A) :
    ν.real G ≤ π.real F + B.law.real A := by
  have h1 : π (Prod.fst ⁻¹' G) = ν G := hfst.measure_preimage hGm.nullMeasurableSet
  have h2 : π (Prod.snd ⁻¹' A) = B.law A := hsnd.measure_preimage hAm.nullMeasurableSet
  have hsub : Prod.fst ⁻¹' G ⊆ F ∪ Prod.snd ⁻¹' A := by
    intro p hp
    by_cases hpF : p ∈ F
    · exact Or.inl hpF
    · exact Or.inr (hGA p hpF hp)
  have h3 : π.real (Prod.fst ⁻¹' G) ≤ π.real F + π.real (Prod.snd ⁻¹' A) :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have e1 : π.real (Prod.fst ⁻¹' G) = ν.real G := by
    rw [measureReal_def, measureReal_def, h1]
  have e2 : π.real (Prod.snd ⁻¹' A) = B.law.real A := by
    rw [measureReal_def, measureReal_def, h2]
  rw [← e1, ← e2]
  exact h3

/-- The comparison data at one atom: this is the conclusion of `StoppedOccupationComparison` for the start tick
`s` and the atom with conditional law `ν`. -/
def AtomCoupling (ν : Measure Ω) (B : OccupationBrownian d Ξ)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (region : Set (EuclideanSpace ℝ (Fin d)))
    (s r R : ℕ) : Prop :=
  ∀ m, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 →
    ∃ π : Measure (Ω × Ξ), IsProbabilityMeasure π ∧ MeasurePreserving Prod.fst π ν ∧
      MeasurePreserving Prod.snd π B.law ∧
      ∃ F : Set (Ω × Ξ), MeasurableSet F ∧ π.real F ≤ (m : ℝ) ^ (-6 : ℝ) ∧
        ∀ p ∉ F, tracksUntil B Y T region s m p.1 p.2

/-- The walk event: hit of a `5r`-ball at a window tick `i ∈ [lo, hi]`, earlier ticks of the window in `region`. -/
def HitSet (centres : Finset (EuclideanSpace ℝ (Fin d))) (r : ℕ)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (region : Set (EuclideanSpace ℝ (Fin d)))
    (s lo hi : ℕ) : Set Ω :=
  {v | ∃ i : ℕ, lo ≤ i ∧ i ≤ hi ∧ s + i < T v ∧ (∀ k < i, Y v (s + k) ∈ region) ∧
    ∃ u ∈ centres, dist (Y v (s + i)) u ≤ 5 * (r : ℝ)}

omit [MeasurableSpace Ω] in
theorem excHoleFirst_eq_HitSet (centres : Finset (EuclideanSpace ℝ (Fin d))) (r : ℕ)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (region : Set (EuclideanSpace ℝ (Fin d)))
    (s m : ℕ) : excHoleFirst centres r Y T region s m = HitSet centres r Y T region s 0 m := by
  ext v
  constructor
  · rintro ⟨i, him, hlt, hreg, u, hu, hd⟩
    exact ⟨i, Nat.zero_le _, him, hlt, hreg, u, hu, hd⟩
  · rintro ⟨i, _, him, hlt, hreg, u, hu, hd⟩
    exact ⟨i, him, hlt, hreg, u, hu, hd⟩

/-- The Brownian window event. -/
def winEv (B : OccupationBrownian d Ξ) (lo hi : ℕ) (c : EuclideanSpace ℝ (Fin d)) (β : ℝ) : Set Ξ :=
  {b | ∃ i : ℕ, lo ≤ i ∧ i ≤ hi ∧ ‖B.path (i : ℝ) b - c‖ ≤ β}

theorem measurableSet_winEv (B : OccupationBrownian d Ξ) (lo hi : ℕ) (c : EuclideanSpace ℝ (Fin d))
    (β : ℝ) : MeasurableSet (winEv B lo hi c β) := by
  have e : winEv B lo hi c β = ⋃ i ∈ Finset.Icc lo hi, {b | ‖B.path (i : ℝ) b - c‖ ≤ β} := by
    ext b
    simp only [winEv, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    constructor
    · rintro ⟨i, h1, h2, h3⟩
      exact ⟨i, ⟨h1, h2⟩, h3⟩
    · rintro ⟨i, ⟨h1, h2⟩, h3⟩
      exact ⟨i, h1, h2, h3⟩
  rw [e]
  refine Finset.measurableSet_biUnion _ (fun i _ => ?_)
  exact measurableSet_le (measurable_norm.comp ((B.measurablePath _).sub measurable_const))
    measurable_const

/-- **One window of one comparison.**  If `hi ≤ m`, `r² ≤ m ≤ 4R²`, then the conditional probability of the walk
window event is at most `m^{-6}` plus the Brownian probabilities of the shifted centres. -/
theorem phase_transfer (hall : ∀ S : Set Ω, MeasurableSet S) {ν : Measure Ω}
    (B : OccupationBrownian d Ξ) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (region : Set (EuclideanSpace ℝ (Fin d))) (s r R : ℕ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (Eset : Set Ω)
    (hx : ∀ v ∈ Eset, Y v s = x) (hcoup : AtomCoupling ν B Y T region s r R)
    (lo hi m : ℕ) (hm1 : r ^ 2 ≤ m) (hm2 : m ≤ 4 * R ^ 2) (him : hi ≤ m) :
    ν.real (Eset ∩ HitSet centres r Y T region s lo hi) ≤ (m : ℝ) ^ (-6 : ℝ) +
      ∑ u ∈ centres, B.law.real
        (winEv B lo hi (u - x) (5 * (r : ℝ) + (m : ℝ) ^ (0.492 : ℝ))) := by
  obtain ⟨π, hπ, hfst, hsnd, F, hFm, hF, htr⟩ := hcoup m hm1 hm2
  haveI := B.probability
  haveI := hπ
  have hAm : MeasurableSet (⋃ u ∈ centres, winEv B lo hi (u - x) (5 * (r : ℝ) + (m : ℝ) ^ (0.492 : ℝ))) :=
    Finset.measurableSet_biUnion _ (fun u _ => measurableSet_winEv B _ _ _ _)
  have key := coupling_transfer B π hfst hsnd F (Eset ∩ HitSet centres r Y T region s lo hi)
    (⋃ u ∈ centres, winEv B lo hi (u - x) (5 * (r : ℝ) + (m : ℝ) ^ (0.492 : ℝ))) (hall _) hAm
    (by
      intro p hpF hpG
      obtain ⟨hE, i, hlo, hhi, hlt, hreg, u, hu, hd5⟩ := hpG
      have hmi : i ≤ m := le_trans hhi him
      have htrack := htr p hpF i hmi (by omega) hreg
      rw [hx p.1 hE] at htrack
      simp only [Set.mem_iUnion, winEv, Set.mem_setOf_eq]
      refine ⟨u, hu, i, hlo, hhi, ?_⟩
      have e : B.path (i : ℝ) p.2 - (u - x) = (x + B.path (i : ℝ) p.2) - u := by abel
      rw [e, ← dist_eq_norm]
      have h1 : dist (x + B.path (i : ℝ) p.2) (Y p.1 (s + i)) ≤ (m : ℝ) ^ (0.492 : ℝ) := by
        rw [dist_comm]
        exact htrack
      calc dist (x + B.path (i : ℝ) p.2) u
          ≤ dist (x + B.path (i : ℝ) p.2) (Y p.1 (s + i)) + dist (Y p.1 (s + i)) u :=
            dist_triangle _ _ _
        _ ≤ 5 * (r : ℝ) + (m : ℝ) ^ (0.492 : ℝ) := by linarith)
  refine key.trans ?_
  have := measureReal_biUnion_finset_le (μ := B.law) centres
    (fun u => winEv B lo hi (u - x) (5 * (r : ℝ) + (m : ℝ) ^ (0.492 : ℝ)))
  linarith

end Transfer

/-! ## 4. The Brownian side of the phases -/

section Brownian

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- **Phase 0**: the first `m0` ticks, a centre at distance `> Lh · r`. -/
theorem phase0_brownian (B : OccupationBrownian d Ξ) (hd : 1 ≤ d) (r m0 : ℕ) {Lh : ℝ}
    (hLh : 12 ≤ Lh) (hr : 1 ≤ r) (hm0pos : 1 ≤ m0) (hm0 : (m0 : ℝ) ≤ 2 * Lh * (r : ℝ) ^ 2)
    (hε : (m0 : ℝ) ^ (0.492 : ℝ) ≤ r) (c : EuclideanSpace ℝ (Fin d)) (hc : Lh * r < ‖c‖) :
    B.law.real (winEv B 0 m0 c (5 * (r : ℝ) + (m0 : ℝ) ^ (0.492 : ℝ))) ≤
      2 * d * Real.exp (-(5 * Lh / (88 * d))) := by
  haveI := B.probability
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hm0R : (0 : ℝ) < m0 := by exact_mod_cast hm0pos
  have hsub : winEv B 0 m0 c (5 * (r : ℝ) + (m0 : ℝ) ^ (0.492 : ℝ)) ⊆
      ⋃ j ∈ Finset.range (m0 + 1), {w | Lh * r / 2 ≤ ‖B.path j w‖} := by
    rintro b ⟨i, _, him, hib⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_range]
    refine ⟨i, Nat.lt_succ_of_le him, ?_⟩
    have h1 : ‖c‖ ≤ ‖B.path (i : ℝ) b‖ + ‖B.path (i : ℝ) b - c‖ := by
      have := norm_sub_norm_le c (B.path (i : ℝ) b)
      have h2 : ‖c - B.path (i : ℝ) b‖ = ‖B.path (i : ℝ) b - c‖ := norm_sub_rev _ _
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hLh) hrpos.le]
  have hmax := integer_maximal_tail B hd m0 (Lh * r / 2)
    (div_nonneg (mul_nonneg (by linarith) hrpos.le) (by norm_num))
  refine (measureReal_mono hsub).trans (hmax.trans ?_)
  have hq : Lh / 8 ≤ (Lh * r / 2) ^ 2 / m0 := by
    rw [le_div_iff₀ hm0R]
    have := mul_le_mul_of_nonneg_left hm0 (by linarith : (0 : ℝ) ≤ Lh / 8)
    nlinarith [this]
  have hexp : 5 * Lh / (88 * d) ≤ (5 / (11 * (d : ℝ))) * ((Lh * r / 2) ^ 2 / m0) := by
    have h1 : (5 / (11 * (d : ℝ))) * (Lh / 8) ≤ (5 / (11 * (d : ℝ))) * ((Lh * r / 2) ^ 2 / m0) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 : (5 / (11 * (d : ℝ))) * (Lh / 8) = 5 * Lh / (88 * d) := by
      rw [div_mul_div_comm, show (11 * (d : ℝ) * 8) = 88 * d by ring]
    linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hexp)) (by positivity)

/-- **Phase `j`**: the window `[s, 2s]`, `s = m0 · 2^j`, comparison length `m = 2s`. -/
theorem phaseJ_brownian (B : OccupationBrownian d Ξ) (hd : 4 ≤ d) (r m0 j : ℕ) {Lh : ℝ}
    (hLh : 500 ≤ Lh) (hdr : d ≤ r) (hm0 : Lh * (r : ℝ) ^ 2 ≤ m0)
    (hbig : (40 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ)) (c : EuclideanSpace ℝ (Fin d)) :
    B.law.real (winEv B (m0 * 2 ^ j) (2 * (m0 * 2 ^ j)) c
        (5 * (r : ℝ) + ((2 * (m0 * 2 ^ j) : ℕ) : ℝ) ^ (0.492 : ℝ))) ≤
      cHit d * (50 * (r : ℝ) ^ 2 / ((m0 : ℝ) * 2 ^ j) +
        4 * ((2 * (m0 * 2 ^ j) : ℕ) : ℝ) ^ (-0.016 : ℝ)) := by
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (4 : ℝ) ≤ r := le_trans hdR (by exact_mod_cast hdr)
  have hr2 : (16 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hm0R : (8000 : ℝ) ≤ m0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hLh) (sub_nonneg.2 hr2)]
  set s : ℕ := m0 * 2 ^ j with hs
  have hsR : (s : ℝ) = (m0 : ℝ) * 2 ^ j := by rw [hs]; simp
  have hs1R : (m0 : ℝ) ≤ s := by
    rw [hsR]
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ m0)]
  have hspos : (0 : ℝ) < s := by linarith
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ s := by linarith
    exact_mod_cast this
  set m : ℕ := 2 * s with hm
  have hmR : (m : ℝ) = 2 * s := by rw [hm]; simp
  have hmpos : 0 < m := by omega
  set ε : ℝ := (m : ℝ) ^ (0.492 : ℝ)
  have hε0 : 0 ≤ ε := Real.rpow_nonneg (Nat.cast_nonneg m) _
  -- m^{-0.016} ≤ 1/40
  have hmneg : (m : ℝ) ^ (-0.016 : ℝ) ≤ 1 / 40 := by
    have h1 : (m0 : ℝ) ^ (0.016 : ℝ) ≤ (m : ℝ) ^ (0.016 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by rw [hmR]; linarith) (by norm_num)
    have h2 : (0 : ℝ) < (m : ℝ) ^ (0.016 : ℝ) := Real.rpow_pos_of_pos (by rw [hmR]; linarith) _
    rw [Real.rpow_neg (Nat.cast_nonneg m), one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hεsq : ε ^ 2 = (m : ℝ) * (m : ℝ) ^ (-0.016 : ℝ) := eps_sq m hmpos
  have hεsq' : ε ^ 2 ≤ (m : ℝ) / 40 := by
    rw [hεsq]
    have := mul_le_mul_of_nonneg_left hmneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  -- the window radius
  have hb3 : 3 * (d : ℝ) ≤ 5 * (r : ℝ) + ε := by
    have : (d : ℝ) ≤ r := by exact_mod_cast hdr
    linarith
  have hb5 : 5 * (5 * (r : ℝ) + ε) ^ 2 ≤ s := by
    have h1 : (5 * (r : ℝ) + ε) ^ 2 ≤ 50 * (r : ℝ) ^ 2 + 2 * ε ^ 2 := by
      nlinarith [sq_nonneg (5 * (r : ℝ) - ε)]
    have h2 : 250 * (r : ℝ) ^ 2 ≤ (s : ℝ) / 2 := by
      have : Lh * (r : ℝ) ^ 2 ≤ s := hm0.trans hs1R
      nlinarith [mul_nonneg (sub_nonneg.2 hLh) (sq_nonneg (r : ℝ))]
    have h3 : 10 * ε ^ 2 ≤ (s : ℝ) / 2 := by
      rw [hmR] at hεsq'
      linarith
    linarith [h1, h2, h3]
  have hwin := window_hit B hd s hs1 hb3 hb5 c
  have hfin : ((5 * (r : ℝ) + ε) ^ 2) / s ≤ 50 * (r : ℝ) ^ 2 / ((m0 : ℝ) * 2 ^ j) +
      4 * (m : ℝ) ^ (-0.016 : ℝ) := by
    rw [← hsR]
    rw [div_le_iff₀ hspos]
    have h1 : (5 * (r : ℝ) + ε) ^ 2 ≤ 50 * (r : ℝ) ^ 2 + 2 * ε ^ 2 := by
      nlinarith [sq_nonneg (5 * (r : ℝ) - ε)]
    have h3 : 50 * (r : ℝ) ^ 2 / (s : ℝ) * s = 50 * (r : ℝ) ^ 2 := div_mul_cancel₀ _ hspos.ne'
    have h4 : 2 * ε ^ 2 = 4 * (m : ℝ) ^ (-0.016 : ℝ) * s := by
      rw [hεsq, hmR]
      ring
    linarith [h1, h3, h4]
  calc B.law.real (winEv B s (2 * s) c (5 * (r : ℝ) + ε)) ≤ cHit d * ((5 * (r : ℝ) + ε) ^ 2 / s) := hwin
    _ ≤ cHit d * (50 * (r : ℝ) ^ 2 / ((m0 : ℝ) * 2 ^ j) + 4 * (m : ℝ) ^ (-0.016 : ℝ)) :=
        mul_le_mul_of_nonneg_left hfin (cHit_nonneg d)

end Brownian

/-! ## 5. The dyadic assembly -/

section Assembly

variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem dyadic_cover (m0 N i : ℕ) (hm0 : 1 ≤ m0) (hmi : m0 < i) (hiN : i ≤ N) :
    ∃ j, j < N ∧ m0 * 2 ^ j ≤ N ∧ m0 * 2 ^ j ≤ i ∧ i ≤ 2 * (m0 * 2 ^ j) := by
  have hex : ∃ j : ℕ, i ≤ m0 * 2 ^ (j + 1) := by
    refine ⟨i, ?_⟩
    have h1 := lt_two_pow' (i + 1)
    calc i ≤ i + 1 := Nat.le_succ i
      _ ≤ 2 ^ (i + 1) := h1.le
      _ ≤ m0 * 2 ^ (i + 1) := Nat.le_mul_of_pos_left _ hm0
  obtain ⟨j, hjspec, hjmin⟩ : ∃ j : ℕ, i ≤ m0 * 2 ^ (j + 1) ∧ ∀ k < j, ¬ i ≤ m0 * 2 ^ (k + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hlow : m0 * 2 ^ j ≤ i := by
    cases j with
    | zero => simpa using hmi.le
    | succ j' => exact (not_le.1 (hjmin j' (Nat.lt_succ_self j'))).le
  have hhigh : i ≤ 2 * (m0 * 2 ^ j) := by
    calc i ≤ m0 * 2 ^ (j + 1) := hjspec
      _ = 2 * (m0 * 2 ^ j) := by ring
  have hjN : m0 * 2 ^ j ≤ N := hlow.trans hiN
  exact ⟨j, (lt_two_pow' j).trans_le ((Nat.le_mul_of_pos_left _ hm0).trans hjN), hjN, hlow, hhigh⟩

theorem bnd_sum (n : ℕ) {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    ∑ j ∈ Finset.range n, (a * (1 / 2 : ℝ) ^ j + e * (b * (1 / 2 : ℝ) ^ j + c * theta ^ j)) ≤
      2 * a + e * (2 * b + c * cTheta) := by
  have h1 := sum_geometric_two_le n
  have h2 := geom_theta n
  have e1 : ∑ j ∈ Finset.range n, (a * (1 / 2 : ℝ) ^ j + e * (b * (1 / 2 : ℝ) ^ j + c * theta ^ j)) =
      a * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j + e * (b * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j +
        c * ∑ j ∈ Finset.range n, theta ^ j) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e1]
  have h3 : a * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j ≤ a * 2 := mul_le_mul_of_nonneg_left h1 ha
  have h4 : e * (b * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j + c * ∑ j ∈ Finset.range n, theta ^ j) ≤
      e * (b * 2 + c * cTheta) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hb)
      (mul_le_mul_of_nonneg_left h2 hc)) he
  have h5 : e * (b * 2 + c * cTheta) = e * (2 * b + c * cTheta) := by ring
  linarith

set_option maxHeartbeats 1300000 in
/-- **The hole bound at one atom.** -/
theorem hole_atom_bound_through (hall : ∀ S : Set Ω, MeasurableSet S) {ν : Measure Ω} [IsFiniteMeasure ν]
    (B : OccupationBrownian d Ξ) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (region : Set (EuclideanSpace ℝ (Fin d))) (s r R : ℕ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (Eset : Set Ω)
    (hx : ∀ v ∈ Eset, Y v s = x) (hE : ν.real Esetᶜ = 0) (hcoup : AtomCoupling ν B Y T region s r R)
    (hd : 4 ≤ d) (J : ℕ) (hJ : centres.card ≤ J) {Lh : ℝ} (hLh : 500 ≤ Lh) (hdr : d ≤ r)
    (m0 : ℕ) (hm0lo : Lh * (r : ℝ) ^ 2 ≤ m0) (hm0hi : (m0 : ℝ) ≤ 2 * Lh * (r : ℝ) ^ 2)
    (horizon : ℕ) (hm0R : m0 ≤ horizon) (hcap : horizon ≤ 4 * R ^ 2) (hε : (m0 : ℝ) ^ (0.492 : ℝ) ≤ r)
    (hbig : (40 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ)) (hxd : ∀ u ∈ centres, Lh * r < dist x u) :
    ν.real (excHoleFirst centres r Y T region s horizon) ≤ qHole d J Lh m0 := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (4 : ℝ) ≤ r := le_trans hdR (by exact_mod_cast hdr)
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hr2 : (16 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hm0big : (8000 : ℝ) ≤ m0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hLh) (sub_nonneg.2 hr2)]
  have hm0pos : 1 ≤ m0 := by
    have : (1 : ℝ) ≤ m0 := by linarith
    exact_mod_cast this
  have hm0pos' : (0 : ℝ) < m0 := by linarith
  have hJR : (centres.card : ℝ) ≤ J := by exact_mod_cast hJ
  have hr2m0 : r ^ 2 ≤ m0 := by
    have : ((r ^ 2 : ℕ) : ℝ) ≤ m0 := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hLh) (sq_nonneg (r : ℝ))]
    exact_mod_cast this
  -- step A: from the whole space to the atom
  have hstepA : ν.real (excHoleFirst centres r Y T region s horizon) ≤
      ν.real (Eset ∩ HitSet centres r Y T region s 0 horizon) := by
    have hsub : excHoleFirst centres r Y T region s horizon ⊆
        (Eset ∩ HitSet centres r Y T region s 0 horizon) ∪ Esetᶜ := by
      intro v hv
      by_cases hvE : v ∈ Eset
      · left
        refine ⟨hvE, ?_⟩
        rw [← excHoleFirst_eq_HitSet]
        exact hv
      · right
        exact hvE
    calc ν.real (excHoleFirst centres r Y T region s horizon)
        ≤ ν.real ((Eset ∩ HitSet centres r Y T region s 0 horizon) ∪ Esetᶜ) :=
          measureReal_mono hsub
      _ ≤ ν.real (Eset ∩ HitSet centres r Y T region s 0 horizon) + ν.real Esetᶜ :=
          measureReal_union_le _ _
      _ = ν.real (Eset ∩ HitSet centres r Y T region s 0 horizon) := by rw [hE, add_zero]
  -- step B: dyadic cover
  let Jset : Finset ℕ := (Finset.range horizon).filter (fun j => m0 * 2 ^ j ≤ horizon)
  have hcover : Eset ∩ HitSet centres r Y T region s 0 horizon ⊆
      (Eset ∩ HitSet centres r Y T region s 0 m0) ∪
        ⋃ j ∈ Jset, (Eset ∩ HitSet centres r Y T region s (m0 * 2 ^ j) (min (2 * (m0 * 2 ^ j)) horizon)) := by
    rintro v ⟨hvE, i, _, hiN, hlt, hreg, u, hu, hd5⟩
    by_cases him0 : i ≤ m0
    · exact Or.inl ⟨hvE, i, Nat.zero_le _, him0, hlt, hreg, u, hu, hd5⟩
    · obtain ⟨j, hjN, hjR, hlow, hhigh⟩ := dyadic_cover m0 horizon i hm0pos (by omega) hiN
      refine Or.inr (Set.mem_iUnion₂.2 ⟨j, ?_, hvE, i, hlow, le_min hhigh hiN, hlt, hreg, u, hu, hd5⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hjN, hjR⟩
  -- step C: phase 0
  have hEb0 : 0 ≤ 2 * (d : ℝ) * Real.exp (-(5 * Lh / (88 * d))) := by positivity
  have hphase0 : ν.real (Eset ∩ HitSet centres r Y T region s 0 m0) ≤
      (m0 : ℝ) ^ (-6 : ℝ) + (J : ℝ) * (2 * d * Real.exp (-(5 * Lh / (88 * d)))) := by
    have h := phase_transfer hall B Y T region s r R centres x Eset hx hcoup 0 m0 m0 hr2m0
      (by omega) le_rfl
    refine h.trans ?_
    have hsum : ∑ u ∈ centres, B.law.real
        (winEv B 0 m0 (u - x) (5 * (r : ℝ) + (m0 : ℝ) ^ (0.492 : ℝ))) ≤
        (centres.card : ℝ) * (2 * d * Real.exp (-(5 * Lh / (88 * d)))) := by
      have := Finset.sum_le_card_nsmul centres (fun u => B.law.real
        (winEv B 0 m0 (u - x) (5 * (r : ℝ) + (m0 : ℝ) ^ (0.492 : ℝ))))
        (2 * d * Real.exp (-(5 * Lh / (88 * d)))) (fun u hu => by
          refine phase0_brownian B hd1 r m0 (by linarith) hr1 hm0pos hm0hi hε (u - x) ?_
          have := hxd u hu
          rwa [dist_eq_norm, norm_sub_rev] at this)
      simpa [nsmul_eq_mul] using this
    have hmono : (centres.card : ℝ) * (2 * d * Real.exp (-(5 * Lh / (88 * d)))) ≤
        (J : ℝ) * (2 * d * Real.exp (-(5 * Lh / (88 * d)))) :=
      mul_le_mul_of_nonneg_right hJR hEb0
    linarith
  -- step D: phase j
  have hcH := cHit_nonneg d
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hJc' : 0 ≤ (J : ℝ) * cHit d := mul_nonneg hJ0 hcH
  have hphaseJ : ∀ j ∈ Jset,
      ν.real (Eset ∩ HitSet centres r Y T region s (m0 * 2 ^ j) (min (2 * (m0 * 2 ^ j)) horizon)) ≤
        (m0 : ℝ) ^ (-6 : ℝ) * (1 / 2) ^ j + (J : ℝ) * cHit d *
          (50 * (r : ℝ) ^ 2 / m0 * (1 / 2) ^ j + 4 * (m0 : ℝ) ^ (-0.016 : ℝ) * theta ^ j) := by
    intro j hj
    have hjR : m0 * 2 ^ j ≤ horizon := (Finset.mem_filter.1 hj).2
    have hmeq : 2 * (m0 * 2 ^ j) = m0 * 2 ^ (j + 1) := by ring
    let stopLen := min (2 * (m0 * 2 ^ j)) horizon
    have hstart : m0 ≤ m0 * 2 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    have hlow : m0 * 2 ^ j ≤ stopLen := le_min (by omega) hjR
    have hhigh : stopLen ≤ 2 * (m0 * 2 ^ j) := min_le_left _ _
    have h := phase_transfer hall B Y T region s r R centres x Eset hx hcoup (m0 * 2 ^ j)
      stopLen stopLen (hr2m0.trans (hstart.trans hlow)) ((min_le_right _ _).trans hcap) le_rfl
    refine h.trans ?_
    haveI := B.probability
    have hsum_enlarge := Finset.sum_le_sum (s := centres) (fun u _ =>
      measureReal_mono (μ := B.law) (show
        winEv B (m0 * 2 ^ j) stopLen (u - x) (5 * (r : ℝ) + (stopLen : ℝ) ^ (0.492 : ℝ)) ⊆
        winEv B (m0 * 2 ^ j) (2 * (m0 * 2 ^ j)) (u - x)
          (5 * (r : ℝ) + ((2 * (m0 * 2 ^ j) : ℕ) : ℝ) ^ (0.492 : ℝ)) from by
          rintro b ⟨k, hk, hks, hb⟩
          exact ⟨k, hk, hks.trans hhigh, hb.trans (add_le_add_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hhigh) (by norm_num)) _)⟩))
    have hsum : ∑ u ∈ centres, B.law.real (winEv B (m0 * 2 ^ j) (2 * (m0 * 2 ^ j)) (u - x)
          (5 * (r : ℝ) + ((2 * (m0 * 2 ^ j) : ℕ) : ℝ) ^ (0.492 : ℝ))) ≤
        (centres.card : ℝ) * (cHit d * (50 * (r : ℝ) ^ 2 / ((m0 : ℝ) * 2 ^ j) +
          4 * ((2 * (m0 * 2 ^ j) : ℕ) : ℝ) ^ (-0.016 : ℝ))) := by
      have := Finset.sum_le_card_nsmul centres (fun u => B.law.real
        (winEv B (m0 * 2 ^ j) (2 * (m0 * 2 ^ j)) (u - x)
          (5 * (r : ℝ) + ((2 * (m0 * 2 ^ j) : ℕ) : ℝ) ^ (0.492 : ℝ))))
        (cHit d * (50 * (r : ℝ) ^ 2 / ((m0 : ℝ) * 2 ^ j) +
          4 * ((2 * (m0 * 2 ^ j) : ℕ) : ℝ) ^ (-0.016 : ℝ)))
        (fun u _ => phaseJ_brownian B hd r m0 j hLh hdr hm0lo hbig (u - x))
      simpa [nsmul_eq_mul] using this
    have h6 : (stopLen : ℝ) ^ (-6 : ℝ) ≤ (m0 : ℝ) ^ (-6 : ℝ) * (1 / 2) ^ j := by
      have hstartpos : (0 : ℝ) < ((m0 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m0 * 2 ^ j)
      calc (stopLen : ℝ) ^ (-6 : ℝ) ≤ ((m0 * 2 ^ j : ℕ) : ℝ) ^ (-6 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hstartpos (by exact_mod_cast hlow) (by norm_num)
        _ = (m0 : ℝ) ^ (-6 : ℝ) * ((2 : ℝ) ^ j) ^ (-6 : ℝ) := by
            push_cast
            rw [Real.mul_rpow (Nat.cast_nonneg m0) (by positivity)]
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg m0) _)
            rw [rpow_neg_six _ (by positivity), one_div_pow, ← pow_mul]
            exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have h7 : ((2 * (m0 * 2 ^ j) : ℕ) : ℝ) ^ (-0.016 : ℝ) ≤ (m0 : ℝ) ^ (-0.016 : ℝ) * theta ^ j := by
      rw [hmeq]
      exact m016_le m0 j hm0pos
    have h8 : 50 * (r : ℝ) ^ 2 / ((m0 : ℝ) * 2 ^ j) = 50 * (r : ℝ) ^ 2 / m0 * (1 / 2) ^ j := by
      rw [one_div_pow, div_mul_div_comm, mul_one]
    have hinner : cHit d * (50 * (r : ℝ) ^ 2 / ((m0 : ℝ) * 2 ^ j) +
          4 * ((2 * (m0 * 2 ^ j) : ℕ) : ℝ) ^ (-0.016 : ℝ)) ≤
        cHit d * (50 * (r : ℝ) ^ 2 / m0 * (1 / 2) ^ j + 4 * ((m0 : ℝ) ^ (-0.016 : ℝ) * theta ^ j)) := by
      refine mul_le_mul_of_nonneg_left ?_ hcH
      rw [h8]
      linarith
    have hJmono : (centres.card : ℝ) * (cHit d * (50 * (r : ℝ) ^ 2 / ((m0 : ℝ) * 2 ^ j) +
          4 * ((2 * (m0 * 2 ^ j) : ℕ) : ℝ) ^ (-0.016 : ℝ))) ≤
        (J : ℝ) * (cHit d * (50 * (r : ℝ) ^ 2 / m0 * (1 / 2) ^ j +
          4 * ((m0 : ℝ) ^ (-0.016 : ℝ) * theta ^ j))) := by
      have hnn : 0 ≤ cHit d * (50 * (r : ℝ) ^ 2 / ((m0 : ℝ) * 2 ^ j) +
          4 * ((2 * (m0 * 2 ^ j) : ℕ) : ℝ) ^ (-0.016 : ℝ)) := by
        refine mul_nonneg hcH (add_nonneg (by positivity) (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      exact (mul_le_mul_of_nonneg_right hJR hnn).trans (mul_le_mul_of_nonneg_left hinner hJ0)
    have hrew : (J : ℝ) * (cHit d * (50 * (r : ℝ) ^ 2 / m0 * (1 / 2) ^ j +
          4 * ((m0 : ℝ) ^ (-0.016 : ℝ) * theta ^ j))) =
        (J : ℝ) * cHit d * (50 * (r : ℝ) ^ 2 / m0 * (1 / 2) ^ j +
          4 * (m0 : ℝ) ^ (-0.016 : ℝ) * theta ^ j) := by ring
    linarith
  -- step E: summation
  have hsumJ : ∑ j ∈ Jset, ν.real (Eset ∩ HitSet centres r Y T region s (m0 * 2 ^ j) (min (2 * (m0 * 2 ^ j)) horizon)) ≤
      2 * (m0 : ℝ) ^ (-6 : ℝ) + (J : ℝ) * cHit d *
        (2 * (50 * (r : ℝ) ^ 2 / m0) + 4 * (m0 : ℝ) ^ (-0.016 : ℝ) * cTheta) := by
    have hnn : ∀ j ∈ Finset.range horizon, j ∉ Jset →
        0 ≤ (m0 : ℝ) ^ (-6 : ℝ) * (1 / 2) ^ j + (J : ℝ) * cHit d *
          (50 * (r : ℝ) ^ 2 / m0 * (1 / 2) ^ j + 4 * (m0 : ℝ) ^ (-0.016 : ℝ) * theta ^ j) := by
      intro j _ _
      have h1 : 0 ≤ (m0 : ℝ) ^ (-6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h2 : 0 ≤ (m0 : ℝ) ^ (-0.016 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h3 : 0 ≤ theta ^ j := pow_nonneg theta_pos.le j
      have h5 : 0 ≤ (J : ℝ) * cHit d := hJc'
      have h6 : 0 ≤ 50 * (r : ℝ) ^ 2 / m0 * (1 / 2) ^ j := by positivity
      have h7 : 0 ≤ 4 * (m0 : ℝ) ^ (-0.016 : ℝ) * theta ^ j :=
        mul_nonneg (mul_nonneg (by norm_num) h2) h3
      have h8 : 0 ≤ (m0 : ℝ) ^ (-6 : ℝ) * (1 / 2) ^ j := mul_nonneg h1 (by positivity)
      exact add_nonneg h8 (mul_nonneg h5 (add_nonneg h6 h7))
    calc _ ≤ ∑ j ∈ Jset, ((m0 : ℝ) ^ (-6 : ℝ) * (1 / 2) ^ j + (J : ℝ) * cHit d *
            (50 * (r : ℝ) ^ 2 / m0 * (1 / 2) ^ j + 4 * (m0 : ℝ) ^ (-0.016 : ℝ) * theta ^ j)) :=
          Finset.sum_le_sum hphaseJ
      _ ≤ ∑ j ∈ Finset.range horizon, ((m0 : ℝ) ^ (-6 : ℝ) * (1 / 2) ^ j + (J : ℝ) * cHit d *
            (50 * (r : ℝ) ^ 2 / m0 * (1 / 2) ^ j + 4 * (m0 : ℝ) ^ (-0.016 : ℝ) * theta ^ j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) hnn
      _ ≤ _ := by
          have := bnd_sum horizon (a := (m0 : ℝ) ^ (-6 : ℝ)) (b := 50 * (r : ℝ) ^ 2 / m0)
            (c := 4 * (m0 : ℝ) ^ (-0.016 : ℝ)) (e := (J : ℝ) * cHit d)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (mul_nonneg hJ0 hcH)
          exact this
  -- step F: the union bound and the final inequality
  have hunion : ν.real (Eset ∩ HitSet centres r Y T region s 0 horizon) ≤
      ν.real (Eset ∩ HitSet centres r Y T region s 0 m0) +
        ∑ j ∈ Jset, ν.real (Eset ∩ HitSet centres r Y T region s (m0 * 2 ^ j) (min (2 * (m0 * 2 ^ j)) horizon)) :=
    (measureReal_mono hcover).trans
      ((measureReal_union_le _ _).trans
        (add_le_add_left (measureReal_biUnion_finset_le _ _) _))
  have hr2m : 100 * (r : ℝ) ^ 2 / m0 ≤ 100 / Lh := by
    have hLhpos : (0 : ℝ) < Lh := by linarith
    rw [div_le_div_iff₀ hm0pos' hLhpos]
    nlinarith [mul_le_mul_of_nonneg_left hm0lo (by norm_num : (0 : ℝ) ≤ 100)]
  have hfin : 2 * (50 * (r : ℝ) ^ 2 / m0) ≤ 100 / Lh := by
    have : 2 * (50 * (r : ℝ) ^ 2 / m0) = 100 * (r : ℝ) ^ 2 / m0 := by ring
    rw [this]
    exact hr2m
  have hJc : 0 ≤ (J : ℝ) * cHit d := mul_nonneg hJ0 hcH
  have hlast : (J : ℝ) * cHit d * (2 * (50 * (r : ℝ) ^ 2 / m0) + 4 * (m0 : ℝ) ^ (-0.016 : ℝ) * cTheta) ≤
      (J : ℝ) * (cHit d * (100 / Lh + 4 * cTheta * (m0 : ℝ) ^ (-0.016 : ℝ))) := by
    have h1 : 2 * (50 * (r : ℝ) ^ 2 / m0) + 4 * (m0 : ℝ) ^ (-0.016 : ℝ) * cTheta ≤
        100 / Lh + 4 * cTheta * (m0 : ℝ) ^ (-0.016 : ℝ) := by
      have h2 : 4 * (m0 : ℝ) ^ (-0.016 : ℝ) * cTheta = 4 * cTheta * (m0 : ℝ) ^ (-0.016 : ℝ) := by ring
      linarith [hfin, h2]
    exact (mul_le_mul_of_nonneg_left h1 hJc).trans (le_of_eq (by ring))
  unfold qHole
  have e3 : (m0 : ℝ) ^ (-6 : ℝ) + 2 * (m0 : ℝ) ^ (-6 : ℝ) = 3 * (m0 : ℝ) ^ (-6 : ℝ) := by ring
  linarith [hstepA, hunion, hphase0, hsumJ, hlast, e3]

/-- The two-radius-squared excursion consumer. -/
theorem hole_atom_bound (hall : ∀ S : Set Ω, MeasurableSet S) {ν : Measure Ω} [IsFiniteMeasure ν]
    (B : OccupationBrownian d Ξ) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (region : Set (EuclideanSpace ℝ (Fin d))) (s r R : ℕ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (Eset : Set Ω)
    (hx : ∀ v ∈ Eset, Y v s = x) (hE : ν.real Esetᶜ = 0) (hcoup : AtomCoupling ν B Y T region s r R)
    (hd : 4 ≤ d) (J : ℕ) (hJ : centres.card ≤ J) {Lh : ℝ} (hLh : 500 ≤ Lh) (hdr : d ≤ r)
    (m0 : ℕ) (hm0lo : Lh * (r : ℝ) ^ 2 ≤ m0) (hm0hi : (m0 : ℝ) ≤ 2 * Lh * (r : ℝ) ^ 2)
    (hm0R : m0 ≤ 2 * R ^ 2) (hε : (m0 : ℝ) ^ (0.492 : ℝ) ≤ r)
    (hbig : (40 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ)) (hxd : ∀ u ∈ centres, Lh * r < dist x u) :
    ν.real (excHoleFirst centres r Y T region s (2 * R ^ 2)) ≤ qHole d J Lh m0 :=
  hole_atom_bound_through hall B Y T region s r R centres x Eset hx hE hcoup hd J hJ hLh hdr
    m0 hm0lo hm0hi _ hm0R (by omega) hε hbig hxd

end Assembly

end ORRW.Theorem11.Coupling

#print axioms ORRW.Theorem11.Coupling.hole_atom_bound
