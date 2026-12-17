/-
  Task 71, part 3.  The positive drift of the canonical block scores: `localTest` and `OccupationTrials`.

  UNCHECKED: this file has not been compiled by its author (no built mathlib was available).

  Manuscript: `ORRW.tex`, proof of Lemma `log`: "At each start the conditional mean is at least `c a₀` ...
  Except on an event of probability at most `ζ = m^{-6} + C e^{-c/a₀} + q_hit`, the comparison holds, the
  Brownian maximum is at most `ρ_x/8`, and no hole is hit before the excursion ends during the running
  part."

  What is assembled here, for every observed atom of every block start:
  * the checked Brownian drift theorem `log_block_proxy_budget` (Taylor expansion, Gaussian moments,
    maximal tail) is applied to the one-block record `blkCfg` on the frozen path, with the comparison
    restricted to the excursion (`T' = exitAfter`, region `univ`);
  * the checked hole estimate `hole_atom_bound_through` bounds the mass of the first-hit event
    `excHoleFirst … S.region t m` on the atom by `qHole`;
  * `hasScoreProxy_transfer` moves the proxy to the actual record, the actual clock `T` and the narrow
    comparison region `B_{(t+ξ)R} ∖ U_5`: off the first-hit event every tick of the running part before
    the excursion end is in the region, so the narrow comparison tracks the walk on all ticks that the
    drift argument reads.  No comparison outside `B_{(t+ξ)R} ∖ U_5` and no horizon outside
    `r² ≤ m ≤ 4R²` is used.
  * `blockTrials`: the `OccupationTrials` structure (the `blocks p` field of `lemma35`).

  Horizon: `m = ⌊a ρ_x²⌋` with `ρ_x² = (D r)² + |x - p|²`; `r² ≤ m` from `m0run`, `m ≤ 4R²` from `17 a ≤ 4`.
  Drift constant: `κ ≤ a/20` (the checked proxy has mean `a/10`; `4 ζ₀ a ≤ a/25` pays for the hole event).

  All remaining hypotheses are the fields of `BlockDriftHyp` (inequalities between fixed constants), the
  local step bound `stepIn`, `HistData`, measurability of all sets (`hall`), and the stopped comparison
  for the narrow region (`cmp`).
-/
import BlockRadialScores
import OccupationDriftTailBudget
import HoleHitProbability

open Set MeasureTheory ProbabilityTheory
open scoped Classical

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation

section Atom

/-- Membership in an observed atom. -/
theorem atom_mem {Ω H : Type*} {hist : ℕ → Ω → H} {σ : Ω → ℕ} {w v : Ω}
    (hv : v ∈ observedAt hist σ ⁻¹' {observedAt hist σ w}) :
    σ v = σ w ∧ hist (σ w) v = hist (σ w) w := by
  have hv' : observedAt hist σ v = observedAt hist σ w := hv
  have h1 : σ v = σ w := congrArg Prod.fst hv'
  have h2 : hist (σ v) v = hist (σ w) w := congrArg Prod.snd hv'
  rw [h1] at h2
  exact ⟨h1, h2⟩

end Atom

section Transfer

variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- **Change of record, clock and region for a score proxy.**  A proxy for the test `(Y', T', region')`
is a proxy for `(Y, T, region)` when, off an exceptional set `D₀`, tracking in the second sense implies
tracking in the first; the mass of `D₀` is paid by the margin. -/
theorem hasScoreProxy_transfer (B : OccupationBrownian d Ξ) (ν : Measure Ω) (E D₀ : Set Ω)
    (Y Y' : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T T' : Ω → ℕ)
    (region region' : Set (EuclideanSpace ℝ (Fin d))) (s m : ℕ) (Z Z' : Ω → ℝ) (κ κ' : ℝ)
    (h : HasScoreProxy B ν E Y' T' region' s m Z' κ')
    (conv : ∀ v ∈ E, v ∉ D₀ → ∀ b, tracksUntil B Y T region s m v b →
      tracksUntil B Y' T' region' s m v b)
    (hZ : ∀ v ∈ E, Z' v ≤ Z v) (budget : κ + 4 * ν.real D₀ ≤ κ') :
    HasScoreProxy B ν E Y T region s m Z κ := by
  obtain ⟨V, D', iV, sV, mean, test⟩ := h
  have hu : ν.real (D' ∪ D₀) ≤ ν.real D' + ν.real D₀ := measureReal_union_le _ _
  refine ⟨V, D' ∪ D₀, iV, sV, by linarith [mean, hu, budget], ?_⟩
  intro v hv hnot b tr
  exact (test v hv (fun hd => hnot (Or.inl hd)) b
    (conv v hv (fun hd => hnot (Or.inr hd)) b tr)).trans (hZ v hv)

end Transfer

/-- **The constants of the block drift.**  `Jn` bounds the number of centres, `m0` is the first dyadic
length of the hole estimate, `J` the one-tick bound inside `B_{ρ_J}`, `ζ₀` the exceptional budget and `κ` the
drift.  Every field is an inequality between quantities fixed before the walk.  The manuscript's order
is: `a` small (`cut`, `a_small`), then `L` large (`hole`), then `D` large (`skip`, `lin`, `two`, `m0run`),
then `r`, `R` large (`coup`, `lin`, `m0eps`, `m0big`, `hole`). -/
structure BlockDriftHyp {d : ℕ} (S : BlockSetup d) (Jn m0 : ℕ) (J ρJ ζ₀ κ : ℝ) : Prop where
  a_pos : 0 < S.a
  a_small : 17 * S.a ≤ 4
  two : 2 ≤ S.a * (S.D * S.r) ^ 2
  b_pos : 0 < S.D * S.r
  bR : S.D * S.r ≤ S.R
  xi : 0 ≤ S.ξ
  t2 : S.t ≤ 2
  J0 : 0 ≤ J
  L500 : 500 ≤ S.L
  rhoJ : S.rho ≤ ρJ
  skip : 4 * (J + skipB (S.L * (S.r : ℝ)) J S.centres.card) ≤ S.D * S.r
  card : S.centres.card ≤ Jn
  dr : d ≤ S.r
  m0lo : S.L * (S.r : ℝ) ^ 2 ≤ m0
  m0hi : (m0 : ℝ) ≤ 2 * S.L * (S.r : ℝ) ^ 2
  m0eps : (m0 : ℝ) ^ (0.492 : ℝ) ≤ S.r
  m0big : (40 : ℝ) ≤ (m0 : ℝ) ^ (0.016 : ℝ)
  m0run : (m0 : ℝ) ≤ S.a * (S.D * S.r) ^ 2
  coup : ∀ (ρ : ℝ) (m : ℕ), S.D * S.r ≤ ρ → (m : ℝ) ≤ S.a * ρ ^ 2 →
    (m : ℝ) ^ (0.492 : ℝ) ≤ ρ / 16
  lin : ∀ (ρ : ℝ) (m : ℕ), S.D * S.r ≤ ρ → (m : ℝ) ≤ S.a * ρ ^ 2 →
    3 * ((m : ℝ) ^ (0.492 : ℝ) + skipB (S.L * (S.r : ℝ)) J S.centres.card) / ρ ≤ 4 / 100 * S.a
  cut : S.a ≤ tailCut d ζ₀
  zeta1 : ζ₀ ≤ 1 / (400 * blockCP d)
  zeta2 : ζ₀ ≤ 1 / 100
  hole : ∀ m : ℕ, m0 ≤ m → (m : ℝ) ^ (-6 : ℝ) + qHole d Jn S.L m0 ≤ ζ₀ * S.a
  kappa : κ ≤ S.a / 20

namespace BlockDriftHyp

variable {d : ℕ} {S : BlockSetup d} {Jn m0 : ℕ} {J ρJ ζ₀ κ : ℝ}

theorem hab (h : BlockDriftHyp S Jn m0 J ρJ ζ₀ κ) : 1 ≤ S.a * (S.D * S.r) ^ 2 := by
  linarith [h.two]

theorem Lr0 (h : BlockDriftHyp S Jn m0 J ρJ ζ₀ κ) : 0 ≤ S.L * (S.r : ℝ) :=
  mul_nonneg (by linarith [h.L500]) (Nat.cast_nonneg _)

end BlockDriftHyp

section Drift

variable {d : ℕ} {Ω H Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- **The drift proxy at one atom.**  `ν` is the conditional law on the atom `E`, on which the record
agrees with `w` through the block start `t`; the start is an actual one (`t < T w`, outside the `Lr`
holes, inside `B_{(t+ξ/2)R}`).  The coupling `hcoup` is the stopped comparison for the narrow region. -/
theorem blk_proxy_at (hd4 : 4 ≤ d) (hall : ∀ A : Set Ω, MeasurableSet A)
    (B : OccupationBrownian d Ξ) (S : BlockSetup d) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (T : Ω → ℕ) (p : EuclideanSpace ℝ (Fin d)) {Jn m0 : ℕ} {J ρJ ζ₀ κ : ℝ}
    (hyp : BlockDriftHyp S Jn m0 J ρJ ζ₀ κ)
    (stepIn : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j + 1)) ≤ J)
    (hp : ‖p‖ ≤ (S.t - S.ξ / 2) * S.R)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (E : Set Ω) (w : Ω) (t : ℕ)
    (hE0 : ν.real Eᶜ = 0) (hcoup : AtomCoupling ν B Y T S.region t S.r S.R)
    (hag : ∀ v ∈ E, AgreeTo Y T v w t) (live : t < T w)
    (hout : Y w t ∈ outsideHoles S.centres (S.L * (S.r : ℝ))) (hnorm : ‖Y w t‖ ≤ S.rho)
    (Z : Ω → ℝ) (hZ : ∀ v ∈ E, blockScore (blkCfg S Y T p v t) t ≤ Z v) :
    ∃ m, S.r ^ 2 ≤ m ∧ m ≤ 4 * S.R ^ 2 ∧ HasScoreProxy B ν E Y T S.region t m Z κ := by
  have ha := hyp.a_pos.le
  have hab := hyp.hab
  have hbpos := hyp.b_pos
  have hlivev : ∀ v ∈ E, t < T v :=
    fun v hv => agreeTo_live (agreeTo_symm (hag v hv)) le_rfl live
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = Y w t := ⟨_, rfl⟩
  have hx : ∀ v ∈ E, Y v t = x₀ := by
    intro v hv
    rw [hx₀]
    exact (hag v hv).1 t le_rfl
  rw [← hx₀] at hout hnorm
  have hxp : ‖x₀ - p‖ ≤ 4 * S.R := by
    have h2 := norm_sub_le x₀ p
    have h3 : S.rho = (S.t + S.ξ / 2) * S.R := rfl
    have h4 := mul_le_mul_of_nonneg_right hyp.t2 (Nat.cast_nonneg (α := ℝ) S.R)
    have e2 : (S.t - S.ξ / 2) * (S.R : ℝ) = S.t * S.R - S.ξ * S.R / 2 := by ring
    have e3 : (S.t + S.ξ / 2) * (S.R : ℝ) = S.t * S.R + S.ξ * S.R / 2 := by ring
    linarith [h2, h3, h4, hnorm, hp, e2, e3]
  have hV : 0 < vr (S.D * S.r) p x₀ := vr_pos hbpos p x₀
  have hVlo : (S.D * S.r) ^ 2 ≤ vr (S.D * S.r) p x₀ := by
    unfold vr
    nlinarith [sq_nonneg ‖x₀ - p‖]
  have hVhi : vr (S.D * S.r) p x₀ ≤ 17 * (S.R : ℝ) ^ 2 := by
    unfold vr
    have h1 := pow_le_pow_left₀ hbpos.le hyp.bR 2
    have h2 := pow_le_pow_left₀ (norm_nonneg (x₀ - p)) hxp 2
    nlinarith [h1, h2]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊S.a * vr (S.D * S.r) p x₀⌋₊ := ⟨_, rfl⟩
  have hmle : (m : ℝ) ≤ S.a * vr (S.D * S.r) p x₀ := by
    rw [hm]
    exact Nat.floor_le (mul_nonneg ha hV.le)
  have hm0m : m0 ≤ m := by
    rw [hm]
    exact Nat.le_floor (hyp.m0run.trans (mul_le_mul_of_nonneg_left hVlo ha))
  have hr2 : S.r ^ 2 ≤ m := by
    have h1 : ((S.r ^ 2 : ℕ) : ℝ) ≤ (m0 : ℝ) := by
      push_cast
      have h2 : (1 : ℝ) * (S.r : ℝ) ^ 2 ≤ S.L * (S.r : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [hyp.L500]) (sq_nonneg _)
      linarith [hyp.m0lo, h2]
    exact (Nat.cast_le.1 h1).trans hm0m
  have hm4 : m ≤ 4 * S.R ^ 2 := by
    have h1 : (m : ℝ) ≤ ((4 * S.R ^ 2 : ℕ) : ℝ) := by
      push_cast
      have h2 : S.a * vr (S.D * S.r) p x₀ ≤ S.a * (17 * (S.R : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hVhi ha
      have h3 := mul_nonneg (sub_nonneg.2 hyp.a_small) (sq_nonneg (S.R : ℝ))
      nlinarith [hmle, h2, h3]
    exact Nat.cast_le.1 h1
  refine ⟨m, hr2, hm4, ?_⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : Set Ω, D₀ = excHoleFirst S.centres S.r Y T S.region t m := ⟨_, rfl⟩
  have hqD : ν.real D₀ ≤ qHole d Jn S.L m0 := by
    rw [hD₀]
    exact hole_atom_bound_through hall B Y T S.region t S.r S.R S.centres x₀ E hx hE0 hcoup hd4 Jn
      hyp.card hyp.L500 hyp.dr m0 hyp.m0lo hyp.m0hi m hm0m hm4 hyp.m0eps hyp.m0big hout
  have hzeta := hyp.hole m hm0m
  have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ (-6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- off the first-hit event, the running part stays in the comparison region until the excursion ends
  have hgood : ∀ v ∈ E, v ∉ D₀ → ∀ i, i ≤ m → t + i < exitAfter S Y T v t →
      Y v (t + i) ∈ S.region := by
    intro v hv hvD i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro him hie
      have hn : ‖Y v (t + i)‖ ≤ S.rho := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · rw [h0, Nat.add_zero, hx v hv]
          exact hnorm
        · exact norm_le_before S Y T (by omega) hie
      have hball : ‖Y v (t + i)‖ ≤ (S.t + S.ξ) * S.R := by
        have h3 : S.rho = (S.t + S.ξ / 2) * S.R := rfl
        have h4 := mul_nonneg hyp.xi (Nat.cast_nonneg (α := ℝ) S.R)
        have e3 : (S.t + S.ξ / 2) * (S.R : ℝ) = S.t * S.R + S.ξ * S.R / 2 := by ring
        have e4 : (S.t + S.ξ) * (S.R : ℝ) = S.t * S.R + S.ξ * S.R := by ring
        linarith [hn, h3, h4, e3, e4]
      refine ⟨mem_closedBall_zero_iff.2 hball, ?_⟩
      by_contra hno
      apply hvD
      rw [hD₀]
      have hex : ∃ u ∈ S.centres, dist (Y v (t + i)) u ≤ 5 * (S.r : ℝ) := by
        by_contra hne
        exact hno (fun u hu => not_le.1 (fun hle' => hne ⟨u, hu, hle'⟩))
      exact ⟨i, him, lt_of_lt_of_le hie (exitAfter_le S Y T (hlivev v hv)),
        fun k hk => ih k hk (by omega) (by omega), hex⟩
  -- the checked drift theorem on the frozen one-block record, compared through the excursion end
  have h_start : ∀ v ∈ E, freeze (Y v) t t = x₀ := by
    intro v hv
    rw [freeze_of_le (Y v) (le_refl t)]
    exact hx v hv
  have h_2 : 2 ≤ S.a * vr (S.D * S.r) p x₀ :=
    hyp.two.trans (mul_le_mul_of_nonneg_left hVlo ha)
  have h_jump : ∀ v ∈ E, ∀ i, i < (blkCfg S Y T p v t).e →
      dist (freeze (Y v) t i) (freeze (Y v) t (i + 1)) ≤ J := by
    intro v hv
    exact blkCfg_jump S Y T p hyp.J0 hyp.rhoJ stepIn (hlivev v hv)
      (by rw [hx v hv]; exact hnorm)
  have h_hit : ∀ v ∈ E, v ∉ D₀ → ∀ i, t ≤ i → i ≤ t + m → i < (blkCfg S Y T p v t).e →
      freeze (Y v) t i ∉ (blkCfg S Y T p v t).U5 := by
    intro v hv hvD i hti him hie hU
    have e1 : t + (i - t) = i := by omega
    have hie' : t + (i - t) < exitAfter S Y T v t := by
      rw [e1]
      exact hie
    have hr := hgood v hv hvD (i - t) (by omega) hie'
    rw [e1] at hr
    rw [freeze_of_le (Y v) hti] at hU
    obtain ⟨u, hu, hdu⟩ := hU
    exact absurd (hr.2 u hu) (not_lt.2 hdu)
  have hρlo : S.D * S.r ≤ rr (S.D * S.r) p x₀ := le_rr hbpos p x₀
  have hmρ : (m : ℝ) ≤ S.a * rr (S.D * S.r) p x₀ ^ 2 := by
    rw [rr_sq hbpos p x₀]
    exact hmle
  have h_coup := hyp.coup _ m hρlo hmρ
  have h_lin := hyp.lin _ m hρlo hmρ
  have h_zeta : (m : ℝ) ^ (-6 : ℝ) + ν.real D₀ ≤ ζ₀ * S.a := by linarith [hzeta, hqD]
  have base : HasScoreProxy B ν E (fun v => freeze (Y v) t) (fun v => exitAfter S Y T v t)
      Set.univ t m (fun v => blockScore (blkCfg S Y T p v t) t) (S.a / 10) :=
    log_block_proxy_budget hd4 B ν E D₀ (fun v => freeze (Y v) t)
      (fun v => exitAfter S Y T v t) Set.univ t m (fun v => blkCfg S Y T p v t) (fun _ => rfl)
      (S.D * S.r) S.a p x₀ hbpos hyp.a_pos hab (fun _ _ => ⟨rfl, rfl, rfl⟩) h_start hm h_2
      S.centres (S.L * (S.r : ℝ)) J hyp.Lr0 hyp.J0 (fun _ _ _ hx' => hx') h_jump hyp.skip
      (fun _ _ => le_rfl) (fun _ _ _ _ _ => Set.mem_univ _) h_hit h_coup ζ₀ hyp.cut h_lin
      hyp.zeta1 hyp.zeta2 h_zeta
  -- back to the actual record, the actual clock and the narrow region
  refine hasScoreProxy_transfer B ν E D₀ Y (fun v => freeze (Y v) t) T
    (fun v => exitAfter S Y T v t) S.region Set.univ t m Z
    (fun v => blockScore (blkCfg S Y T p v t) t) κ (S.a / 10) base ?_ hZ ?_
  · intro v hv hvD b tr j hj hjT _
    have hjT0 : t + j ≤ exitAfter S Y T v t := hjT
    have hjT' : t + j ≤ T v := hjT0.trans (exitAfter_le S Y T (hlivev v hv))
    have h := tr j hj hjT' (fun i hi => hgood v hv hvD i (by omega) (by omega))
    show dist (Y v (max (t + j) t)) (Y v (max t t) + B.path j b) ≤ (m : ℝ) ^ (0.492 : ℝ)
    rw [max_eq_left (Nat.le_add_right t j), max_self]
    exact h
  · have h1 := mul_le_mul_of_nonneg_right hyp.zeta2 ha
    linarith [hyp.kappa, hzeta, hqD, hm6, h1, hyp.a_pos]

/-- **`localTest` for the canonical blocks.** -/
theorem blk_localTest_core (hd4 : 4 ≤ d) (hall : ∀ A : Set Ω, MeasurableSet A)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : ℕ → Ω → H)
    (B : OccupationBrownian d Ξ) (S : BlockSetup d) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (T : Ω → ℕ) (p : EuclideanSpace ℝ (Fin d)) {Jn m0 : ℕ} {J ρJ ζ₀ κ : ℝ}
    (hd : HistData hist Y T) (hyp : BlockDriftHyp S Jn m0 J ρJ ζ₀ κ)
    (stepIn : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j + 1)) ≤ J)
    (hp : ‖p‖ ≤ (S.t - S.ξ / 2) * S.R)
    (cmp : StoppedOccupationComparison μ hist Y T S.region S.r S.R B) (j : ℕ) (w : Ω)
    (hμ : μ (observedAt hist (blkStart S Y T p j) ⁻¹'
      {observedAt hist (blkStart S Y T p j) w}) ≠ 0) :
    (∀ v ∈ observedAt hist (blkStart S Y T p j) ⁻¹' {observedAt hist (blkStart S Y T p j) w},
        κ ≤ blkScore S Y T p j v) ∨
      (blkStart S Y T p j w < T w ∧ Y w (blkStart S Y T p j w) ∈ S.region ∧
        ∃ m, S.r ^ 2 ≤ m ∧ m ≤ 4 * S.R ^ 2 ∧
          HasScoreProxy B
            (cond μ (observedAt hist (blkStart S Y T p j) ⁻¹'
              {observedAt hist (blkStart S Y T p j) w}))
            (observedAt hist (blkStart S Y T p j) ⁻¹' {observedAt hist (blkStart S Y T p j) w})
            Y T S.region (blkStart S Y T p j w) m (blkScore S Y T p j) κ) := by
  have ha := hyp.a_pos.le
  have hab := hyp.hab
  by_cases live : blkStart S Y T p j w < T w
  · right
    obtain ⟨hout, hnorm⟩ := blkStart_loc S Y T p ha hab hyp.xi live
    have hreg : Y w (blkStart S Y T p j w) ∈ S.region := by
      refine ⟨mem_closedBall_zero_iff.2 ?_, fun u hu => ?_⟩
      · have h3 : S.rho = (S.t + S.ξ / 2) * S.R := rfl
        have h4 := mul_nonneg hyp.xi (Nat.cast_nonneg (α := ℝ) S.R)
        have e3 : (S.t + S.ξ / 2) * (S.R : ℝ) = S.t * S.R + S.ξ * S.R / 2 := by ring
        have e4 : (S.t + S.ξ) * (S.R : ℝ) = S.t * S.R + S.ξ * S.R := by ring
        linarith [hnorm, h3, h4, e3, e4]
      · have h5 : 5 * (S.r : ℝ) ≤ S.L * (S.r : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [hyp.L500]) (Nat.cast_nonneg _)
        exact lt_of_le_of_lt h5 (hout u hu)
    refine ⟨live, hreg, ?_⟩
    have hσ := blkStart_stop S Y T p hd ha hab j
    have hcoup : AtomCoupling
        (cond μ (observedAt hist (blkStart S Y T p j) ⁻¹' {observedAt hist (blkStart S Y T p j) w}))
        B Y T S.region (blkStart S Y T p j w) S.r S.R := by
      intro m h1 h2
      exact cmp (blkStart S Y T p j) hσ w live hreg hμ m h1 h2
    haveI : IsProbabilityMeasure
        (cond μ (observedAt hist (blkStart S Y T p j) ⁻¹'
          {observedAt hist (blkStart S Y T p j) w})) :=
      cond_isProbabilityMeasure hμ
    have hE0 : (cond μ (observedAt hist (blkStart S Y T p j) ⁻¹'
        {observedAt hist (blkStart S Y T p j) w})).real
        (observedAt hist (blkStart S Y T p j) ⁻¹' {observedAt hist (blkStart S Y T p j) w})ᶜ = 0 := by
      rw [measureReal_def, cond_apply (hall _)]
      simp
    have hag : ∀ v ∈ observedAt hist (blkStart S Y T p j) ⁻¹'
        {observedAt hist (blkStart S Y T p j) w}, AgreeTo Y T v w (blkStart S Y T p j w) :=
      fun v hv => agreeTo_of_hist hd (atom_mem hv).2
    have hZ : ∀ v ∈ observedAt hist (blkStart S Y T p j) ⁻¹'
        {observedAt hist (blkStart S Y T p j) w},
        blockScore (blkCfg S Y T p v (blkStart S Y T p j w)) (blkStart S Y T p j w) ≤
          blkScore S Y T p j v := by
      intro v hv
      have hvs : blkStart S Y T p j v = blkStart S Y T p j w := (atom_mem hv).1
      have lv : blkStart S Y T p j v < T v := by
        rw [hvs]
        exact agreeTo_live (agreeTo_symm (hag v hv)) le_rfl live
      have e : blkScore S Y T p j v =
          blockScore (blkCfg S Y T p v (blkStart S Y T p j w)) (blkStart S Y T p j w) := by
        unfold blkScore
        rw [if_pos lv, hvs]
      exact le_of_eq e.symm
    exact blk_proxy_at hd4 hall B S Y T p hyp stepIn hp _ _ w _ hE0 hcoup hag live hout hnorm
      _ hZ
  · left
    intro v hv
    have hvs : blkStart S Y T p j v = blkStart S Y T p j w := (atom_mem hv).1
    have ag : AgreeTo Y T v w (blkStart S Y T p j w) := agreeTo_of_hist hd (atom_mem hv).2
    have dead : ¬ blkStart S Y T p j v < T v := by
      rw [hvs]
      intro h
      exact live (agreeTo_live ag le_rfl h)
    have e : blkScore S Y T p j v = 2 := by
      unfold blkScore
      rw [if_neg dead]
    rw [e]
    linarith [hyp.kappa, hyp.a_small]

/-- **The block trials** (the `blocks p` input of `lemma35`) for the canonical observable blocks. -/
noncomputable def blockTrials (hd4 : 4 ≤ d) (hall : ∀ A : Set Ω, MeasurableSet A)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : ℕ → Ω → H)
    (B : OccupationBrownian d Ξ) (S : BlockSetup d) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (T : Ω → ℕ) (p : EuclideanSpace ℝ (Fin d)) {Jn m0 : ℕ} {J ρJ ζ₀ κ : ℝ}
    (hd : HistData hist Y T) (hyp : BlockDriftHyp S Jn m0 J ρJ ζ₀ κ)
    (stepIn : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j + 1)) ≤ J)
    (hp : ‖p‖ ≤ (S.t - S.ξ / 2) * S.R)
    (cmp : StoppedOccupationComparison μ hist Y T S.region S.r S.R B) :
    OccupationTrials μ hist Y T S.region S.r S.R B κ where
  start := blkStart S Y T p
  stopping := fun j => blkStart_stop S Y T p hd hyp.a_pos.le hyp.hab j
  score := blkScore S Y T p
  size := fun j w => blkScore_size S Y T p hyp.b_pos hyp.a_pos.le hyp.hab hyp.xi hyp.J0 hyp.Lr0
    hyp.rhoJ stepIn hyp.skip j w
  known := fun j _ _ h => blkScore_known S Y T p hd hyp.a_pos.le hyp.hab j h
  localTest := by
    intro j w _ _ _ hμ
    exact blk_localTest_core hd4 hall μ hist B S Y T p hd hyp stepIn hp cmp j w hμ

end Drift

end ORRW.Theorem11.Coupling
