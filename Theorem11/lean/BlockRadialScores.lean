/-
  Task 71, part 2.  The deterministic radial score inequalities of the canonical blocks.

  UNCHECKED: this file has not been compiled by its author (no built mathlib was available).

  Manuscript: `ORRW.tex`, proof of Lemma `log`: "For any initial segment of blocks their increments sum
  to at most `log(5R/(Dr)) + C_ξ(1 + number of excursions)` by telescoping, since later entrance radii are
  at least `ξR/3`", and "After the first, every entrance is within `J` of the boundary of `B_{tR}` because
  the holes are well inside and parent resets occur only at the distant boundary."

  With `φ j = log √((D r)² + |Y(blkStart j) - p|²)` (the `φ` of `lemma35` for `blkPieces`):
  * `reentry_far`: an entrance after an excursion end has norm at least `tR - J`;
  * `blk_step_score`: for an actual block followed by an actual block,
    `score ≤ φ(next) - φ(this) + (β if the block is the last one of its excursion)`;
  * `blk_geometry`: the first two conjuncts of the `geometry` hypothesis of `lemma35`, for every
    initial segment of actual blocks, with `α ≥ log 5 + 1` and `β ≥ 2 + log 5 - log(ξ/3)`.

  The third conjunct of `geometry` (the number of resets is at most `N + 1`) is not proved here; the
  reset predicate is `blkReset` (the block is the last block of its excursion).

  Explicit geometric inputs: `stepIn` (one ordinary tick moves by at most `J` while the walk is in
  `B_{ρ_J}`), `farStay` (from outside `B_{ρ_J}` the next tick before `T` is not in `B_{tR}`: parent resets do
  not return the walk into the retained ball), `hcen` (the `Lr` holes plus one jump are inside `B_{tR}`).
-/
import ObservableBlocks

open Set
open scoped Classical

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation

section Radial

variable {d : ℕ}

theorem phi_eq (b : ℝ) (p x : EuclideanSpace ℝ (Fin d)) :
    Real.log (Real.sqrt (b ^ 2 + dist x p ^ 2)) = fl b p x := by
  unfold fl rr vr
  rw [dist_eq_norm]

theorem fl_upper {b R : ℝ} (hb : 0 < b) (hR : 0 < R) (hbR : b ≤ R)
    {p x : EuclideanSpace ℝ (Fin d)} (hx : ‖x - p‖ ≤ 4 * R) :
    fl b p x ≤ Real.log 5 + Real.log R := by
  have h1 : rr b p x ≤ 5 * R := by
    unfold rr
    rw [Real.sqrt_le_left (show (0 : ℝ) ≤ 5 * R by linarith)]
    unfold vr
    have h2 := pow_le_pow_left₀ hb.le hbR 2
    have h3 := pow_le_pow_left₀ (norm_nonneg (x - p)) hx 2
    nlinarith [h2, h3, sq_nonneg R]
  unfold fl
  calc Real.log (rr b p x) ≤ Real.log (5 * R) := Real.log_le_log (rr_pos hb p x) h1
    _ = Real.log 5 + Real.log R := Real.log_mul (by norm_num) hR.ne'

theorem fl_nonneg {b : ℝ} (hb : 1 ≤ b) (p x : EuclideanSpace ℝ (Fin d)) : 0 ≤ fl b p x := by
  unfold fl
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  exact Real.log_nonneg (hb.trans (le_rr hb0 p x))

theorem fl_lower_far {b c : ℝ} (hc : 0 < c) {p x : EuclideanSpace ℝ (Fin d)}
    (hx : c ≤ ‖x - p‖) : Real.log c ≤ fl b p x := by
  unfold fl
  exact Real.log_le_log hc (hx.trans (norm_le_rr p x))

end Radial

section Geometry

variable {d : ℕ} {Ω : Type*} (S : BlockSetup d) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
  (p : EuclideanSpace ℝ (Fin d))

/-- **Entrances after an excursion end are near the boundary of `B_{tR}`.**  If the walk is outside
`B_{(t+ξ/2)R}` at the tick `e`, the first entrance tick `k ≥ e` into `B_{tR} ∖ U_L` before `T` has
`‖Y k‖ ≥ tR - J`. -/
theorem reentry_far {J ρJ : ℝ} (hξ : 0 ≤ S.ξ)
    (stepIn : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j + 1)) ≤ J)
    (farStay : ∀ w j, j + 1 < T w → ρJ < ‖Y w j‖ → S.t * S.R < ‖Y w (j + 1)‖)
    (hcen : ∀ u ∈ S.centres, ‖u‖ + S.L * S.r + J ≤ S.t * S.R)
    {w : Ω} {e : ℕ} (hexit : S.rho < ‖Y w e‖)
    (hk : firstFrom e (entryQ S.entry Y T w) < T w) :
    S.t * S.R - J ≤ ‖Y w (firstFrom e (entryQ S.entry Y T w))‖ := by
  have hspec := firstFrom_spec (entry_ex S Y T w e)
  obtain ⟨k, hkdef⟩ : ∃ k, k = firstFrom e (entryQ S.entry Y T w) := ⟨_, rfl⟩
  rw [← hkdef] at hk hspec ⊢
  obtain ⟨hek, hQ⟩ := hspec
  have hin : Y w k ∈ S.entry := by
    rcases hQ with ⟨_, h⟩ | h
    · exact h
    · exact absurd h (not_le.2 hk)
  have hkn : ‖Y w k‖ ≤ S.t * S.R := excEntry_norm S.centres S.r S.R hin
  have htρ := S.tR_le_rho hξ
  have hne : e ≠ k := by
    intro h
    rw [h] at hexit
    linarith [hexit, hkn, htρ]
  have hlt : e < k := lt_of_le_of_ne hek hne
  have out : ∀ i, e ≤ i → i < k → S.t * S.R < ‖Y w i‖ := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      linarith [hexit, htρ]
    | succ i hei ih =>
      intro hik
      have hprev := ih (by omega)
      have hiT : i + 1 < T w := by omega
      have hik' : i + 1 < firstFrom e (entryQ S.entry Y T w) := by
        rw [← hkdef]
        exact hik
      have hnot : ¬ entryQ S.entry Y T w (i + 1) := firstFrom_not hik' (by omega)
      by_contra hcon
      have hle : ‖Y w (i + 1)‖ ≤ S.t * S.R := not_lt.1 hcon
      have hhole : ¬ (Y w (i + 1) ∈ outsideHoles S.centres (S.L * (S.r : ℝ))) := by
        intro hout
        exact hnot (Or.inl ⟨hiT, ⟨mem_closedBall_zero_iff.2 hle, hout⟩⟩)
      have hex : ∃ u ∈ S.centres, dist (Y w (i + 1)) u ≤ S.L * (S.r : ℝ) := by
        by_contra hno
        exact hhole (fun u hu => not_le.1 (fun hle' => hno ⟨u, hu, hle'⟩))
      obtain ⟨u, hu, hdu⟩ := hex
      by_cases hbig : ‖Y w i‖ ≤ ρJ
      · have hstep := stepIn w i (by omega) hbig
        have h1 := norm_sub_norm_le (Y w i) (Y w (i + 1))
        rw [← dist_eq_norm] at h1
        have h2 := norm_sub_norm_le (Y w (i + 1)) u
        rw [← dist_eq_norm] at h2
        linarith [hcen u hu, hprev, hstep, h1, h2, hdu]
      · exact hcon (farStay w i hiT (not_le.1 hbig))
  have hprev := out (k - 1) (by omega) (by omega)
  have ek : k - 1 + 1 = k := by omega
  by_cases hbig : ‖Y w (k - 1)‖ ≤ ρJ
  · have hstep := stepIn w (k - 1) (by omega) hbig
    rw [ek] at hstep
    have h1 := norm_sub_norm_le (Y w (k - 1)) (Y w k)
    rw [← dist_eq_norm] at h1
    linarith [hprev, hstep, h1]
  · have h1 := farStay w (k - 1) (by rw [ek]; exact hk) (not_le.1 hbig)
    rw [ek] at h1
    linarith [h1, hkn]

/-- **The score of one actual block followed by an actual block.** -/
theorem blk_step_score (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2)
    (hb : 0 < S.D * S.r) (hbR : S.D * S.r ≤ S.R) (hξ : 0 < S.ξ) (hR : 0 < (S.R : ℝ))
    {J ρJ : ℝ}
    (stepIn : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j + 1)) ≤ J)
    (farStay : ∀ w j, j + 1 < T w → ρJ < ‖Y w j‖ → S.t * S.R < ‖Y w (j + 1)‖)
    (hcen : ∀ u ∈ S.centres, ‖u‖ + S.L * S.r + J ≤ S.t * S.R)
    (hJξ : J ≤ S.ξ * S.R / 6) (hp : ‖p‖ ≤ (S.t - S.ξ / 2) * S.R)
    {β : ℝ} (hβ : 2 + Real.log 5 - Real.log (S.ξ / 3) ≤ β)
    {w : Ω} {t : ℕ} (hloc : ‖Y w t - p‖ ≤ 4 * S.R) (hnext : blkNext S Y T p w t < T w) :
    blockScore (blkCfg S Y T p w t) t ≤
      fl (S.D * S.r) p (Y w (blkNext S Y T p w t)) - fl (S.D * S.r) p (Y w t) +
        if blkResetAt S Y T p w t then β else 0 := by
  by_cases hbk : (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e
  · have hr : ¬ blkResetAt S Y T p w t := fun h => h hbk
    have hYn : (blkCfg S Y T p w t).Y ((blkCfg S Y T p w t).nextT t) =
        Y w ((blkCfg S Y T p w t).nextT t) :=
      blkCfg_Y_of_le S Y T p w (blkCfg_lt_next S Y T p ha hab w t).le
    have hYt : (blkCfg S Y T p w t).Y t = Y w t := blkCfg_Y_of_le S Y T p w le_rfl
    have e1 : blockScore (blkCfg S Y T p w t) t =
        fl (blkCfg S Y T p w t).b (blkCfg S Y T p w t).z (Y w ((blkCfg S Y T p w t).nextT t)) -
          fl (blkCfg S Y T p w t).b (blkCfg S Y T p w t).z (Y w t) := by
      unfold blockScore
      rw [if_pos hbk, hYn, hYt]
    rw [if_neg hr, add_zero, blkNext_of_lt S Y T p hbk]
    exact le_of_eq e1
  · have hr : blkResetAt S Y T p w t := hbk
    have e1 : blockScore (blkCfg S Y T p w t) t = 2 := by
      unfold blockScore
      rw [if_neg hbk]
    rw [blkNext_of_not S Y T p hbk] at hnext
    rw [if_pos hr, e1, blkNext_of_not S Y T p hbk]
    have heT : exitAfter S Y T w t < T w :=
      lt_of_le_of_lt (firstFrom_spec (entry_ex S Y T w (exitAfter S Y T w t))).1 hnext
    have hexit : S.rho < ‖Y w (exitAfter S Y T w t)‖ := by
      rcases exitAfter_exit S Y T w t with h | h
      · exact absurd h (not_le.2 heT)
      · exact h
    have hfar := reentry_far S Y T hξ.le stepIn farStay hcen hexit hnext
    obtain ⟨k, hk⟩ : ∃ k, k = firstFrom (exitAfter S Y T w t) (entryQ S.entry Y T w) := ⟨_, rfl⟩
    rw [← hk] at hfar ⊢
    have h1 := norm_sub_norm_le (Y w k) p
    have e2 : (S.t - S.ξ / 2) * (S.R : ℝ) = S.t * S.R - S.ξ * S.R / 2 := by ring
    have hdist : S.ξ * S.R / 3 ≤ ‖Y w k - p‖ := by linarith [hfar, h1, hp, hJξ, e2]
    have hlow : Real.log (S.ξ * S.R / 3) ≤ fl (S.D * S.r) p (Y w k) :=
      fl_lower_far (div_pos (mul_pos hξ hR) (by norm_num)) hdist
    have hsplit : Real.log (S.ξ * S.R / 3) = Real.log (S.ξ / 3) + Real.log S.R := by
      rw [show S.ξ * (S.R : ℝ) / 3 = S.ξ / 3 * S.R by ring]
      exact Real.log_mul (div_pos hξ (by norm_num)).ne' hR.ne'
    have hup := fl_upper hb hR hbR hloc
    linarith [hlow, hsplit, hup, hβ]

/-- **The radial inequalities of `lemma35` for the canonical blocks.**  For every initial segment of
actual blocks: the potential variation is at most `α log R`, and every score is at most the potential
increment plus the reset allowance `β` at the last block of an excursion. -/
theorem blk_geometry (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r) ^ 2)
    (hb1 : 1 ≤ S.D * S.r) (hbR : S.D * S.r ≤ S.R) (hξ : 0 < S.ξ) (ht2 : S.t ≤ 2)
    (hR : 0 < (S.R : ℝ)) (hlog : 1 ≤ Real.log S.R) {J ρJ : ℝ}
    (stepIn : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j + 1)) ≤ J)
    (farStay : ∀ w j, j + 1 < T w → ρJ < ‖Y w j‖ → S.t * S.R < ‖Y w (j + 1)‖)
    (hcen : ∀ u ∈ S.centres, ‖u‖ + S.L * S.r + J ≤ S.t * S.R)
    (hJξ : J ≤ S.ξ * S.R / 6) (hp : ‖p‖ ≤ (S.t - S.ξ / 2) * S.R)
    {α β : ℝ} (hα : Real.log 5 + 1 ≤ α) (hβ : 2 + Real.log 5 - Real.log (S.ξ / 3) ≤ β)
    (n : ℕ) (w : Ω) (hn : n < (blkPieces S Y T p ha hab w).count) :
    let φ := fun j => Real.log (Real.sqrt ((S.D * S.r) ^ 2 +
      dist ((blkPieces S Y T p ha hab w).centre j) p ^ 2))
    φ n - φ 0 ≤ α * Real.log S.R ∧
    (∀ j < n, blkScore S Y T p j w ≤
      φ (j + 1) - φ j + if blkReset S Y T p w j then β else 0) := by
  intro φ
  have hbpos : 0 < S.D * S.r := lt_of_lt_of_le zero_lt_one hb1
  have hφ : ∀ j, φ j = fl (S.D * S.r) p (Y w (blkStart S Y T p j w)) :=
    fun j => phi_eq (S.D * S.r) p (Y w (blkStart S Y T p j w))
  have hlive : ∀ j, j ≤ n → blkStart S Y T p j w < T w :=
    fun j hj => lt_blkCount S Y T p (lt_of_le_of_lt hj hn)
  have near : ∀ j, j ≤ n → ‖Y w (blkStart S Y T p j w) - p‖ ≤ 4 * S.R := by
    intro j hj
    have h1 := (blkStart_loc S Y T p ha hab hξ.le (hlive j hj)).2
    have h2 := norm_sub_le (Y w (blkStart S Y T p j w)) p
    have h3 : S.rho = (S.t + S.ξ / 2) * S.R := rfl
    have h4 := mul_le_mul_of_nonneg_right ht2 hR.le
    have e2 : (S.t - S.ξ / 2) * (S.R : ℝ) = S.t * S.R - S.ξ * S.R / 2 := by ring
    have e3 : (S.t + S.ξ / 2) * (S.R : ℝ) = S.t * S.R + S.ξ * S.R / 2 := by ring
    linarith [h1, h2, h3, h4, hp, e2, e3]
  constructor
  · have h1 : φ n ≤ Real.log 5 + Real.log S.R := by
      rw [hφ]
      exact fl_upper hbpos hR hbR (near n le_rfl)
    have h2 : 0 ≤ φ 0 := by
      rw [hφ]
      exact fl_nonneg hb1 p _
    have h3 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have h4 := mul_nonneg h3 (sub_nonneg.2 hlog)
    have h5 := mul_nonneg (sub_nonneg.2 hα) (le_trans zero_le_one hlog)
    nlinarith [h1, h2, h4, h5, hlog, hα]
  · intro j hj
    have live := hlive j hj.le
    have live1 := hlive (j + 1) (by omega)
    have hsucc := blkStart_succ_of_lt S Y T p live
    rw [hsucc] at live1
    have key := blk_step_score S Y T p ha hab hbpos hbR hξ hR stepIn farStay hcen hJξ hp hβ
      (near j hj.le) live1
    have hs : blkScore S Y T p j w =
        blockScore (blkCfg S Y T p w (blkStart S Y T p j w)) (blkStart S Y T p j w) := by
      unfold blkScore
      rw [if_pos live]
    rw [hs, hφ, hφ, hsucc]
    exact key

end Geometry

end ORRW.Theorem11.Coupling
