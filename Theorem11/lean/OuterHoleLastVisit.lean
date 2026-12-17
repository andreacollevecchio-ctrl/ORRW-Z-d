/-
  Task 70.  UNCHECKED: not compiled with Lean 4.19.0 (no built mathlib in this workspace).

  The one-ball last-visit lemma (manuscript, paragraph "Local mass").

  A path `Y` and a tick `n`.  `E` is the set of admissible start locations and `q` the centre of a ball of
  radius `ε`.  Suppose every visit `j ≤ n` to `E ∩ B(q, ε)` with a complete window `j + h ≤ n + 1` has, inside
  the window `[j, j + h)`, a tick `w` with
     * `dist (Y w) (Y j) ≤ H`  (the step bound times the window length), and
     * the potential of the distinct cells visited through `w` and within `ρ'` of `Y w`, with pole `Y w`,
       at most `Kb` (a relaxed tick).
  If `2 ε + H < ρ'`, then the distinct visited cells in `E ∩ B(q, ε)` number at most
  `Kb (1 + 2ε + H)² + h`.

  Proof: let `j*` be the last eligible visit.  Every distinct cell first visited at or before `j*` is within
  `2ε + H` of the pole `Y w`, hence has potential contribution at least `(1 + 2ε + H)^{-2}`.  Every other
  distinct cell has all its visits among the ineligible ticks `j > n + 1 - h`, `j ≤ n`: fewer than `h`.
  If no eligible visit exists, all visits are ineligible, so at most `h - 1 ≤ h` cells.
-/
import RetryPotentialSplit

open Finset
open scoped Classical

namespace ORRW.Theorem11.Coupling

theorem last_visit_ball_count {α : Type*} [PseudoMetricSpace α] [DecidableEq α] (Y : ℕ → α) (n h : ℕ)
    (E : α → Prop) (q : α) {ε H ρ' Kb : ℝ} (hε : 0 ≤ ε) (hH : 0 ≤ H) (hKb : 0 ≤ Kb)
    (fit : 2 * ε + H < ρ')
    (window : ∀ j, j ≤ n → E (Y j) → dist (Y j) q < ε → j + h ≤ n + 1 →
      ∃ w, j ≤ w ∧ w < j + h ∧ dist (Y w) (Y j) ≤ H ∧
        ∑ u ∈ ((Finset.range (w + 1)).image Y).filter (fun u => dist u (Y w) < ρ'),
          ((1 + dist u (Y w)) ^ 2)⁻¹ ≤ Kb)
    (A : Finset α) (hA : ∀ u ∈ A, ∃ j, j ≤ n ∧ Y j = u ∧ E u ∧ dist u q < ε) :
    (A.card : ℝ) ≤ Kb * (1 + 2 * ε + H) ^ 2 + h := by
  have hx : 0 < (1 + 2 * ε + H) ^ 2 := pow_pos (by linarith) 2
  obtain ⟨Early, hEarly⟩ : ∃ S : Finset ℕ, S = ((Finset.range (n + 1)).filter
      (fun j => E (Y j) ∧ dist (Y j) q < ε)).filter (fun j => j + h ≤ n + 1) := ⟨_, rfl⟩
  have memEarly : ∀ j, j ∈ Early ↔ j ≤ n ∧ E (Y j) ∧ dist (Y j) q < ε ∧ j + h ≤ n + 1 := by
    intro j
    rw [hEarly, Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨by omega, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨by omega, h2, h3⟩, h4⟩
  obtain ⟨Ae, hAe⟩ : ∃ S : Finset α, S = A.filter (fun u => ∃ j ∈ Early, Y j = u) := ⟨_, rfl⟩
  obtain ⟨Al, hAl⟩ : ∃ S : Finset α, S = A.filter (fun u => ¬ ∃ j ∈ Early, Y j = u) := ⟨_, rfl⟩
  have cover : A ⊆ Ae ∪ Al := by
    intro u hu
    rw [Finset.mem_union, hAe, hAl, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : ∃ j ∈ Early, Y j = u
    · exact Or.inl ⟨hu, h1⟩
    · exact Or.inr ⟨hu, h1⟩
  -- the ineligible visits
  have lateCard : (Al.card : ℝ) ≤ h := by
    have sub : Al ⊆ (Finset.Ico (n + 1 - h) (n + 1)).image Y := by
      intro u hu
      rw [hAl, Finset.mem_filter] at hu
      obtain ⟨huA, hno⟩ := hu
      obtain ⟨j, hjn, hY, hE, hd⟩ := hA u huA
      refine Finset.mem_image.mpr ⟨j, ?_, hY⟩
      rw [Finset.mem_Ico]
      have notEarly : ¬ j + h ≤ n + 1 := fun hle =>
        hno ⟨j, (memEarly j).2 ⟨hjn, by rw [hY]; exact hE, by rw [hY]; exact hd, hle⟩, hY⟩
      omega
    have c1 := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Nat.card_Ico] at c1
    have c2 : n + 1 - (n + 1 - h) ≤ h := by omega
    exact_mod_cast c1.trans c2
  -- the eligible visits
  have earlyCard : (Ae.card : ℝ) ≤ Kb * (1 + 2 * ε + H) ^ 2 := by
    rcases Early.eq_empty_or_nonempty with he | hne
    · have : Ae = ∅ := by
        rw [hAe]
        apply Finset.filter_eq_empty_iff.mpr
        intro u _ hex
        obtain ⟨j, hj, _⟩ := hex
        rw [he] at hj
        simp at hj
      rw [this, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hKb hx.le
    · obtain ⟨js, hjs⟩ : ∃ js, js = Early.max' hne := ⟨_, rfl⟩
      have jsmem : js ∈ Early := by rw [hjs]; exact Finset.max'_mem _ _
      have jsmax : ∀ j ∈ Early, j ≤ js := fun j hj => by rw [hjs]; exact Finset.le_max' _ _ hj
      obtain ⟨hjn, hjE, hjd, hjfit⟩ := (memEarly js).1 jsmem
      obtain ⟨w, hw1, _, hwd, hwsum⟩ := window js hjn hjE hjd hjfit
      have memAe : ∀ u ∈ Ae, ∃ j ∈ Early, Y j = u := by
        intro u hu
        rw [hAe, Finset.mem_filter] at hu
        exact hu.2
      have distBound : ∀ u ∈ Ae, dist u (Y w) ≤ 2 * ε + H := by
        intro u hu
        obtain ⟨j, hj, hjY⟩ := memAe u hu
        obtain ⟨_, _, hjd', _⟩ := (memEarly j).1 hj
        have a1 : dist u q < ε := by rw [← hjY]; exact hjd'
        have a3 := dist_triangle u q (Y js)
        have a4 := dist_triangle u (Y js) (Y w)
        have a5 : dist q (Y js) = dist (Y js) q := dist_comm _ _
        have a6 : dist (Y js) (Y w) = dist (Y w) (Y js) := dist_comm _ _
        linarith
      have sub : Ae ⊆ ((Finset.range (w + 1)).image Y).filter (fun u => dist u (Y w) < ρ') := by
        intro u hu
        obtain ⟨j, hj, hjY⟩ := memAe u hu
        have hle : j ≤ js := jsmax j hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hjY⟩, ?_⟩
        linarith [distBound u hu]
      have lower : (Ae.card : ℝ) * ((1 + 2 * ε + H) ^ 2)⁻¹ ≤
          ∑ u ∈ Ae, ((1 + dist u (Y w)) ^ 2)⁻¹ := by
        have key := Finset.card_nsmul_le_sum Ae (fun u => ((1 + dist u (Y w)) ^ 2)⁻¹)
          (((1 + 2 * ε + H) ^ 2)⁻¹) (fun u hu => by
            apply inv_anti₀ (by positivity)
            exact pow_le_pow_left₀ (by positivity) (by linarith [distBound u hu]) 2)
        rw [nsmul_eq_mul] at key
        exact key
      have upper : ∑ u ∈ Ae, ((1 + dist u (Y w)) ^ 2)⁻¹ ≤ Kb :=
        (Finset.sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => by positivity)).trans hwsum
      have both := mul_le_mul_of_nonneg_right (lower.trans upper) hx.le
      rw [mul_assoc, inv_mul_cancel₀ hx.ne', mul_one] at both
      exact both
  have total : A.card ≤ Ae.card + Al.card :=
    (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have totalR : (A.card : ℝ) ≤ Ae.card + Al.card := by exact_mod_cast total
  linarith

end ORRW.Theorem11.Coupling
