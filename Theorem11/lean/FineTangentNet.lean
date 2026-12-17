/-
  Task 75, part 2.  The fine tangent net and the cover of retained histories.


  * `fineRadius`, `fine_level_mem`: every point at infimal distance exactly `16 l` from the
    complete flag set lies in one fixed closed ball, so the whole level surface is a single
    compact `boundaryPiece`.
  * `exists_fine_tangent_net`: a finite `l`-separated set on the level surface that comes
    within `5l/4` of every point of it.
  * `fineRoundTimes`: the multiples `l²(m+1)`, `m ≤ a²`; at most `a²+1` of them, each at most
    `(a l)² + l²`.
  * `fineBuffered_cover`: every retained history from `y` lies in the forward event
    `fineTangentGrid F z l a n H J` for some net point `z` and the rounded time
    `n = l²(⌊k/l²⌋+1) ∈ (k, k+l²]`, including when `k` is already a multiple of `l²`.

  Inequalities checked in `fineBuffered_cover` (with `s` the crossing point of the last step
  and `q = X_k`): `dist s q ≤ l/4`, `dist s z < 5l/4`, so `dist q z ≤ 3l/2`;
  endpoint `dist X_n z ≤ l/4 + l/4 + 5l/4 = 7l/4 ≤ 2l`;
  clearance `> 16l > 8l` before `k`, and `≥ 16l − l/2 > 8l` on `[k, n]`;
  displacement `dist X_i z ≤ JL + JL + 3l/2 ≤ (2J+3)L` for `i ≤ k` (uses `l ≤ L`) and
  `≤ 7l/4 ≤ (2J+3)L` on `(k, n]` (uses `J ≥ 0`); start `X_0 = y` at distance `≥ H l`.
-/
import FineBufferedEvent
import FineEscapeSupport
import EscapeTangentGeometry
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Metric

/-- A radius containing the whole level surface at distance `16 l` from the flags. -/
noncomputable def fineRadius (F : Finset U) (l : ℕ) : ℝ :=
  16 * (l : ℝ) + ∑ v ∈ F.image Subtype.val, dist v (0 : Cell d)

theorem fine_level_mem (F : Finset U) (l : ℕ)
    (hF : (F.image Subtype.val).Nonempty) {s : Cell d}
    (hs : infDist s ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16 * (l : ℝ)) :
    s ∈ boundaryPiece (F.image Subtype.val) 0 (fineRadius F l) (16 * (l : ℝ)) := by
  obtain ⟨⟨v, hv, hsv⟩, _⟩ := nearest_flag (F.image Subtype.val) hF hs
  refine ⟨mem_closedBall.mpr ?_, hs⟩
  have h2 : dist v (0 : Cell d) ≤ ∑ w ∈ F.image Subtype.val, dist w (0 : Cell d) :=
    Finset.single_le_sum (f := fun w : Cell d => dist w (0 : Cell d)) (fun _ _ => dist_nonneg) hv
  have h3 := dist_triangle s v (0 : Cell d)
  unfold fineRadius
  linarith

/-- **The fine tangent net** on the level surface `{s | infDist s F = 16 l}` of the complete
flag set. -/
theorem exists_fine_tangent_net (F : Finset U) {l : ℕ} (lp : 1 ≤ l) :
    ∃ Z : Finset (Cell d),
      (↑Z : Set (Cell d)) ⊆ boundaryPiece (F.image Subtype.val) 0 (fineRadius F l) (16 * (l : ℝ)) ∧
      (∀ y ∈ Z, ∀ z ∈ Z, y ≠ z → (l : ℝ) ≤ dist y z) ∧
      ∀ s ∈ boundaryPiece (F.image Subtype.val) 0 (fineRadius F l) (16 * (l : ℝ)),
        ∃ z ∈ Z, dist s z < 5 / 4 * (l : ℝ) :=
  exists_tangent_net (F.image Subtype.val) 0 (fineRadius F l) (16 * (l : ℝ))
    (Nat.cast_pos.mpr (by omega))

/-- The deterministic rounded times `l²(m+1)` with `m ≤ a²`. -/
def fineRoundTimes (l a : ℕ) : Finset ℕ :=
  (Finset.range (a ^ 2 + 1)).image (fun m => l ^ 2 * (m + 1))

theorem fineRoundTimes_card (l a : ℕ) : (fineRoundTimes l a).card ≤ a ^ 2 + 1 :=
  Finset.card_image_le.trans (Finset.card_range _).le

theorem fineRoundTimes_nonempty (l a : ℕ) : (fineRoundTimes l a).Nonempty :=
  ⟨l ^ 2 * (0 + 1), Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩⟩

theorem fineRoundTimes_le {l a n : ℕ} (hn : n ∈ fineRoundTimes l a) :
    n ≤ (a * l) ^ 2 + l ^ 2 := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
  have h1 : m + 1 ≤ a ^ 2 + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
  calc l ^ 2 * (m + 1) ≤ l ^ 2 * (a ^ 2 + 1) := Nat.mul_le_mul_left (l ^ 2) h1
    _ = (a * l) ^ 2 + l ^ 2 := by ring

/-- **Every retained fine history is covered by a forward fine tangent grid event.** -/
theorem fineBuffered_cover (B : OccupationBrownian d Ξ) (F : Finset U) {l a : ℕ}
    (lp : 1 ≤ l) (ap : 1 ≤ a) {H J : ℝ} (hJ : 0 ≤ J) (Z : Finset (Cell d))
    (net : ∀ s ∈ boundaryPiece (F.image Subtype.val) 0 (fineRadius F l) (16 * (l : ℝ)),
      ∃ z ∈ Z, dist s z < 5 / 4 * (l : ℝ))
    (y : Cell d) :
    fineBuffered B F l a H J y ⊆ ⋃ i ∈ Z ×ˢ fineRoundTimes l a,
      {b | (fun j : Fin (i.2 + 1) => y + B.path (j.val : ℝ) b) ∈
        fineTangentGrid F i.1 l a i.2 H J} := by
  intro b hb
  obtain ⟨far, k, k1, kL, avoid, ⟨u0, hu0, hhit⟩, disp, step, stay⟩ := hb
  let F' := F.image Subtype.val
  have hF' : F'.Nonempty := ⟨u0.val, Finset.mem_image_of_mem _ hu0⟩
  have hl : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  set p := y + B.path ((k - 1 : ℕ) : ℝ) b
  set q := y + B.path (k : ℝ) b
  have hpA : 16 * (l : ℝ) < infDist p (F' : Set (Cell d)) := by
    apply infDist_gt_of_not_mem F' hF'
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact avoid (k - 1) (by omega) u hu
  have hqA : infDist q (F' : Set (Cell d)) ≤ 16 * (l : ℝ) :=
    infDist_le_of_mem F' ⟨u0.val, Finset.mem_image_of_mem _ hu0, hhit⟩
  obtain ⟨s, hs, hsq⟩ := exists_crossing F' hpA hqA
  have hsq' : dist s q ≤ (l : ℝ) / 4 := hsq.trans step
  obtain ⟨z, hz, hsz⟩ := net s (fine_level_mem F l hF' hs)
  have clear := (nearest_flag F' hF' hs).2
  have hXk : dist q z ≤ 3 / 2 * (l : ℝ) := by
    have t := dist_triangle q s z
    rw [dist_comm q s] at t
    linarith
  -- the rounded time
  obtain ⟨n, hn⟩ : ∃ n, n = l ^ 2 * (k / l ^ 2 + 1) := ⟨_, rfl⟩
  have l2 : 0 < l ^ 2 := pow_pos (by omega) 2
  have kn : k < n := by rw [hn]; exact Nat.lt_mul_div_succ k l2
  have nk : n ≤ k + l ^ 2 := by
    rw [hn, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le k (l ^ 2)) _
  have nmem : n ∈ fineRoundTimes l a := by
    refine Finset.mem_image.mpr ⟨k / l ^ 2, Finset.mem_range.mpr ?_, hn.symm⟩
    have e : (a * l) ^ 2 = l ^ 2 * a ^ 2 := by ring
    have hk : k ≤ l ^ 2 * a ^ 2 := by rw [← e]; exact kL
    exact Nat.lt_succ_of_le (Nat.div_le_of_le_mul hk)
  -- positions after the hit
  have after : ∀ j : ℕ, k ≤ j → j ≤ n → dist (y + B.path (j : ℝ) b) q ≤ (l : ℝ) / 4 := by
    intro j h1 h2
    have e : k + (j - k) = j := Nat.add_sub_of_le h1
    have h := stay (j - k) (by omega)
    rw [e] at h
    exact h
  have hLl : (l : ℝ) ≤ ((a * l : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left l ap
  have hL0 : (0 : ℝ) ≤ ((a * l : ℕ) : ℝ) := Nat.cast_nonneg _
  have hJL : 0 ≤ J * ((a * l : ℕ) : ℝ) := mul_nonneg hJ hL0
  refine Set.mem_iUnion₂.mpr ⟨(z, n), Finset.mem_product.mpr ⟨hz, nmem⟩, ?_⟩
  refine ⟨?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · -- endpoint within `2 l` of the net point
    show dist (y + B.path (n : ℝ) b) z ≤ 2 * (l : ℝ)
    have h1 := after n kn.le le_rfl
    have h2 := dist_triangle4 (y + B.path (n : ℝ) b) q s z
    rw [dist_comm q s] at h2
    linarith
  · -- displacement from the net point
    show dist (y + B.path (i.val : ℝ) b) z ≤ (2 * J + 3) * ((a * l : ℕ) : ℝ)
    by_cases hi : i.val ≤ k
    · have h1 : dist (y + B.path (i.val : ℝ) b) y ≤ J * ((a * l : ℕ) : ℝ) := disp i.val hi
      have h2 : dist q y ≤ J * ((a * l : ℕ) : ℝ) := disp k le_rfl
      have t1 := dist_triangle (y + B.path (i.val : ℝ) b) y z
      have t2 := dist_triangle y q z
      rw [dist_comm y q] at t2
      linarith
    · have h1 := after i.val (by omega) (Nat.lt_succ_iff.mp i.isLt)
      have t1 := dist_triangle (y + B.path (i.val : ℝ) b) q z
      linarith
  · -- clearance from every flag
    intro u hu
    show 8 * (l : ℝ) < dist (y + B.path (i.val : ℝ) b) u.val
    by_cases hi : i.val < k
    · exact lt_of_le_of_lt (by linarith) (avoid i.val hi u hu)
    · have h1 := after i.val (not_lt.mp hi) (Nat.lt_succ_iff.mp i.isLt)
      have h2 := clear u.val (Finset.mem_image_of_mem _ hu)
      have h3 := dist_triangle s (y + B.path (i.val : ℝ) b) u.val
      have h4 := dist_triangle s q (y + B.path (i.val : ℝ) b)
      rw [dist_comm q (y + B.path (i.val : ℝ) b)] at h4
      linarith
  · -- the start is far from every flag
    intro u hu
    have h0 : y + B.path (((0 : Fin (n + 1)).val : ℕ) : ℝ) b = y := by
      simp only [Fin.val_zero, Nat.cast_zero, B.zero, add_zero]
    calc H * (l : ℝ) ≤ dist y u.val := far u hu
      _ = dist (y + B.path (((0 : Fin (n + 1)).val : ℕ) : ℝ) b) u.val := by rw [h0]

end ORRW.Theorem11.Coupling
