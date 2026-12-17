/-
  Task 74, parts B–E (coarse).  Good hits, their cover by tangent grids, reversal and the aggregate weights.

  Integrated against the cumulative sources. See the compiler and axiom logs in the bundle.

  Manuscript (proof of Lemma `flux`, case 1): "Round the first hit up to `n l²` and require motion within `l`
  of the hit until then ... Each resulting endpoint lies within `2l` of some net point `z`.  Reverse separately
  at each deterministic time `n l²` ... The reversed path avoids `F^{14l}` ... stays within `B_{1.7R}` and has
  the required final stay ... `c k^{1-2/d} l^{d-2} L² ≤ Σ_z Σ_n ∫_{B(z,2l)} g_{z,n}`.  Consequently
  `a_z = l^{-d} max_n ∫_{B(z,2l)} g_{z,n}` has sum at least `c k^{1-2/d}`."

  Integer observations throughout; one fixed Brownian motion `B`.
  * `goodHit`: forward histories from `x`: dwell in `B(c,.7R)` through the prefix `K₀`, first observed hit of
    `A = F^{16l}` at a window time `k ∈ [K₀, K₀+W]`, confinement in `B(c,1.6R)` through the hit, last step at
    most `l/4` (overshoot control), and the next `L` positions within `l/4` of the hit (rounding control).
  * `tangentGrid c R l K₀ F z n`: the reversed requirements at net point `z` and deterministic time `n`:
    endpoint within `7l/4` of `z`, clearance `> 14l` from EVERY flag, confinement `B(c,1.7R)`, and dwell in
    `B(c,.7R)` through `K₀`.  `measurable_tangentGrid`.
  * `goodHit_cover`: every good history lies in the forward grid event of some `(z, n)` with `z ∈ Z` (the tangent
    net of `EscapeTangentGeometry`) and `n` a multiple of `L` in `(k, k+L]`.
  * `reversedMass`, `reversed_escape`, `reversedMass_le_escape`, `reversedMass_le_indicator`: `g_{z,n}(y)`;
    it vanishes off `closedBall z (7l/4)` and is at most the coarse escape probability from `y` at time `n`.
  * `lintegral_reversedMass_le`: `∫ g_{z,n} ≤ vol(closedBall z (7l/4)) = (7l/4)^d vol(B(0,1))`.
  * `coarse_tangent_mass`: `∫⁻ P(goodHit x) dx ≤ Σ_{z∈Z} Σ_{n∈Ns} ∫⁻ g_{z,n}` (via `reversal_cover`).
  * `tangentWeight`, `aggregate_tangent_weights`: with `w_z = max_{n∈Ns} ∫⁻ g_{z,n}`,
    `∫⁻ P(goodHit x) dx ≤ (M+1) Σ_z w_z` and `w_z ≤ (7l/4)^d vol(B(0,1))`, `M = (K₀+W)/L + 1`.
-/
import EscapeTangentGeometry

open Set MeasureTheory Metric
open scoped Classical ENNReal

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.PathMaximum ORRW.Theorem11.Occupation

variable {d : ℕ}

section Grid

/-- **The reversed requirements at a net point** (as a condition on a grid of positions in forward order). -/
def tangentGrid {U : Finset (Cell d)} (c : Cell d) (R : ℕ) (ell : ℝ) (K0 : ℕ) (F : Finset U)
    (z : Cell d) (n : ℕ) : Set (Fin (n + 1) → Cell d) :=
  {γ | dist (γ (Fin.last n)) z ≤ 7 / 4 * ell ∧
    (∀ j : Fin (n + 1), ∀ u ∈ F, 14 * ell < dist (γ j) u.val) ∧
    (∀ j : Fin (n + 1), dist (γ j) c ≤ 1.7 * R) ∧
    (∀ j : Fin (n + 1), j.val ≤ K0 → dist (γ j) c ≤ 0.7 * R)}

theorem measurable_tangentGrid {U : Finset (Cell d)} (c : Cell d) (R : ℕ) (ell : ℝ) (K0 : ℕ)
    (F : Finset U) (z : Cell d) (n : ℕ) : MeasurableSet (tangentGrid c R ell K0 F z n) := by
  unfold tangentGrid
  simp only [Set.setOf_and, Set.setOf_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_le ((measurable_pi_apply _).dist measurable_const) measurable_const
  · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((measurable_pi_apply j).dist measurable_const)
  · exact MeasurableSet.iInter fun j =>
      measurableSet_le ((measurable_pi_apply j).dist measurable_const) measurable_const
  · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_pi_apply j).dist measurable_const) measurable_const

end Grid

section Paths

variable {Ξ : Type} [MeasurableSpace Ξ]

/-- **Good forward histories** from `x`. -/
def goodHit {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (c : Cell d) (R : ℕ) (ell : ℝ)
    (K0 W L : ℕ) (F : Finset U) (x : Cell d) : Set Ξ :=
  {b | ∃ k : ℕ, 0 < k ∧ K0 ≤ k ∧ k ≤ K0 + W ∧
    (∀ i ≤ K0, dist (x + B.path (i : ℝ) b) c ≤ 0.7 * R) ∧
    (∀ i < k, ∀ u ∈ F, 16 * ell < dist (x + B.path (i : ℝ) b) u.val) ∧
    (∀ i ≤ k, dist (x + B.path (i : ℝ) b) c ≤ 1.6 * R) ∧
    (∃ u ∈ F, dist (x + B.path (k : ℝ) b) u.val ≤ 16 * ell) ∧
    dist (x + B.path ((k - 1 : ℕ) : ℝ) b) (x + B.path (k : ℝ) b) ≤ ell / 4 ∧
    (∀ i ≤ L, dist (x + B.path ((k + i : ℕ) : ℝ) b) (x + B.path (k : ℝ) b) ≤ ell / 4)}

/-- The deterministic rounding times: multiples of `L` from `K₀` up to `L ((K₀+W)/L + 1)`. -/
def roundTimes (K0 W L : ℕ) : Finset ℕ :=
  ((Finset.range ((K0 + W) / L + 2)).image (fun m => L * m)).filter (fun n => K0 ≤ n)

/-- **Every good history is covered by a tangent grid event.** -/
theorem goodHit_cover {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (c : Cell d) (R : ℕ)
    {ell : ℝ} (hell : 0 < ell) (K0 W L : ℕ) (hL : 1 ≤ L) (F : Finset U) {ρK : ℝ}
    (hρ : 1.6 * (R : ℝ) + ell / 4 ≤ ρK) (hconf : 1.6 * (R : ℝ) + ell / 4 ≤ 1.7 * R)
    (Z : Finset (Cell d))
    (net : ∀ s ∈ boundaryPiece (F.image Subtype.val) c ρK (16 * ell), ∃ z ∈ Z, dist s z < 5 / 4 * ell)
    (x : Cell d) :
    goodHit B c R ell K0 W L F x ⊆ ⋃ i ∈ Z ×ˢ roundTimes K0 W L,
      {b | (fun j : Fin (i.2 + 1) => x + B.path (j.val : ℝ) b) ∈ tangentGrid c R ell K0 F i.1 i.2} := by
  intro b hb
  obtain ⟨k, kpos, hk, hkW, dwell, avoid, conf, ⟨u0, hu0, hhit⟩, step, stay⟩ := hb
  let F' := F.image Subtype.val
  have hF' : F'.Nonempty := ⟨u0.val, Finset.mem_image_of_mem _ hu0⟩
  set p := x + B.path ((k - 1 : ℕ) : ℝ) b with hp
  set q := x + B.path (k : ℝ) b with hq
  have hpA : 16 * ell < infDist p (F' : Set (Cell d)) := by
    apply infDist_gt_of_not_mem F' hF'
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact avoid (k - 1) (by omega) u hu
  have hqA : infDist q (F' : Set (Cell d)) ≤ 16 * ell :=
    infDist_le_of_mem F' ⟨u0.val, Finset.mem_image_of_mem _ hu0, hhit⟩
  obtain ⟨s, hs, hsq⟩ := exists_crossing F' hpA hqA
  have hsq' : dist s q ≤ ell / 4 := hsq.trans step
  have qc : dist q c ≤ 1.6 * R := conf k le_rfl
  have sc : dist s c ≤ ρK := by linarith [dist_triangle s q c]
  obtain ⟨z, hz, hsz⟩ := net s ⟨Metric.mem_closedBall.mpr sc, hs⟩
  have clear := (nearest_flag F' hF' hs).2
  -- the rounded time
  obtain ⟨n, hn⟩ : ∃ n, n = L * (k / L + 1) := ⟨_, rfl⟩
  have kn : k < n := by rw [hn]; exact Nat.lt_mul_div_succ k (by omega)
  have nk : n ≤ k + L := by
    rw [hn, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le k L
    omega
  have nmem : n ∈ roundTimes K0 W L := by
    refine Finset.mem_filter.mpr ⟨?_,hk.trans kn.le⟩
    refine Finset.mem_image.mpr ⟨k / L + 1, Finset.mem_range.mpr ?_, hn.symm⟩
    have : k / L ≤ (K0 + W) / L := Nat.div_le_div_right hkW
    omega
  -- positions after the hit
  have after : ∀ j : ℕ, k ≤ j → j ≤ n → dist (x + B.path (j : ℝ) b) q ≤ ell / 4 := by
    intro j h1 h2
    have e : k + (j - k) = j := Nat.add_sub_of_le h1
    have h := stay (j - k) (by omega)
    rw [e] at h
    exact h
  refine Set.mem_iUnion₂.mpr ⟨(z, n), Finset.mem_product.mpr ⟨hz, nmem⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show dist (x + B.path ((Fin.last n).val : ℝ) b) z ≤ 7 / 4 * ell
    have h1 := after n kn.le le_rfl
    have h2 := dist_triangle4 (x + B.path ((Fin.last n).val : ℝ) b) q s z
    rw [dist_comm q s] at h2
    have : (Fin.last n).val = n := rfl
    rw [this] at h2 ⊢
    linarith [h1, hsq', hsz]
  · intro j u hu
    show 14 * ell < dist (x + B.path (j.val : ℝ) b) u.val
    by_cases hj : j.val < k
    · exact lt_trans (by linarith) (avoid j.val hj u hu)
    · have h1 := after j.val (not_lt.mp hj) (Nat.lt_succ_iff.mp j.isLt)
      have h2 := clear u.val (Finset.mem_image_of_mem _ hu)
      have h3 := dist_triangle s (x + B.path (j.val : ℝ) b) u.val
      have h4 := dist_triangle s q (x + B.path (j.val : ℝ) b)
      rw [dist_comm q (x + B.path (j.val : ℝ) b)] at h4
      linarith [h1, h2, h3, h4, hsq']
  · intro j
    show dist (x + B.path (j.val : ℝ) b) c ≤ 1.7 * R
    by_cases hj : j.val ≤ k
    · have := conf j.val hj
      have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      linarith
    · have h1 := after j.val (by omega) (Nat.lt_succ_iff.mp j.isLt)
      linarith [dist_triangle (x + B.path (j.val : ℝ) b) q c, qc]
  · intro j hj
    exact dwell j.val hj

/-- `g_{z,n}(y)`: the probability that the path from `y`, read backwards from time `n`, meets the reversed
requirements at `z`. -/
noncomputable def reversedMass {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (c : Cell d) (R : ℕ)
    (ell : ℝ) (K0 : ℕ) (F : Finset U) (z : Cell d) (n : ℕ) (y : Cell d) : ℝ≥0∞ :=
  B.law {b | (fun j : Fin (n + 1) => y + B.path ((n - j.val : ℕ) : ℝ) b) ∈ tangentGrid c R ell K0 F z n}

/-- **The reversed requirements are a coarse escape from `y`** at the deterministic time `n`, and `y` lies
within `7l/4` of the net point. -/
theorem reversed_escape {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (c : Cell d) (R : ℕ)
    {ell : ℝ} (hell : 0 ≤ ell) (K0 : ℕ) (hK : (R : ℝ) ^ 2 / 25 ≤ K0) (F : Finset U) (z : Cell d)
    (n : ℕ) (y : Cell d) (b : Ξ)
    (h : (fun j : Fin (n + 1) => y + B.path ((n - j.val : ℕ) : ℝ) b) ∈ tangentGrid c R ell K0 F z n) :
    dist y z ≤ 7 / 4 * ell ∧ coarseEscapeEvent B c R F ell n y b := by
  obtain ⟨hend, havoid, hconf, hdwell⟩ := h
  have key : ∀ i ≤ n, y + B.path (i : ℝ) b =
      (fun j : Fin (n + 1) => y + B.path ((n - j.val : ℕ) : ℝ) b) ⟨n - i, by omega⟩ := by
    intro i hi
    show y + B.path (i : ℝ) b = y + B.path ((n - (n - i) : ℕ) : ℝ) b
    rw [Nat.sub_sub_self hi]
  refine ⟨?_, ?_⟩
  · have e : (fun j : Fin (n + 1) => y + B.path ((n - j.val : ℕ) : ℝ) b) (Fin.last n) = y := by
      show y + B.path ((n - n : ℕ) : ℝ) b = y
      rw [Nat.sub_self, Nat.cast_zero, B.zero, add_zero]
    calc dist y z = dist ((fun j : Fin (n + 1) => y + B.path ((n - j.val : ℕ) : ℝ) b) (Fin.last n)) z := by
          rw [e]
      _ ≤ 7 / 4 * ell := hend
  unfold coarseEscapeEvent
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [key i hi, ← dist_eq_norm]
    refine ⟨(hconf _).trans (by have := Nat.cast_nonneg (α := ℝ) R; linarith), fun u hu => ?_⟩
    exact lt_of_le_of_lt (by linarith) (havoid _ u hu)
  · intro i hi hti
    rw [key i hi, ← dist_eq_norm]
    have hnat : n - i ≤ K0 := by
      have h1 : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := by rw [Nat.cast_sub hi]
      have h2 : ((n - i : ℕ) : ℝ) ≤ K0 := by rw [h1]; linarith
      exact_mod_cast h2
    have := hdwell ⟨n - i, by omega⟩ hnat
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    linarith

theorem reversedMass_le_escape {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (c : Cell d) (R : ℕ)
    {ell : ℝ} (hell : 0 ≤ ell) (K0 : ℕ) (hK : (R : ℝ) ^ 2 / 25 ≤ K0) (F : Finset U) (z : Cell d)
    (n : ℕ) (y : Cell d) :
    reversedMass B c R ell K0 F z n y ≤ B.law {b | coarseEscapeEvent B c R F ell n y b} :=
  measure_mono (fun b hb => (reversed_escape B c R hell K0 hK F z n y b hb).2)

theorem reversedMass_le_indicator {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (c : Cell d)
    (R : ℕ) {ell : ℝ} (hell : 0 ≤ ell) (K0 : ℕ) (hK : (R : ℝ) ^ 2 / 25 ≤ K0) (F : Finset U)
    (z : Cell d) (n : ℕ) (y : Cell d) :
    reversedMass B c R ell K0 F z n y ≤ (closedBall z (7 / 4 * ell)).indicator 1 y := by
  haveI := B.probability
  by_cases hy : y ∈ closedBall z (7 / 4 * ell)
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    exact prob_le_one
  · rw [Set.indicator_of_not_mem hy]
    have e : {b | (fun j : Fin (n + 1) => y + B.path ((n - j.val : ℕ) : ℝ) b) ∈
        tangentGrid c R ell K0 F z n} = ∅ := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hb
      exact hy (Metric.mem_closedBall.mpr (reversed_escape B c R hell K0 hK F z n y b hb).1)
    unfold reversedMass
    rw [e, measure_empty]

/-- **Upper bound on each reversed integral**: `∫ g_{z,n} ≤ (7l/4)^d vol(B(0,1))`. -/
theorem lintegral_reversedMass_le {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (c : Cell d)
    (R : ℕ) {ell : ℝ} (hell : 0 ≤ ell) (K0 : ℕ) (hK : (R : ℝ) ^ 2 / 25 ≤ K0) (F : Finset U)
    (z : Cell d) (n : ℕ) :
    ∫⁻ y, reversedMass B c R ell K0 F z n y ∂volume ≤
      ENNReal.ofReal ((7 / 4 * ell) ^ d) * volume (ball (0 : Cell d) 1) := by
  calc ∫⁻ y, reversedMass B c R ell K0 F z n y ∂volume
      ≤ ∫⁻ y, (closedBall z (7 / 4 * ell)).indicator 1 y ∂volume :=
        lintegral_mono (fun y => reversedMass_le_indicator B c R hell K0 hK F z n y)
    _ = volume (closedBall z (7 / 4 * ell)) := lintegral_indicator_one measurableSet_closedBall
    _ = ENNReal.ofReal ((7 / 4 * ell) ^ d) * volume (ball (0 : Cell d) 1) := by
        rw [Measure.addHaar_closedBall volume z (mul_nonneg (by norm_num) hell),
          finrank_euclideanSpace_fin]

/-- **Reversal of the good histories** (`reversal_cover` on the tangent grids). -/
theorem coarse_tangent_mass {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (c : Cell d) (R : ℕ)
    {ell : ℝ} (hell : 0 < ell) (K0 W L : ℕ) (hL : 1 ≤ L) (F : Finset U) {ρK : ℝ}
    (hρ : 1.6 * (R : ℝ) + ell / 4 ≤ ρK) (hconf : 1.6 * (R : ℝ) + ell / 4 ≤ 1.7 * R)
    (Z : Finset (Cell d))
    (net : ∀ s ∈ boundaryPiece (F.image Subtype.val) c ρK (16 * ell), ∃ z ∈ Z, dist s z < 5 / 4 * ell) :
    ∫⁻ x, B.law (goodHit B c R ell K0 W L F x) ∂volume ≤
      ∑ i ∈ Z ×ˢ roundTimes K0 W L, ∫⁻ y, reversedMass B c R ell K0 F i.1 i.2 y ∂volume :=
  reversal_cover B (Z ×ˢ roundTimes K0 W L) (fun i => i.2)
    (fun i => tangentGrid c R ell K0 F i.1 i.2)
    (fun i _ => measurable_tangentGrid c R ell K0 F i.1 i.2)
    (goodHit B c R ell K0 W L F)
    (fun x => goodHit_cover B c R hell K0 W L hL F hρ hconf Z net x)

/-- The raw tangent weight `w_z = max_{n ∈ Ns} ∫ g_{z,n}` (so `a_z = l^{-d} w_z`). -/
noncomputable def tangentWeight {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (c : Cell d)
    (R : ℕ) (ell : ℝ) (K0 W L : ℕ) (F : Finset U) (z : Cell d) : ℝ≥0∞ :=
  (roundTimes K0 W L).sup (fun n => ∫⁻ y, reversedMass B c R ell K0 F z n y ∂volume)

theorem roundTimes_card (K0 W L : ℕ) : (roundTimes K0 W L).card ≤ (K0 + W) / L + 2 :=
  (Finset.card_filter_le ..).trans (Finset.card_image_le.trans (Finset.card_range _).le)

/-- **Aggregate tangent weights (coarse).**  The integrated mass of good histories is at most
`((K₀+W)/L + 2) Σ_z w_z`, and each weight is at most `(7l/4)^d vol(B(0,1))`. -/
theorem aggregate_tangent_weights {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (c : Cell d)
    (R : ℕ) {ell : ℝ} (hell : 0 < ell) (K0 W L : ℕ) (hL : 1 ≤ L) (hK : (R : ℝ) ^ 2 / 25 ≤ K0)
    (F : Finset U) {ρK : ℝ}
    (hρ : 1.6 * (R : ℝ) + ell / 4 ≤ ρK) (hconf : 1.6 * (R : ℝ) + ell / 4 ≤ 1.7 * R)
    (Z : Finset (Cell d))
    (net : ∀ s ∈ boundaryPiece (F.image Subtype.val) c ρK (16 * ell), ∃ z ∈ Z, dist s z < 5 / 4 * ell) :
    (∫⁻ x, B.law (goodHit B c R ell K0 W L F x) ∂volume ≤
      (((K0 + W) / L + 2 : ℕ) : ℝ≥0∞) * ∑ z ∈ Z, tangentWeight B c R ell K0 W L F z) ∧
    ∀ z, tangentWeight B c R ell K0 W L F z ≤
      ENNReal.ofReal ((7 / 4 * ell) ^ d) * volume (ball (0 : Cell d) 1) := by
  refine ⟨?_, fun z => Finset.sup_le (fun n _ =>
    lintegral_reversedMass_le B c R hell.le K0 hK F z n)⟩
  refine (coarse_tangent_mass B c R hell K0 W L hL F hρ hconf Z net).trans ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum (fun z _ => ?_)
  calc ∑ n ∈ roundTimes K0 W L, ∫⁻ y, reversedMass B c R ell K0 F z n y ∂volume
      ≤ (roundTimes K0 W L).card • tangentWeight B c R ell K0 W L F z :=
        Finset.sum_le_card_nsmul _ _ _ (fun n hn => Finset.le_sup (f := fun n =>
          ∫⁻ y, reversedMass B c R ell K0 F z n y ∂volume) hn)
    _ = ((roundTimes K0 W L).card : ℝ≥0∞) * tangentWeight B c R ell K0 W L F z := nsmul_eq_mul _ _
    _ ≤ (((K0 + W) / L + 2 : ℕ) : ℝ≥0∞) * tangentWeight B c R ell K0 W L F z :=
        mul_le_mul' (by exact_mod_cast roundTimes_card K0 W L) le_rfl

end Paths

end ORRW.Theorem11.Coupling
