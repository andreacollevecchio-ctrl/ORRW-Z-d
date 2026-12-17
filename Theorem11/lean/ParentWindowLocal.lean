/-
  Task 57. Window-local control at re-entry.

  Window-local displacement.  `ParentFastRelaxation.ParentInputs` carries the field
  `hJ : ∀ j, dist (Y (j+1)) (Y j) ≤ J`, a bound on every pair of consecutive retained positions.  The
  restriction to the child ball does not give it: an excursion of the full walk outside the child ball
  is erased from the record, so two consecutive retained positions can be far apart.

  `parent_relaxed_of_child` uses `jump_dist` once, for `hdist1 : dist (Y j) (Y t) ≤ J * hr` at a tick
  `j ∈ [t, t + hr)` of the fine window started at `t`.  The bound is used twice: for the displacement at
  most `R/100` (`hJhr`) and in the `separation` estimate near the flag set.  Nothing else in
  `window_parent_relaxed`, `hguar_export` or `ordinary_window` refers to `hJ`.

  Here `WindowInputs` is `ParentInputs` without the field `hJ`.  The constant `J` and its scale relations
  (`hJ0`, `hJhr`, `hrL`) are kept: they are inequalities between numbers, not statements about the path.
  The window-local displacement is a separate hypothesis `hloc` of the lemmas that need it,
      `∀ j, t ≤ j → j < t + hr → dist (Y j) (Y t) ≤ J * hr`,
  required only at the starts `t` actually tested.

  * `parent_relaxed_of_childW`, `window_parent_relaxedW`, `hguar_exportW`, `ordinary_windowW`: the checked
    statements with `hJ` replaced by `hloc`; the proofs are those of `ParentFastRelaxation` and
    `ParentControllerStep` with the `jump_dist` block replaced by `hloc`.
  * `WindowInputs.ofParent`, `ofParent_hloc`: every `ParentInputs` is a `WindowInputs` satisfying `hloc`
    at every start, so the old statements are special cases.
-/
import ParentControllerStep

open Finset
open scoped Classical

namespace ORRW.ParentWindowLocal

open ORRW.ParentFastRelaxation ORRW.ParentWindowTiling

/-- The controller tests the open fine ball. The parent conclusion still controls
the closed parent ball. Points on the fine sphere enter the outer estimate. -/
def fineOpen {d : ℕ} (trace : ℕ → Finset (Ed d)) (Y : ℕ → Ed d)
    (ρ b K : ℝ) (j : ℕ) : Prop :=
  Vpot ((trace j).filter (fun y => dist y (Y j) < ρ*b)) (Y j) ≤ K*Real.log b

theorem fineOpen_of_closed {d : ℕ} {trace : ℕ → Finset (Ed d)} {Y : ℕ → Ed d}
    {ρ b K : ℝ} {j : ℕ} (h : RelaxedAt trace Y ρ b K j) : fineOpen trace Y ρ b K j := by
  unfold RelaxedAt Vpot at h
  unfold fineOpen Vpot
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) h
  intro y hy
  simp only [mem_filter] at hy ⊢
  exact ⟨hy.1,hy.2.le⟩

/-- `ParentInputs` without `hJ`: all data and inputs of the promotion step, except the bound on
consecutive retained positions. -/
structure WindowInputs (d : ℕ) where
  R : ℝ
  r : ℕ
  hr : ℕ
  T : ℕ
  ρ : ℝ
  K : ℝ
  D : ℝ
  Clog : ℝ
  Cnt : ℝ
  L : ℝ
  θ : ℝ
  ξ : ℝ
  J : ℝ
  η : ℝ
  p : ℝ
  Y : ℕ → Ed d
  trace : ℕ → Finset (Ed d)
  htrace : ∀ j, ∀ y ∈ trace j, ∃ i ≤ j, Y i = y
  H : Finset (Ed d)
  Flag : Set (Ed d)
  S : Finset (Ed d)
  -- scales
  hd : 2 ≤ d
  hR : 1 < R
  hr1 : 1 ≤ r
  hrR : (r : ℝ) ≤ R
  hhr : hr ≤ r
  hρ0 : 0 < ρ
  hρ : ρ ≤ 1 / 100
  hθ : 1.18 ≤ θ
  hξ : ξ < 0.1
  /-- a scale constant (the table's one-tick displacement bound); it constrains no retained position -/
  hJ0 : 0 ≤ J
  hJhr : J * hr ≤ R / 100
  hL : 1 ≤ L
  hClog : 0 ≤ Clog
  hCnt : 0 ≤ Cnt
  -- maximal separated subset of the final flags, and the list centres
  hmax : ∀ f ∈ Flag, ∃ q ∈ S, dist f q < r
  hH : ∀ u ∈ H, u ∈ Flag
  -- Packing of distinct retained cells in `U_L` at each tick.
  hcells : ∀ j (B : Finset (Ed d)), B ⊆ trace j → (∀ y ∈ B, ∃ u ∈ H, dist y u ≤ L * r) →
    (B.card : ℝ) ≤ Cnt * (L * r + 1) ^ d
  -- the logarithmic occupation estimate
  logEst : ∀ z : Ed d, ‖z‖ ≤ (θ - ξ / 2) * R →
    ∑ i ∈ (range (T + 1)).filter
        (fun i => ‖Y i‖ ≤ θ * R ∧ ∀ u ∈ H, L * r < dist (Y i) u),
      1 / (D ^ 2 * (r : ℝ) ^ 2 + dist (Y i) z ^ 2) ≤ Clog * Real.log R
  -- the child test at unflagged fine centres
  fineTest : ∀ t, ‖Y t‖ ≤ 1.01 * R → t + hr < T → Y t ∉ Flag →
    p * hr ≤ (((Ico t (t + hr)).filter (fineOpen trace Y ρ r K)).card : ℝ)
  -- large-`R` conditions and the choice of `K`
  hrL : 2 * (1 + J + L) ≤ r
  hrC : 4 * Cnt * (2 * L) ^ d ≤ (r : ℝ) ^ d
  hlogr : Real.log r ≤ 2 * η * Real.log R
  hη : η ≤ 1 / 6
  hlogR : 1 ≤ Real.log R
  hK : 3 * (1 + D ^ 2 / ρ ^ 2) * Clog + 3 < K

section Geometry

variable {d : ℕ}

theorem start_unflaggedW (I : WindowInputs d) {x : Ed d}
    (hx : ∀ q ∈ I.S, (I.r : ℝ) ^ d ≤ dist x q) : x ∉ I.Flag := by
  intro hf
  obtain ⟨q, hq, hlt⟩ := I.hmax x hf
  have h1 : (I.r : ℝ) ≤ (I.r : ℝ) ^ d := by
    have : (1 : ℝ) ≤ I.r := by exact_mod_cast I.hr1
    calc (I.r : ℝ) = (I.r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (I.r : ℝ) ^ d := pow_le_pow_right₀ this (by have := I.hd; omega)
  have := hx q hq
  linarith

theorem sep_arithW (I : WindowInputs d) :
    (I.r : ℝ) + I.J * I.hr + I.L * I.r ≤ (I.r : ℝ) ^ d / 2 := by
  have hr1 : (1 : ℝ) ≤ I.r := by exact_mod_cast I.hr1
  have hhr : (I.hr : ℝ) ≤ I.r := by exact_mod_cast I.hhr
  have h1 : I.J * I.hr ≤ I.J * I.r := mul_le_mul_of_nonneg_left hhr I.hJ0
  have h2 : (I.r : ℝ) ^ 2 ≤ (I.r : ℝ) ^ d := pow_le_pow_right₀ hr1 I.hd
  have h3 : (I.r : ℝ) * (1 + I.J + I.L) ≤ (I.r : ℝ) * ((I.r : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [I.hrL]) (by linarith)
  nlinarith

theorem small_holeW (I : WindowInputs d) :
    4 * (I.Cnt * (I.L * I.r + 1) ^ d) ≤ (I.r : ℝ) ^ (2 * d) := by
  have hr1 : (1 : ℝ) ≤ I.r := by exact_mod_cast I.hr1
  have h1 : I.L * I.r + 1 ≤ 2 * I.L * I.r := by nlinarith [I.hL]
  have h2 : (I.L * I.r + 1) ^ d ≤ (2 * I.L * I.r) ^ d :=
    pow_le_pow_left₀ (by nlinarith [I.hL]) h1 d
  have h3 : (2 * I.L * I.r) ^ d = (2 * I.L) ^ d * (I.r : ℝ) ^ d := mul_pow _ _ _
  have h4 : 4 * I.Cnt * (2 * I.L) ^ d * (I.r : ℝ) ^ d ≤ (I.r : ℝ) ^ d * (I.r : ℝ) ^ d :=
    mul_le_mul_of_nonneg_right I.hrC (by positivity)
  have h5 : (I.r : ℝ) ^ (2 * d) = (I.r : ℝ) ^ d * (I.r : ℝ) ^ d := by
    rw [two_mul, pow_add]
  have h6 : 4 * (I.Cnt * (I.L * I.r + 1) ^ d) ≤ 4 * (I.Cnt * (2 * I.L * I.r) ^ d) := by
    have := mul_le_mul_of_nonneg_left h2 I.hCnt
    linarith
  rw [h5]
  calc 4 * (I.Cnt * (I.L * I.r + 1) ^ d) ≤ 4 * (I.Cnt * (2 * I.L * I.r) ^ d) := h6
    _ = 4 * I.Cnt * (2 * I.L) ^ d * (I.r : ℝ) ^ d := by rw [h3]; ring
    _ ≤ _ := h4

end Geometry

section Tick

variable {d : ℕ}

set_option maxHeartbeats 1400000 in
/-- **Item 2.** At an `r`-relaxed tick `j` of an `h_r`-window starting at `t` (with `Y_t` in
`B_{1.01R}` and outside the excluded balls) the parent potential is at most `K log R`. -/
theorem parent_relaxed_of_open_child (I : WindowInputs d) {t j : ℕ}
    (hs : ‖I.Y t‖ ≤ 1.01 * I.R) (hjT : j ≤ I.T)
    (hel : ∀ q ∈ I.S, (I.r : ℝ) ^ d ≤ dist (I.Y t) q)
    (hloc : dist (I.Y j) (I.Y t) ≤ I.J * I.hr)
    (hchild : fineOpen I.trace I.Y I.ρ I.r I.K j) :
    RelaxedAt I.trace I.Y I.ρ I.R I.K j := by
  have hr1 : (1 : ℝ) ≤ I.r := by exact_mod_cast I.hr1
  have hrpos : (0 : ℝ) < I.r := by linarith
  have hρne : I.ρ ≠ 0 := I.hρ0.ne'
  have hR0 : 0 < I.R := by linarith [I.hR]
  have hdist1 : dist (I.Y j) (I.Y t) ≤ I.J * I.hr := hloc
  have hdist : dist (I.Y j) (I.Y t) ≤ I.R / 100 := hdist1.trans I.hJhr
  have hxn : ‖I.Y j‖ ≤ 1.02 * I.R := by
    have h1 := norm_sub_norm_le (I.Y j) (I.Y t)
    rw [← dist_eq_norm] at h1
    linarith
  have hρrR : I.ρ * I.r ≤ I.ρ * I.R := mul_le_mul_of_nonneg_left I.hrR I.hρ0.le
  unfold fineOpen Vpot at hchild
  unfold RelaxedAt Vpot
  set x := I.Y j with hx
  set A := (I.trace j).filter (fun y => dist y x ≤ I.ρ * I.R) with hA
  set f : Ed d → ℝ := fun y => ((1 + dist y x) ^ 2)⁻¹ with hf
  -- inner part
  have hin : ∑ y ∈ A.filter (fun y => dist y x < I.ρ * I.r), f y ≤ I.K * Real.log I.r := by
    have e : A.filter (fun y => dist y x < I.ρ * I.r) =
        (I.trace j).filter (fun y => dist y x < I.ρ * I.r) := by
      ext y
      simp only [hA, mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, b.le.trans hρrR⟩, b⟩
    rw [e]; exact hchild
  -- outer part, split by membership in `U_L`
  set Aout := A.filter (fun y => ¬ dist y x < I.ρ * I.r) with hAout
  have hsplit : ∑ y ∈ A, f y = ∑ y ∈ A.filter (fun y => dist y x < I.ρ * I.r), f y +
      (∑ y ∈ Aout.filter (fun y => ∀ u ∈ I.H, I.L * I.r < dist y u), f y +
        ∑ y ∈ Aout.filter (fun y => ¬ ∀ u ∈ I.H, I.L * I.r < dist y u), f y) := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun y => dist y x < I.ρ * I.r) f,
      ← Finset.sum_filter_add_sum_filter_not Aout (fun y => ∀ u ∈ I.H, I.L * I.r < dist y u) f]
  -- intermediate contribution outside `U_L`: logarithmic estimate
  have hmid : ∑ y ∈ Aout.filter (fun y => ∀ u ∈ I.H, I.L * I.r < dist y u), f y ≤
      (1 + I.D ^ 2 / I.ρ ^ 2) * (I.Clog * Real.log I.R) := by
    set B := Aout.filter (fun y => ∀ u ∈ I.H, I.L * I.r < dist y u) with hB
    have hterm : ∀ y ∈ B, f y ≤ (1 + I.D ^ 2 / I.ρ ^ 2) *
        (1 / (I.D ^ 2 * (I.r : ℝ) ^ 2 + dist y x ^ 2)) := by
      intro y hy
      simp only [hB, hAout, mem_filter] at hy
      have hdy : I.ρ * I.r ≤ dist y x := not_lt.1 hy.1.2
      have hpos : 0 < I.ρ * I.r := mul_pos I.hρ0 hrpos
      have hdp : 0 < dist y x := lt_of_lt_of_le hpos hdy
      have hD2 : 0 < I.D ^ 2 * (I.r : ℝ) ^ 2 + dist y x ^ 2 := by positivity
      have e1 : I.D ^ 2 * (I.r : ℝ) ^ 2 + dist y x ^ 2 ≤
          (1 + I.D ^ 2 / I.ρ ^ 2) * dist y x ^ 2 := by
        have h1 : (I.ρ * I.r) ^ 2 ≤ dist y x ^ 2 := by nlinarith
        have h2 : I.D ^ 2 * (I.r : ℝ) ^ 2 = I.D ^ 2 / I.ρ ^ 2 * (I.ρ * I.r) ^ 2 := by
          field_simp [hρne]
          ring
        have h3 : I.D ^ 2 / I.ρ ^ 2 * (I.ρ * I.r) ^ 2 ≤ I.D ^ 2 / I.ρ ^ 2 * dist y x ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith only [h2,h3]
      have h4 : f y ≤ 1 / dist y x ^ 2 := by
        simp only [hf]
        rw [one_div]
        exact inv_anti₀ (by positivity) (by nlinarith)
      have h5 : 1 / dist y x ^ 2 ≤ (1 + I.D ^ 2 / I.ρ ^ 2) *
          (1 / (I.D ^ 2 * (I.r : ℝ) ^ 2 + dist y x ^ 2)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hD2]
        simpa only [one_mul] using e1
      exact h4.trans h5
    have hsub : B ⊆ ((range (j + 1)).filter (fun i => ‖I.Y i‖ ≤ I.θ * I.R ∧
        ∀ u ∈ I.H, I.L * I.r < dist (I.Y i) u)).image I.Y := by
      intro y hy
      have hy' := hy
      simp only [hB, hAout, hA, mem_filter] at hy'
      obtain ⟨⟨⟨hytr, hyd⟩, _⟩, hyU⟩ := hy'
      obtain ⟨i, hi, hYi⟩ := I.htrace j y hytr
      rw [mem_image]
      refine ⟨i, ?_, hYi⟩
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_, by rw [hYi]; exact hyU⟩
      rw [hYi]
      have h1 := norm_sub_norm_le y x
      rw [← dist_eq_norm] at h1
      have h2 : I.ρ * I.R ≤ I.R / 100 := by nlinarith [I.hρ]
      nlinarith [mul_nonneg (sub_nonneg.2 I.hθ) hR0.le]
    have hxz : ‖x‖ ≤ (I.θ - I.ξ / 2) * I.R := by
      nlinarith [mul_nonneg (by linarith [I.hθ, I.hξ] : (0 : ℝ) ≤ I.θ - I.ξ / 2 - 1.02) hR0.le]
    have hlog := I.logEst x hxz
    calc ∑ y ∈ B, f y ≤ ∑ y ∈ B, (1 + I.D ^ 2 / I.ρ ^ 2) *
          (1 / (I.D ^ 2 * (I.r : ℝ) ^ 2 + dist y x ^ 2)) := Finset.sum_le_sum hterm
      _ = (1 + I.D ^ 2 / I.ρ ^ 2) * ∑ y ∈ B,
          (1 / (I.D ^ 2 * (I.r : ℝ) ^ 2 + dist y x ^ 2)) := by rw [Finset.mul_sum]
      _ ≤ (1 + I.D ^ 2 / I.ρ ^ 2) * ∑ y ∈ ((range (j + 1)).filter (fun i => ‖I.Y i‖ ≤ I.θ * I.R ∧
            ∀ u ∈ I.H, I.L * I.r < dist (I.Y i) u)).image I.Y,
          (1 / (I.D ^ 2 * (I.r : ℝ) ^ 2 + dist y x ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (1 + I.D ^ 2 / I.ρ ^ 2) * ∑ i ∈ (range (j + 1)).filter (fun i => ‖I.Y i‖ ≤ I.θ * I.R ∧
            ∀ u ∈ I.H, I.L * I.r < dist (I.Y i) u),
          (1 / (I.D ^ 2 * (I.r : ℝ) ^ 2 + dist (I.Y i) x ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ ≤ (1 + I.D ^ 2 / I.ρ ^ 2) * ∑ i ∈ (range (I.T + 1)).filter (fun i => ‖I.Y i‖ ≤ I.θ * I.R ∧
            ∀ u ∈ I.H, I.L * I.r < dist (I.Y i) u),
          (1 / (I.D ^ 2 * (I.r : ℝ) ^ 2 + dist (I.Y i) x ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            simp only [mem_filter, mem_range] at hi ⊢
            exact ⟨by omega, hi.2⟩
          · intro _ _ _; positivity
      _ ≤ (1 + I.D ^ 2 / I.ρ ^ 2) * (I.Clog * Real.log I.R) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
  -- contribution from `U_L`: separation and distinct-cell count
  have hhole : ∑ y ∈ Aout.filter (fun y => ¬ ∀ u ∈ I.H, I.L * I.r < dist y u), f y ≤ 1 := by
    set B := Aout.filter (fun y => ¬ ∀ u ∈ I.H, I.L * I.r < dist y u) with hB
    have hmem : ∀ y ∈ B, ∃ u ∈ I.H, dist y u ≤ I.L * I.r := by
      intro y hy
      simp only [hB, mem_filter] at hy
      have := hy.2
      push_neg at this
      exact this
    have hsep := sep_arithW I
    have hterm : ∀ y ∈ B, f y ≤ 4 / (I.r : ℝ) ^ (2 * d) := by
      intro y hy
      obtain ⟨u, hu, hyu⟩ := hmem y hy
      obtain ⟨q, hq, huq⟩ := I.hmax u (I.hH u hu)
      have hfar := separation (rd := (I.r : ℝ) ^ d) (r := I.r) (Jh := I.J * I.hr)
        (L := I.L * I.r) hdist1 (hel q hq) huq.le hyu
      have hge : (I.r : ℝ) ^ d / 2 ≤ dist y x := by
        have hsep' := sep_arithW I
        linarith
      have hpos : 0 < (I.r : ℝ) ^ d / 2 := by positivity
      have h1 : f y ≤ (((I.r : ℝ) ^ d / 2) ^ 2)⁻¹ := by
        simp only [hf]
        apply inv_anti₀ (by positivity)
        nlinarith
      have h2 : (((I.r : ℝ) ^ d / 2) ^ 2)⁻¹ = 4 / (I.r : ℝ) ^ (2 * d) := by
        rw [two_mul, pow_add]
        field_simp
        ring
      rw [h2] at h1
      exact h1
    have retained : B ⊆ I.trace j := fun _ hy =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).1
    have hcard := I.hcells j B retained hmem
    have hpos : 0 < (I.r : ℝ) ^ (2 * d) := by positivity
    calc ∑ y ∈ B, f y ≤ ∑ _y ∈ B, 4 / (I.r : ℝ) ^ (2 * d) := Finset.sum_le_sum hterm
      _ = (B.card : ℝ) * (4 / (I.r : ℝ) ^ (2 * d)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (I.Cnt * (I.L * I.r + 1) ^ d) * (4 / (I.r : ℝ) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 1 := by
          have e : (I.Cnt * (I.L * I.r + 1) ^ d) * (4 / (I.r : ℝ) ^ (2 * d)) =
              (4 * (I.Cnt * (I.L * I.r + 1) ^ d)) / (I.r : ℝ) ^ (2 * d) := by ring
          rw [e, div_le_one hpos]
          exact small_holeW I
  -- assemble
  have hfin := K_arith ((1 + I.D ^ 2 / I.ρ ^ 2) * I.Clog) I.K (Real.log I.r) (Real.log I.R) I.η
    (by have := I.hClog; positivity) (by nlinarith [I.hK]) I.hlogr I.hη I.hlogR
  rw [hsplit]
  linarith [hin, hmid, hhole, hfin]

theorem parent_relaxed_of_childW (I : WindowInputs d) {t j : ℕ}
    (hs : ‖I.Y t‖ ≤ 1.01 * I.R) (hjT : j ≤ I.T)
    (hel : ∀ q ∈ I.S, (I.r : ℝ) ^ d ≤ dist (I.Y t) q)
    (hloc : dist (I.Y j) (I.Y t) ≤ I.J * I.hr)
    (hchild : RelaxedAt I.trace I.Y I.ρ I.r I.K j) :
    RelaxedAt I.trace I.Y I.ρ I.R I.K j :=
  parent_relaxed_of_open_child I hs hjT hel hloc (fineOpen_of_closed hchild)

end Tick

section Export

variable {d : ℕ}

/-- **Window statement, window-local displacement.**  An `h_r`-window starting at `t`, in `B_{1.01R}`,
outside the excluded balls, completed strictly before the terminal tick `T`, and in which every tick stays
within `J h_r` of the start, contains at least `p_r h_r` parent-relaxed ticks. -/
theorem window_parent_relaxedW (I : WindowInputs d) {t : ℕ}
    (hs : ‖I.Y t‖ ≤ 1.01 * I.R) (hend : t + I.hr < I.T)
    (hel : ∀ q ∈ I.S, (I.r : ℝ) ^ d ≤ dist (I.Y t) q)
    (hloc : ∀ j, t ≤ j → j < t + I.hr → dist (I.Y j) (I.Y t) ≤ I.J * I.hr) :
    I.p * I.hr ≤ (((Ico t (t + I.hr)).filter
      (RelaxedAt I.trace I.Y I.ρ I.R I.K)).card : ℝ) := by
  have h1 := I.fineTest t hs hend (start_unflaggedW I hel)
  refine h1.trans ?_
  have hsub : (Ico t (t + I.hr)).filter (fineOpen I.trace I.Y I.ρ I.r I.K) ⊆
      (Ico t (t + I.hr)).filter (RelaxedAt I.trace I.Y I.ρ I.R I.K) := by
    intro j hj
    rw [mem_filter, mem_Ico] at hj ⊢
    exact ⟨hj.1, parent_relaxed_of_open_child I hs (by omega) hel (hloc j hj.1.1 hj.1.2) hj.2⟩
  exact_mod_cast Finset.card_le_card hsub

/-- **The eligible-short-window hypothesis (`hguar`)**, with the displacement required only inside the
`h_R`-window `[s, s + H]` and only for the `h_r`-windows that end in it. -/
theorem hguar_exportW (I : WindowInputs d) (Ex : Finset (Ed d))
    (s H : ℕ) (hsH : s + H < I.T)
    (hEx : ∀ t, s ≤ t → t ≤ s + H →
      (∃ q ∈ I.S, dist (I.Y t) q < (I.r : ℝ) ^ d) → I.Y t ∈ Ex)
    (hB : ∀ t, s ≤ t → t ≤ s + H → ‖I.Y t‖ ≤ 1.01 * I.R)
    (hloc : ∀ t j, s ≤ t → t + I.hr ≤ s + H → t ≤ j → j < t + I.hr →
      dist (I.Y j) (I.Y t) ≤ I.J * I.hr) :
    ∀ t, s ≤ t → t + I.hr ≤ s + H → I.Y t ∉ Ex →
      I.p * I.hr ≤ (((Ico t (t + I.hr)).filter
        (RelaxedAt I.trace I.Y I.ρ I.R I.K)).card : ℝ) := by
  intro t hst hts hnot
  have hel : ∀ q ∈ I.S, (I.r : ℝ) ^ d ≤ dist (I.Y t) q := by
    intro q hq
    by_contra hlt
    push_neg at hlt
    exact hnot (hEx t hst (by omega) ⟨q, hq, hlt⟩)
  exact window_parent_relaxedW I (hB t hst (by omega)) (by omega) hel
    (fun j h1 h2 => hloc t j hst hts h1 h2)

end Export

section Ordinary

/-- **`ordinary_window` with window-local displacement.**  The statement of
`ParentControllerStep.ordinary_window` for `WindowInputs`, with the extra hypothesis `hloc` that every
`h_r`-window ending in `[s, s + h_R]` stays within `J h_r` of its start. -/
theorem ordinary_windowW {d : ℕ} (hd : 1 ≤ d) (C k1 : ℝ) (hC : 0 ≤ C) (hk : 0 ≤ k1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ (I : WindowInputs d), R₀ ≤ I.R →
      I.hr = hScale (rScale d I.R : ℝ) → I.p = relaxedFraction (rScale d I.R : ℝ) →
      ∀ (Ex : Finset (Ed d)) (s : ℕ),
        (∀ t, s ≤ t → t ≤ s + hScale I.R →
          (∃ q ∈ I.S, dist (I.Y t) q < (I.r : ℝ) ^ d) → I.Y t ∈ Ex) →
        (Ex.card : ℝ) ≤ C * k1 * ((rScale d I.R : ℝ) ^ d + 1) ^ d →
        (∀ c, (((Ico s (s + hScale I.R)).filter (fun j => I.Y j = c)).card : ℝ) ≤
            (hScale I.R : ℝ) ^ (0.6 : ℝ)) →
        s + hScale I.R < I.T →
        (∀ t, s ≤ t → t ≤ s + hScale I.R → ‖I.Y t‖ ≤ 1.01 * I.R) →
        (∀ t j, s ≤ t → t + I.hr ≤ s + hScale I.R → t ≤ j → j < t + I.hr →
          dist (I.Y j) (I.Y t) ≤ I.J * I.hr) →
        relaxedFraction I.R * (hScale I.R : ℝ) ≤
          (((Ico s (s + hScale I.R)).filter
            (RelaxedAt I.trace I.Y I.ρ I.R I.K)).card : ℝ) := by
  obtain ⟨R₀, h2, h⟩ := manuscript_tiling_recovery (ι := Ed d) hd C k1 hC hk
  refine ⟨R₀, h2, ?_⟩
  intro I hR hhr hp Ex s hEx hcard hV hsT hB hloc
  have hguar := hguar_exportW I Ex s (hScale I.R) hsT hEx hB hloc
  rw [hhr, hp] at hguar
  exact h I.R hR I.Y (RelaxedAt I.trace I.Y I.ρ I.R I.K) Ex s hcard hV hguar

end Ordinary

section Compat

variable {d : ℕ}

/-- Forget the bound on consecutive retained positions. -/
def WindowInputs.ofParent (I : ParentInputs d) : WindowInputs d where
  R := I.R
  r := I.r
  hr := I.hr
  T := I.T
  ρ := I.ρ
  K := I.K
  D := I.D
  Clog := I.Clog
  Cnt := I.Cnt
  L := I.L
  θ := I.θ
  ξ := I.ξ
  J := I.J
  η := I.η
  p := I.p
  Y := I.Y
  trace := I.trace
  htrace := I.htrace
  H := I.H
  Flag := I.Flag
  S := I.S
  hd := I.hd
  hR := I.hR
  hr1 := I.hr1
  hrR := I.hrR
  hhr := I.hhr
  hρ0 := I.hρ0
  hρ := I.hρ
  hθ := I.hθ
  hξ := I.hξ
  hJ0 := I.hJ0
  hJhr := I.hJhr
  hL := I.hL
  hClog := I.hClog
  hCnt := I.hCnt
  hmax := I.hmax
  hH := I.hH
  hcells := fun _ B _ => I.hcells B
  logEst := I.logEst
  fineTest := by
    intro t hs ht hf
    apply (I.fineTest t hs ht hf).trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, fineOpen_of_closed hj.2⟩
  hrL := I.hrL
  hrC := I.hrC
  hlogr := I.hlogr
  hη := I.hη
  hlogR := I.hlogR
  hK := I.hK

/-- The old structure satisfies the window-local displacement at every start and every tick of the window. -/
theorem ofParent_hloc (I : ParentInputs d) {t j : ℕ} (htj : t ≤ j) (hj : j < t + I.hr) :
    dist ((WindowInputs.ofParent I).Y j) ((WindowInputs.ofParent I).Y t) ≤
      (WindowInputs.ofParent I).J * (WindowInputs.ofParent I).hr := by
  have h1 := jump_dist I htj
  have h2 : ((j - t : ℕ) : ℝ) ≤ I.hr := by exact_mod_cast (by omega : j - t ≤ I.hr)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 I.hJ0)

end Compat

#print axioms parent_relaxed_of_childW
#print axioms window_parent_relaxedW
#print axioms hguar_exportW
#print axioms ordinary_windowW
#print axioms ofParent_hloc

end ORRW.ParentWindowLocal
