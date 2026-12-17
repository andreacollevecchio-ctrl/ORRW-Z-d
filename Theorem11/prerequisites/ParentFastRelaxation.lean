import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Promotion from fine-scale relaxation to parent-scale relaxation

Manuscript: `ORRW.tex` lines 957-962 at commit 804e6b7 ("Closing the periodic-lattice
induction").  The file is self-contained (mathlib only) and independent of the other branches.

## What is proved
For a realisation described by `ParentInputs` (below):

1. `start_unflagged`: an `h_r`-window start outside the balls of radius `r^d` about a maximal
   `r`-separated subset `S` of the final fine flags is an unflagged fine centre, so the child
   test (`fineTest`) gives a fraction `p_r` of `r`-relaxed ticks.
2. `parent_relaxed_of_child`: at every `r`-relaxed tick of the window the parent potential
   `V(A_j ∩ B(Y_j, ρR), Y_j)` is at most `K log R`.  The potential is split into the part inside
   `ρ r` (the child bound `K log r`), the part outside `U_L` (the logarithmic estimate, with the
   factor `1 + D²/ρ²`), and the part from `U_L` (distinct-cell count and the separation bound).
3. `separation`, `sep_arith`: `dist(y, U_L) ≥ r^d - r - J h_r - L r ≥ r^d/2`.
4. `small_hole`: the hole contribution `C J_* (L r + 1)^d / (r^d/2)²` is at most `1`
   (it is `o(1)`).
5. `K_arith`, `log_r_le`: `log r ≤ 2 η log R` and `K > 3(1+D²/ρ²) C_log + 3` give the parent bound
   `K log R`.
6. `hguar_export`: the exported theorem has exactly the shape of the hypothesis `hguar` of
   `parent_fraction_recovery` in `ParentWindowTiling.lean` (Task 9), with `cell := Y`,
   `rel := RelaxedAt … R`, and `Ex` any finite set containing the visited cells in the excluded balls.
7. `exceptional_card_le`: the excluded cells number at most `k₁ m` if each ball has `≤ m` cells.

## Inputs that remain hypotheses (fields of `ParentInputs`)
* `logEst`: the logarithmic occupation estimate (Lemma `log`) for the realisation;
* `fineTest`: the child (fine-scale) test at unflagged centres;
* `hcells`: lattice packing, at most `Cnt (L r + 1)^d` distinct cells in `U_L`;
* `hmax`, `hH`: maximality of `S` among the final flags, and the list centres are final flags;
* the large-`R` conditions `hrL`, `hrC`, `hlogr`, `hlogR`, and the choice of `K` (`hK`);
* the jump bound `J` and the scale relations (`hJhr`, `hhr`, `hrR`).
-/

open Finset
open scoped Classical

namespace ORRW.ParentFastRelaxation

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The potential `V(A, x) = ∑_{y ∈ A} (1 + |y - x|)^{-2}`. -/
noncomputable def Vpot {d : ℕ} (A : Finset (Ed d)) (x : Ed d) : ℝ :=
  ∑ y ∈ A, ((1 + dist y x) ^ 2)⁻¹

/-- Tick `j` is relaxed at scale `b` if the nearby trace has small potential. -/
noncomputable def RelaxedAt {d : ℕ} (trace : ℕ → Finset (Ed d)) (Y : ℕ → Ed d)
    (ρ b K : ℝ) (j : ℕ) : Prop :=
  Vpot ((trace j).filter (fun y => dist y (Y j) ≤ ρ * b)) (Y j) ≤ K * Real.log b

/-- All data and inputs of the promotion step. -/
structure ParentInputs (d : ℕ) where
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
  hJ0 : 0 ≤ J
  hJ : ∀ j, dist (Y (j + 1)) (Y j) ≤ J
  hJhr : J * hr ≤ R / 100
  hL : 1 ≤ L
  hClog : 0 ≤ Clog
  hCnt : 0 ≤ Cnt
  -- maximal separated subset of the final flags, and the list centres
  hmax : ∀ f ∈ Flag, ∃ q ∈ S, dist f q < r
  hH : ∀ u ∈ H, u ∈ Flag
  -- packing in `U_L`
  hcells : ∀ B : Finset (Ed d), (∀ y ∈ B, ∃ u ∈ H, dist y u ≤ L * r) →
    (B.card : ℝ) ≤ Cnt * (L * r + 1) ^ d
  -- the logarithmic occupation estimate
  logEst : ∀ z : Ed d, ‖z‖ ≤ (θ - ξ / 2) * R →
    ∑ i ∈ (range (T + 1)).filter
        (fun i => ‖Y i‖ ≤ θ * R ∧ ∀ u ∈ H, L * r < dist (Y i) u),
      1 / (D ^ 2 * (r : ℝ) ^ 2 + dist (Y i) z ^ 2) ≤ Clog * Real.log R
  -- the child test at unflagged fine centres
  fineTest : ∀ t, ‖Y t‖ ≤ 1.01 * R → t + hr < T → Y t ∉ Flag →
    p * hr ≤ (((Ico t (t + hr)).filter (RelaxedAt trace Y ρ r K)).card : ℝ)
  -- large-`R` conditions and the choice of `K`
  hrL : 2 * (1 + J + L) ≤ r
  hrC : 4 * Cnt * (2 * L) ^ d ≤ (r : ℝ) ^ d
  hlogr : Real.log r ≤ 2 * η * Real.log R
  hη : η ≤ 1 / 6
  hlogR : 1 ≤ Real.log R
  hK : 3 * (1 + D ^ 2 / ρ ^ 2) * Clog + 3 < K

section Geometry

variable {d : ℕ}

theorem jump_dist (I : ParentInputs d) {t j : ℕ} (h : t ≤ j) :
    dist (I.Y j) (I.Y t) ≤ I.J * ((j - t : ℕ) : ℝ) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 := I.hJ n
    calc dist (I.Y (n + 1)) (I.Y t)
        ≤ dist (I.Y (n + 1)) (I.Y n) + dist (I.Y n) (I.Y t) := dist_triangle _ _ _
      _ ≤ I.J + I.J * ((n - t : ℕ) : ℝ) := add_le_add h1 ih
      _ = I.J * ((n + 1 - t : ℕ) : ℝ) := by
          have : n + 1 - t = (n - t) + 1 := by omega
          rw [this]; push_cast; ring

/-- **Item 1.** A start outside all balls `B(q, r^d)`, `q ∈ S`, is an unflagged fine centre:
by maximality every flag lies within `r ≤ r^d` of `S`. -/
theorem start_unflagged (I : ParentInputs d) {x : Ed d}
    (hx : ∀ q ∈ I.S, (I.r : ℝ) ^ d ≤ dist x q) : x ∉ I.Flag := by
  intro hf
  obtain ⟨q, hq, hlt⟩ := I.hmax x hf
  have h1 : (I.r : ℝ) ≤ (I.r : ℝ) ^ d := by
    have : (1 : ℝ) ≤ I.r := by exact_mod_cast I.hr1
    calc (I.r : ℝ) = (I.r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (I.r : ℝ) ^ d := pow_le_pow_right₀ this (by have := I.hd; omega)
  have := hx q hq
  linarith

/-- **Item 3.** `dist(y, U_L) ≥ r^d - r - J h_r - L r`. -/
theorem separation {x xt u y q : Ed d} {rd r Jh L : ℝ} (hxt : dist x xt ≤ Jh)
    (hs : rd ≤ dist xt q) (huq : dist u q ≤ r) (hyu : dist y u ≤ L) :
    rd - r - Jh - L ≤ dist y x := by
  have h1 : dist xt q ≤ dist xt x + dist x y + dist y u + dist u q :=
    calc dist xt q ≤ dist xt x + dist x q := dist_triangle _ _ _
      _ ≤ dist xt x + (dist x y + dist y q) := by gcongr; exact dist_triangle _ _ _
      _ ≤ dist xt x + (dist x y + (dist y u + dist u q)) := by gcongr; exact dist_triangle _ _ _
      _ = _ := by ring
  rw [dist_comm xt x] at h1
  rw [dist_comm x y] at h1
  linarith

/-- For `R` large (`2(1+J+L) ≤ r`, `d ≥ 2`): `r + J h_r + L r ≤ r^d/2`. -/
theorem sep_arith (I : ParentInputs d) :
    (I.r : ℝ) + I.J * I.hr + I.L * I.r ≤ (I.r : ℝ) ^ d / 2 := by
  have hr1 : (1 : ℝ) ≤ I.r := by exact_mod_cast I.hr1
  have hhr : (I.hr : ℝ) ≤ I.r := by exact_mod_cast I.hhr
  have h1 : I.J * I.hr ≤ I.J * I.r := mul_le_mul_of_nonneg_left hhr I.hJ0
  have h2 : (I.r : ℝ) ^ 2 ≤ (I.r : ℝ) ^ d := pow_le_pow_right₀ hr1 I.hd
  have h3 : (I.r : ℝ) * (1 + I.J + I.L) ≤ (I.r : ℝ) * ((I.r : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [I.hrL]) (by linarith)
  nlinarith

/-- **Item 3 (hole contribution).** `4 C J_* (L r + 1)^d ≤ r^{2d}`, so the hole contribution
`C J_* (L r + 1)^d / (r^d/2)²` is at most `1`. -/
theorem small_hole (I : ParentInputs d) :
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

section Arithmetic

/-- **Item 4.** `log r ≤ 2 η log R` for `r = ⌈R^η⌉` when `R^η ≥ 2`. -/
theorem log_r_le {R η : ℝ} (hR : 1 < R) (h2 : 2 ≤ R ^ η) :
    Real.log (⌈R ^ η⌉₊ : ℝ) ≤ 2 * η * Real.log R := by
  have hR0 : 0 < R := by linarith
  have hp : 0 < R ^ η := Real.rpow_pos_of_pos hR0 _
  have hc : (⌈R ^ η⌉₊ : ℝ) ≤ 2 * R ^ η := by
    have := Nat.ceil_lt_add_one hp.le
    linarith
  have hr : 0 < (⌈R ^ η⌉₊ : ℝ) := lt_of_lt_of_le hp (Nat.le_ceil _)
  have h1 : Real.log (⌈R ^ η⌉₊ : ℝ) ≤ Real.log (2 * R ^ η) := Real.log_le_log hr hc
  rw [Real.log_mul (by norm_num) hp.ne', Real.log_rpow hR0] at h1
  have h3 : Real.log 2 ≤ η * Real.log R := by
    have := Real.log_le_log (by norm_num) h2
    rwa [Real.log_rpow hR0] at this
  linarith

/-- **Item 4.** The choice of `K` closes the bound: with `A = (1 + D²/ρ²) C_log`,
`3A + 3 < K`, `log r ≤ 2η log R`, `η ≤ 1/6`, `log R ≥ 1`:
`K log r + A log R + 1 ≤ K log R`. -/
theorem K_arith (A K lr lR η : ℝ) (hA : 0 ≤ A) (hK : 3 * A + 3 < K) (hlr : lr ≤ 2 * η * lR)
    (hη : η ≤ 1 / 6) (hlR : 1 ≤ lR) : K * lr + A * lR + 1 ≤ K * lR := by
  have hK0 : 0 ≤ K := by linarith
  have hlR0 : (0 : ℝ) ≤ lR := by linarith
  have h1 : lr ≤ lR / 3 := by nlinarith [mul_nonneg (sub_nonneg.2 hη) hlR0]
  have h2 : K * lr ≤ K * (lR / 3) := mul_le_mul_of_nonneg_left h1 hK0
  have h3 : A * lR ≤ ((K - 3) / 3) * lR :=
    mul_le_mul_of_nonneg_right (by linarith) hlR0
  nlinarith [mul_nonneg hK0 hlR0]

end Arithmetic

section Tick

variable {d : ℕ}

set_option maxHeartbeats 1400000 in
/-- **Item 2.** At an `r`-relaxed tick `j` of an `h_r`-window starting at `t` (with `Y_t` in
`B_{1.01R}` and outside the excluded balls) the parent potential is at most `K log R`. -/
theorem parent_relaxed_of_child (I : ParentInputs d) {t j : ℕ}
    (hs : ‖I.Y t‖ ≤ 1.01 * I.R) (htj : t ≤ j) (hj : j < t + I.hr) (hjT : j ≤ I.T)
    (hel : ∀ q ∈ I.S, (I.r : ℝ) ^ d ≤ dist (I.Y t) q)
    (hchild : RelaxedAt I.trace I.Y I.ρ I.r I.K j) :
    RelaxedAt I.trace I.Y I.ρ I.R I.K j := by
  have hr1 : (1 : ℝ) ≤ I.r := by exact_mod_cast I.hr1
  have hrpos : (0 : ℝ) < I.r := by linarith
  have hρne : I.ρ ≠ 0 := I.hρ0.ne'
  have hR0 : 0 < I.R := by linarith [I.hR]
  have hdist1 : dist (I.Y j) (I.Y t) ≤ I.J * I.hr := by
    have h1 := jump_dist I htj
    have h2 : ((j - t : ℕ) : ℝ) ≤ I.hr := by exact_mod_cast (by omega : j - t ≤ I.hr)
    calc dist (I.Y j) (I.Y t) ≤ I.J * ((j - t : ℕ) : ℝ) := h1
      _ ≤ I.J * I.hr := mul_le_mul_of_nonneg_left h2 I.hJ0
  have hdist : dist (I.Y j) (I.Y t) ≤ I.R / 100 := hdist1.trans I.hJhr
  have hxn : ‖I.Y j‖ ≤ 1.02 * I.R := by
    have h1 := norm_sub_norm_le (I.Y j) (I.Y t)
    rw [← dist_eq_norm] at h1
    linarith
  have hρrR : I.ρ * I.r ≤ I.ρ * I.R := mul_le_mul_of_nonneg_left I.hrR I.hρ0.le
  unfold RelaxedAt Vpot at hchild ⊢
  set x := I.Y j with hx
  set A := (I.trace j).filter (fun y => dist y x ≤ I.ρ * I.R) with hA
  set f : Ed d → ℝ := fun y => ((1 + dist y x) ^ 2)⁻¹ with hf
  -- inner part
  have hin : ∑ y ∈ A.filter (fun y => dist y x ≤ I.ρ * I.r), f y ≤ I.K * Real.log I.r := by
    have e : A.filter (fun y => dist y x ≤ I.ρ * I.r) =
        (I.trace j).filter (fun y => dist y x ≤ I.ρ * I.r) := by
      ext y
      simp only [hA, mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, b.trans hρrR⟩, b⟩
    rw [e]; exact hchild
  -- outer part, split by membership in `U_L`
  set Aout := A.filter (fun y => ¬ dist y x ≤ I.ρ * I.r) with hAout
  have hsplit : ∑ y ∈ A, f y = ∑ y ∈ A.filter (fun y => dist y x ≤ I.ρ * I.r), f y +
      (∑ y ∈ Aout.filter (fun y => ∀ u ∈ I.H, I.L * I.r < dist y u), f y +
        ∑ y ∈ Aout.filter (fun y => ¬ ∀ u ∈ I.H, I.L * I.r < dist y u), f y) := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun y => dist y x ≤ I.ρ * I.r) f,
      ← Finset.sum_filter_add_sum_filter_not Aout (fun y => ∀ u ∈ I.H, I.L * I.r < dist y u) f]
  -- intermediate contribution outside `U_L`: logarithmic estimate
  have hmid : ∑ y ∈ Aout.filter (fun y => ∀ u ∈ I.H, I.L * I.r < dist y u), f y ≤
      (1 + I.D ^ 2 / I.ρ ^ 2) * (I.Clog * Real.log I.R) := by
    set B := Aout.filter (fun y => ∀ u ∈ I.H, I.L * I.r < dist y u) with hB
    have hterm : ∀ y ∈ B, f y ≤ (1 + I.D ^ 2 / I.ρ ^ 2) *
        (1 / (I.D ^ 2 * (I.r : ℝ) ^ 2 + dist y x ^ 2)) := by
      intro y hy
      simp only [hB, hAout, mem_filter] at hy
      have hdy : I.ρ * I.r < dist y x := not_le.1 hy.1.2
      have hpos : 0 < I.ρ * I.r := mul_pos I.hρ0 hrpos
      have hdp : 0 < dist y x := lt_trans hpos hdy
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
    have hsep := sep_arith I
    have hterm : ∀ y ∈ B, f y ≤ 4 / (I.r : ℝ) ^ (2 * d) := by
      intro y hy
      obtain ⟨u, hu, hyu⟩ := hmem y hy
      obtain ⟨q, hq, huq⟩ := I.hmax u (I.hH u hu)
      have hfar := separation (rd := (I.r : ℝ) ^ d) (r := I.r) (Jh := I.J * I.hr)
        (L := I.L * I.r) hdist1 (hel q hq) huq.le hyu
      have hge : (I.r : ℝ) ^ d / 2 ≤ dist y x := by
        have hsep' := sep_arith I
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
    have hcard := I.hcells B hmem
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
          exact small_hole I
  -- assemble
  have hfin := K_arith ((1 + I.D ^ 2 / I.ρ ^ 2) * I.Clog) I.K (Real.log I.r) (Real.log I.R) I.η
    (by have := I.hClog; positivity) (by nlinarith [I.hK]) I.hlogr I.hη I.hlogR
  rw [hsplit]
  linarith [hin, hmid, hhole, hfin]

end Tick

section Export

variable {d : ℕ}

/-- **Window statement.** An `h_r`-window starting at `t`, in `B_{1.01R}`, outside the excluded
balls, completed strictly before the terminal tick `T`, contains at least `p_r h_r` parent-relaxed
ticks. -/
theorem window_parent_relaxed (I : ParentInputs d) {t : ℕ}
    (hs : ‖I.Y t‖ ≤ 1.01 * I.R) (hend : t + I.hr < I.T)
    (hel : ∀ q ∈ I.S, (I.r : ℝ) ^ d ≤ dist (I.Y t) q) :
    I.p * I.hr ≤ (((Ico t (t + I.hr)).filter
      (RelaxedAt I.trace I.Y I.ρ I.R I.K)).card : ℝ) := by
  have h1 := I.fineTest t hs hend (start_unflagged I hel)
  refine h1.trans ?_
  have hsub : (Ico t (t + I.hr)).filter (RelaxedAt I.trace I.Y I.ρ I.r I.K) ⊆
      (Ico t (t + I.hr)).filter (RelaxedAt I.trace I.Y I.ρ I.R I.K) := by
    intro j hj
    rw [mem_filter, mem_Ico] at hj ⊢
    exact ⟨hj.1, parent_relaxed_of_child I hs hj.1.1 hj.1.2 (by omega) hel hj.2⟩
  exact_mod_cast Finset.card_le_card hsub

/-- **Exported eligible-short-window hypothesis (the `hguar` of Task 9).**
`Ex` contains each cell in an excluded ball visited up to and including the end
of the parent window. For every `h_r`-window inside an `h_R`-window `[s, s + H)` that ends
before the terminal tick, starts in `B_{1.01R}` and starts at a cell outside `Ex`,
the number of parent-relaxed ticks is at least `p_r h_r`.  This is exactly
`∀ t, s ≤ t → t + hr ≤ s + H → cell t ∉ Ex → p * hr ≤ card (filter rel (Ico t (t + hr)))`
with `cell = Y`, `rel = RelaxedAt … R`, `p = p_r`, `hr = h_r`. -/
theorem hguar_export (I : ParentInputs d) (Ex : Finset (Ed d))
    (s H : ℕ) (hsH : s + H < I.T)
    (hEx : ∀ t, s ≤ t → t ≤ s + H →
      (∃ q ∈ I.S, dist (I.Y t) q < (I.r : ℝ) ^ d) → I.Y t ∈ Ex)
    (hB : ∀ t, s ≤ t → t ≤ s + H → ‖I.Y t‖ ≤ 1.01 * I.R) :
    ∀ t, s ≤ t → t + I.hr ≤ s + H → I.Y t ∉ Ex →
      I.p * I.hr ≤ (((Ico t (t + I.hr)).filter
        (RelaxedAt I.trace I.Y I.ρ I.R I.K)).card : ℝ) := by
  intro t hst hts hnot
  have hel : ∀ q ∈ I.S, (I.r : ℝ) ^ d ≤ dist (I.Y t) q := by
    intro q hq
    by_contra hlt
    push_neg at hlt
    exact hnot (hEx t hst (by omega) ⟨q, hq, hlt⟩)
  exact window_parent_relaxed I (hB t hst (by omega)) (by omega) hel

/-- The excluded cells number at most `k₁ m` if `S` has fewer than `k₁` centres and each ball
contains at most `m` cells. -/
theorem exceptional_card_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (Ball : ι → Finset ι)
    (m k₁ : ℕ) (hS : S.card ≤ k₁) (hB : ∀ q ∈ S, (Ball q).card ≤ m) :
    (S.biUnion Ball).card ≤ k₁ * m :=
  (Finset.card_biUnion_le_card_mul S Ball m hB).trans (Nat.mul_le_mul_right m hS)

end Export

end ORRW.ParentFastRelaxation

open ORRW.ParentFastRelaxation in
#print axioms hguar_export
open ORRW.ParentFastRelaxation in
#print axioms window_parent_relaxed
open ORRW.ParentFastRelaxation in
#print axioms parent_relaxed_of_child
