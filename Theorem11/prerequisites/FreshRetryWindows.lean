import StoppedAnnulusComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fresh-walk windows in Lemma `retry`

Manuscript: Lemma `retry` (`ORRW.tex`), first paragraph of the proof.  Put `b = ⌊√m/20⌋`,
`H = ⌈m^.035⌉`, `h_b = ⌈b^.04⌉`, `M_b = ⌈C₀ b² log b⌉`, `P_* = 10⁶ d⁴`, `ρ = 1/100`.

## Statements (explicit)
* **`D(b)`, ordinary test** (`OrdinaryTest`): for a relaxation indicator `rel` along a path, every
  window of `h_b` ticks that starts in `B(u,b)` and ends by the cap has at least `p_b h_b` relaxed
  ticks, `p_b = .75 + 1/log b ≥ .75`.  The relaxed indicator is `RelaxedAt`:
  `V(A_j ∩ B(Y_j, ρb), Y_j) ≤ K log b` with `V(A,x) = Σ_{y∈A} (1+|y-x|)^{-2}` (`potentialAt`).
  `D(b)` fails at a centre `u` with probability at most `b^{-P_*}`; this is an input (`hbad`).
* **Lattice counting** (`packing_count`, `centres_count`): at most `(1+2R/s)^d ≤ C'(m+1)^d` lattice
  points within `Jm` of the initial cell when the lattice has minimum spacing `s`.
* **Fresh law of the unread rows** (`fresh_event_conditional`): at every positive-mass observed
  stopping history the unread block has the iid law `iid ν m`, so an event of the fresh rows has the
  same conditional probability as unconditional probability.

## What is proved
* `fresh_cap_exceeds`: `M_b > m+1` for large `m`; `cap_gt_horizon`: the cap tick is `≥ m+1`.
* `fresh_union_cost`, `fresh_window_failure`, `fresh_failure_small`: the union bound over centres
  costs at most `C (m+1)^d b^{-P_*} ≤ m^{-1000}`.
* `potential_far_part`, `ready_of_relaxed`, `fresh_potential_log`: **local-to-full trace**: adding the
  contribution of cells outside `B(Y_j, ρb)` (at most `(m+1)/(ρb)²`) gives full potential
  `≤ (K+1) log m` at relaxed ticks (the constant `C` of the manuscript is `1` for large `m`).
* `fresh_tiling_scale`, `rc_tiling`, `window_ready_count`: `15 h_b ≤ H`; tiling an `H`-window with
  complete `h_b`-windows gives at least `0.70 H` ticks (`7/10`) with potential at most
  `(K+1) log m`.
* `common_ready_exists`: `0.65 H + 0.70 H > H`, so some tick is ready for both paths.
* `usable_window_input`: **export** in the exact form of the `windows` hypothesis of
  `MarkedRestart.retryStoppedError`.

## Joint events versus observed histories
* *Joint event.*  `⋃_u Bad u` (failure of `D(b)` at some centre of the fresh walk) is an event of
  the fresh rows; its probability is `≤ m^{-1000}` (`fresh_failure_small`).  `retryStoppedError` and
  `retryToStoppedOccupation` bound the error *jointly with the window premise*, so the premise
  `premise = (continuation windows) ∩ (fresh windows)` may be used with this joint bound.
* *Conditional on an observed history.*  The continuation's window premise (`≥ .65 H` ready ticks)
  is a premise in the retry lemma; the fresh-window event is a property of the unread rows only, so
  by `fresh_event_conditional` its conditional probability at any observed stopping history equals
  the unconditional one.  The retry-attempt probabilities themselves are conditional at observed
  attempt starts (these are in `MarkedRestart`).

## Inputs that remain hypotheses
`hbad` (`D(b)` at one centre fails with probability `≤ b^{-P_*}`; proved by the controller
induction, not here), the minimum lattice spacing, the step bound `J`, and the premise that the
continuation has `≥ .65 H` ready ticks in each `H`-window.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical Topology

namespace ORRW.Theorem11.Coupling

/-! ## 1. Scales -/

/-- `b = ⌊√m/20⌋`. -/
noncomputable def freshB (m : ℕ) : ℕ := ⌊Real.sqrt m / 20⌋₊

/-- `H = ⌈m^.035⌉`. -/
noncomputable def freshH (m : ℕ) : ℕ := ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊

/-- `h_b = ⌈b^.04⌉`. -/
noncomputable def freshh (b : ℕ) : ℕ := ⌈(b : ℝ) ^ (0.04 : ℝ)⌉₊

/-- The visit cap `M_b = ⌈C₀ b² log b⌉`. -/
noncomputable def visitCap (C₀ : ℝ) (b : ℕ) : ℕ := ⌈C₀ * (b : ℝ) ^ 2 * Real.log b⌉₊

/-- `P_* = 10⁶ d⁴`. -/
noncomputable def Pstar (d : ℕ) : ℝ := 10 ^ 6 * (d : ℝ) ^ 4

theorem Pstar_large {d : ℕ} (hd : 1 ≤ d) : 2 * (1000 + (d : ℝ)) < Pstar d := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
    calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  unfold Pstar
  linarith

theorem sqrt_ge_forty {m : ℕ} (hm : 1600 ≤ m) : (40 : ℝ) ≤ Real.sqrt m := by
  have hm' : (1600 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have h0 := Real.sqrt_nonneg (m : ℝ)
  by_contra h
  push_neg at h
  nlinarith

theorem freshB_ge {m : ℕ} (hm : 1600 ≤ m) : Real.sqrt m / 40 ≤ (freshB m : ℝ) := by
  have h40 := sqrt_ge_forty hm
  have hlt := Nat.lt_floor_add_one (Real.sqrt m / 20)
  unfold freshB
  linarith

theorem freshB_le_sqrt (m : ℕ) : (freshB m : ℝ) ≤ Real.sqrt m / 20 :=
  Nat.floor_le (by positivity)

theorem freshB_sq_ge {m : ℕ} (hm : 1600 ≤ m) : (m : ℝ) / 1600 ≤ (freshB m : ℝ) ^ 2 := by
  have h := freshB_ge hm
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have h0 : 0 ≤ Real.sqrt m / 40 := by positivity
  have h2 := pow_le_pow_left₀ h0 h 2
  calc (m : ℝ) / 1600 = (Real.sqrt m / 40) ^ 2 := by rw [div_pow, hsq]; norm_num
    _ ≤ _ := h2

/-- The cap `M_b` exceeds `m + 1` for large `m`. -/
theorem fresh_cap_exceeds (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∀ᶠ m : ℕ in atTop, m + 1 < visitCap C₀ (freshB m) := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (3200 / C₀) := ⟨_, rfl⟩
  have hepos : 0 < e := by rw [he]; exact Real.exp_pos _
  have hloge : Real.log e = 3200 / C₀ := by rw [he, Real.log_exp]
  filter_upwards [eventually_ge_atTop 1600, eventually_ge_atTop ⌈(40 * e) ^ 2⌉₊] with m hm1 hm2
  have hm2' : (40 * e) ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm2)
  have hs : 40 * e ≤ Real.sqrt m := by
    have h := Real.sqrt_le_sqrt hm2'
    rwa [Real.sqrt_sq (by positivity)] at h
  have hb := freshB_ge hm1
  have heb : e ≤ (freshB m : ℝ) := by linarith
  have hlog : 3200 / C₀ ≤ Real.log (freshB m) := by
    have h := Real.log_le_log hepos heb
    rwa [hloge] at h
  have hval : 2 * (m : ℝ) ≤ C₀ * (freshB m : ℝ) ^ 2 * Real.log (freshB m) := by
    have h1 := freshB_sq_ge hm1
    have h2 : C₀ * (freshB m : ℝ) ^ 2 * (3200 / C₀) ≤
        C₀ * (freshB m : ℝ) ^ 2 * Real.log (freshB m) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have h3 : C₀ * (freshB m : ℝ) ^ 2 * (3200 / C₀) = 3200 * (freshB m : ℝ) ^ 2 := by
      field_simp [hC₀.ne']; ring
    linarith
  have h1600 : (1600 : ℝ) ≤ m := by exact_mod_cast hm1
  have hlt : ((m + 1 : ℕ) : ℝ) < C₀ * (freshB m : ℝ) ^ 2 * Real.log (freshB m) := by
    push_cast
    linarith
  exact Nat.lt_ceil.2 hlt

/-- The tick of the `M`-th visit is at least `M - 1`: at most one visit per tick.  Hence a cap
`M > m + 1` is not reached before tick `m + 1`. -/
theorem cap_gt_horizon (visit : ℕ → Prop) (M m c : ℕ) (hM : m + 1 < M)
    (hc : M ≤ ∑ i ∈ Finset.range (c + 1), if visit i then 1 else 0) : m + 1 ≤ c := by
  have h : (∑ i ∈ Finset.range (c + 1), if visit i then 1 else 0) ≤ c + 1 := by
    calc _ ≤ ∑ i ∈ Finset.range (c + 1), 1 :=
          Finset.sum_le_sum (fun i _ => by split_ifs <;> simp)
      _ = c + 1 := by simp
  omega

/-- The union bound over centres costs at most `m^{-1000}` for large `m`
(`P > 2(1000 + d)`, e.g. `P = P_*`). -/
theorem fresh_union_cost (d : ℕ) (C P : ℝ) (hC : 0 ≤ C) (hP : 2 * (1000 + (d : ℝ)) < P) :
    ∀ᶠ m : ℕ in atTop,
      C * ((m : ℝ) + 1) ^ d * (freshB m : ℝ) ^ (-P) ≤ (m : ℝ) ^ (-(1000 : ℝ)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = P / 2 - d - 1000 := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκ]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C * 2 ^ d * 40 ^ P := ⟨_, rfl⟩
  have hmκ : ∀ᶠ m : ℕ in atTop, c ≤ (m : ℝ) ^ κ :=
    ((tendsto_rpow_atTop hκpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [hmκ, eventually_ge_atTop 1600] with m hm1 hm2
  have hm1' : c ≤ (m : ℝ) ^ κ := hm1
  have h1600 : (1600 : ℝ) ≤ m := by exact_mod_cast hm2
  have mpos : (0 : ℝ) < m := by linarith
  have hb := freshB_ge hm2
  have h40 := sqrt_ge_forty hm2
  have hb0 : 0 < Real.sqrt m / 40 := by linarith
  have bpos : (0 : ℝ) < freshB m := hb0.trans_le hb
  have hP0 : 0 ≤ P := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have e1 : (Real.sqrt m) ^ P = (m : ℝ) ^ (P / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul mpos.le]
    congr 1
    ring
  have hq : (m : ℝ) ^ (P / 2) / 40 ^ P ≤ (freshB m : ℝ) ^ P := by
    calc (m : ℝ) ^ (P / 2) / 40 ^ P = (Real.sqrt m) ^ P / 40 ^ P := by rw [e1]
      _ = (Real.sqrt m / 40) ^ P := (Real.div_rpow (Real.sqrt_nonneg _) (by norm_num) P).symm
      _ ≤ (freshB m : ℝ) ^ P := Real.rpow_le_rpow hb0.le hb hP0
  have hinv : (freshB m : ℝ) ^ (-P) ≤ 40 ^ P * (m : ℝ) ^ (-(P / 2)) := by
    rw [Real.rpow_neg bpos.le, Real.rpow_neg mpos.le]
    have hpos : 0 < (m : ℝ) ^ (P / 2) / 40 ^ P := by positivity
    calc ((freshB m : ℝ) ^ P)⁻¹ ≤ ((m : ℝ) ^ (P / 2) / 40 ^ P)⁻¹ := inv_anti₀ hpos hq
      _ = 40 ^ P * ((m : ℝ) ^ (P / 2))⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hpoly : ((m : ℝ) + 1) ^ d ≤ 2 ^ d * (m : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hsplit : (m : ℝ) ^ (-(1000 : ℝ)) = (m : ℝ) ^ κ * (m : ℝ) ^ ((d : ℝ) - P / 2) := by
    rw [← Real.rpow_add mpos]
    congr 1
    rw [hκ]
    ring
  calc C * ((m : ℝ) + 1) ^ d * (freshB m : ℝ) ^ (-P)
      ≤ C * (2 ^ d * (m : ℝ) ^ d) * (40 ^ P * (m : ℝ) ^ (-(P / 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpoly hC) hinv (by positivity) (by positivity)
    _ = c * (m : ℝ) ^ ((d : ℝ) - P / 2) := by
        rw [hc, show (d : ℝ) - P / 2 = (d : ℝ) + (-(P / 2)) by ring, Real.rpow_add mpos,
          Real.rpow_natCast]
        ring
    _ ≤ (m : ℝ) ^ κ * (m : ℝ) ^ ((d : ℝ) - P / 2) :=
        mul_le_mul_of_nonneg_right hm1' (Real.rpow_nonneg mpos.le _)
    _ = (m : ℝ) ^ (-(1000 : ℝ)) := hsplit.symm

/-- `h_b = o(H)`: `15 h_b ≤ H` for large `m` (the exponents are `.02 < .035`). -/
theorem fresh_tiling_scale : ∀ᶠ m : ℕ in atTop, 15 * freshh (freshB m) ≤ freshH m := by
  have hev : ∀ᶠ m : ℕ in atTop, (30 : ℝ) ≤ (m : ℝ) ^ (0.015 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.015)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 30
  filter_upwards [hev, eventually_ge_atTop 1] with m hm1 hm2
  have hm1' : (30 : ℝ) ≤ (m : ℝ) ^ (0.015 : ℝ) := hm1
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast hm2
  have mpos : (0 : ℝ) < m := by linarith
  have hb : (freshB m : ℝ) ≤ Real.sqrt m :=
    (freshB_le_sqrt m).trans (by have := Real.sqrt_nonneg (m : ℝ); linarith)
  have hb' : (freshB m : ℝ) ^ (0.04 : ℝ) ≤ (m : ℝ) ^ (0.02 : ℝ) := by
    calc (freshB m : ℝ) ^ (0.04 : ℝ) ≤ (Real.sqrt m) ^ (0.04 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hb (by norm_num)
      _ = (m : ℝ) ^ (0.02 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul mpos.le]
          norm_num
  have hh : (freshh (freshB m) : ℝ) ≤ (m : ℝ) ^ (0.02 : ℝ) + 1 := by
    unfold freshh
    have h := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ (freshB m : ℝ) ^ (0.04 : ℝ) from Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  have h02 : (1 : ℝ) ≤ (m : ℝ) ^ (0.02 : ℝ) := Real.one_le_rpow h1m (by norm_num)
  have hH : (m : ℝ) ^ (0.035 : ℝ) ≤ (freshH m : ℝ) := Nat.le_ceil _
  have hsplit : (m : ℝ) ^ (0.035 : ℝ) = (m : ℝ) ^ (0.02 : ℝ) * (m : ℝ) ^ (0.015 : ℝ) := by
    rw [← Real.rpow_add mpos]
    norm_num
  rw [hsplit] at hH
  have hmul := mul_le_mul_of_nonneg_left hm1' (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (0.02 : ℝ))
  have key : (15 : ℝ) * (freshh (freshB m) : ℝ) ≤ (freshH m : ℝ) := by linarith
  exact_mod_cast key

/-! ## 2. Local relaxation to full-trace potential -/

/-- `V(A,x) = Σ_{y∈A} (1+|y-x|)^{-2}`. -/
noncomputable def potentialAt {E : Type*} [NormedAddCommGroup E] (A : Finset E) (x : E) : ℝ :=
  ∑ y ∈ A, ((1 + ‖y - x‖)⁻¹) ^ 2

/-- The set of cells recorded through tick `j`. -/
noncomputable def traceSet {E : Type*} (Y : ℕ → E) (j : ℕ) : Finset E :=
  (Finset.range (j + 1)).image Y

theorem traceSet_card_le {E : Type*} (Y : ℕ → E) (j : ℕ) : (traceSet Y j).card ≤ j + 1 :=
  Finset.card_image_le.trans (by simp)

/-- **Adding the far part.**  Cells at distance `≥ r` contribute at most `1/r²` each. -/
theorem potential_far_part {E : Type*} [NormedAddCommGroup E] (A : Finset E) (x : E) {r : ℝ}
    (hr : 0 < r) :
    potentialAt A x ≤ potentialAt (A.filter (fun y => ‖y - x‖ ≤ r)) x + (A.card : ℝ) / r ^ 2 := by
  unfold potentialAt
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun y => ‖y - x‖ ≤ r)
    (fun y => ((1 + ‖y - x‖)⁻¹) ^ 2)
  have h1 : ∀ y ∈ A.filter (fun y => ¬ ‖y - x‖ ≤ r), ((1 + ‖y - x‖)⁻¹) ^ 2 ≤ 1 / r ^ 2 := by
    intro y hy
    have hy' : r ≤ ‖y - x‖ := (lt_of_not_ge (Finset.mem_filter.1 hy).2).le
    have h2 : r ≤ 1 + ‖y - x‖ := by linarith
    have h3 : (1 + ‖y - x‖)⁻¹ ≤ r⁻¹ := inv_anti₀ hr h2
    calc ((1 + ‖y - x‖)⁻¹) ^ 2 ≤ (r⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = 1 / r ^ 2 := by rw [inv_pow, one_div]
  have hfar : ∑ y ∈ A.filter (fun y => ¬ ‖y - x‖ ≤ r), ((1 + ‖y - x‖)⁻¹) ^ 2 ≤
      (A.card : ℝ) / r ^ 2 := by
    calc _ ≤ (A.filter (fun y => ¬ ‖y - x‖ ≤ r)).card • (1 / r ^ 2) :=
          Finset.sum_le_card_nsmul _ _ _ h1
      _ ≤ A.card • (1 / r ^ 2) :=
          nsmul_le_nsmul_left (by positivity) (Finset.card_filter_le _ _)
      _ = (A.card : ℝ) / r ^ 2 := by rw [nsmul_eq_mul]; ring
  linarith

/-- A tick is *relaxed at scale `b`*: `V(A_j ∩ B(Y_j, ρb), Y_j) ≤ K log b`, with `ρ = 1/100`. -/
def RelaxedAt {E : Type*} [NormedAddCommGroup E] (Y : ℕ → E) (K : ℝ) (b : ℕ) (j : ℕ) : Prop :=
  potentialAt ((traceSet Y j).filter (fun y => ‖y - Y j‖ ≤ (1 / 100) * (b : ℝ))) (Y j) ≤
    K * Real.log b

/-- A tick is *ready at horizon `m`*: the full trace potential is at most `(K+1) log m`. -/
def ReadyAt {E : Type*} [NormedAddCommGroup E] (Y : ℕ → E) (K : ℝ) (m : ℕ) (j : ℕ) : Prop :=
  potentialAt (traceSet Y j) (Y j) ≤ (K + 1) * Real.log m

/-- **Local to full.**  At a relaxed tick `j ≤ m` the full-trace potential is at most the local one
plus `(m+1)/(ρb)²`. -/
theorem ready_of_relaxed {E : Type*} [NormedAddCommGroup E] (Y : ℕ → E) (K : ℝ) (b m j : ℕ)
    (hj : j ≤ m) (hb : 0 < b) (hrel : RelaxedAt Y K b j)
    (hbig : K * Real.log b + ((m : ℝ) + 1) / ((1 / 100) * (b : ℝ)) ^ 2 ≤ (K + 1) * Real.log m) :
    ReadyAt Y K m j := by
  have hr : (0 : ℝ) < (1 / 100) * (b : ℝ) := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    positivity
  have h1 := potential_far_part (traceSet Y j) (Y j) hr
  have hcard : ((traceSet Y j).card : ℝ) ≤ (m : ℝ) + 1 := by
    have := traceSet_card_le Y j
    have h2 : (traceSet Y j).card ≤ m + 1 := this.trans (by omega)
    exact_mod_cast h2
  have h3 : ((traceSet Y j).card : ℝ) / ((1 / 100) * (b : ℝ)) ^ 2 ≤
      ((m : ℝ) + 1) / ((1 / 100) * (b : ℝ)) ^ 2 :=
    div_le_div_of_nonneg_right hcard (by positivity)
  unfold ReadyAt
  unfold RelaxedAt at hrel
  linarith

/-- For large `m` the far part is absorbed: `K log b + (m+1)/(ρb)² ≤ (K+1) log m`
(the constant `C(K+1)` of the manuscript can be taken `1`). -/
theorem fresh_potential_log (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ m : ℕ in atTop, K * Real.log (freshB m) +
      ((m : ℝ) + 1) / ((1 / 100) * (freshB m : ℝ)) ^ 2 ≤ (K + 1) * Real.log m := by
  filter_upwards [eventually_ge_atTop 1600, eventually_ge_atTop ⌈Real.exp 32000000⌉₊] with m hm1 hm2
  have h1m : (1600 : ℝ) ≤ m := by exact_mod_cast hm1
  have mpos : (0 : ℝ) < m := by linarith
  have hsq := freshB_sq_ge hm1
  have hb := freshB_ge hm1
  have h40 := sqrt_ge_forty hm1
  have hsq' := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  have hbpos : (0 : ℝ) < freshB m := lt_of_lt_of_le (by linarith) hb
  have hbm : (freshB m : ℝ) ≤ m := by
    have h20 := freshB_le_sqrt m
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hlogb : Real.log (freshB m) ≤ Real.log m := Real.log_le_log hbpos hbm
  have hlog : (32000000 : ℝ) ≤ Real.log m := by
    have h : Real.exp 32000000 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm2)
    have h' := Real.log_le_log (Real.exp_pos _) h
    rwa [Real.log_exp] at h'
  have hQ : (m : ℝ) / 16000000 ≤ ((1 / 100) * (freshB m : ℝ)) ^ 2 := by
    have : ((1 / 100) * (freshB m : ℝ)) ^ 2 = (freshB m : ℝ) ^ 2 / 10000 := by ring
    rw [this]
    linarith
  have hden : 0 < ((1 / 100) * (freshB m : ℝ)) ^ 2 := by positivity
  have hnear : ((m : ℝ) + 1) / ((1 / 100) * (freshB m : ℝ)) ^ 2 ≤ Real.log m := by
    rw [div_le_iff₀ hden]
    have hm := mul_le_mul hlog hQ (by positivity) (by linarith)
    linarith
  have hKl := mul_le_mul_of_nonneg_left hlogb hK
  linarith

/-! ## 3. Counting ticks, tiling and the pigeonhole step -/

/-- Number of ticks among `s, …, s+n-1` at which `ready` holds. -/
noncomputable def rc (ready : ℕ → Prop) (s n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if ready (s + i) then 1 else 0

theorem rc_add (ready : ℕ → Prop) (s n k : ℕ) :
    rc ready s (n + k) = rc ready s n + rc ready (s + n) k := by
  unfold rc
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_assoc]

theorem rc_mono (ready : ℕ → Prop) (s : ℕ) {n n' : ℕ} (h : n ≤ n') :
    rc ready s n ≤ rc ready s n' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rc_add]
  exact Nat.le_add_right _ _

theorem rc_mono_pred (P Q : ℕ → Prop) (s n : ℕ)
    (h : ∀ t, s ≤ t → t < s + n → P t → Q t) : rc P s n ≤ rc Q s n := by
  unfold rc
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.1 hi
  by_cases hp : P (s + i)
  · rw [if_pos hp, if_pos (h (s + i) (by omega) (by omega) hp)]
  · rw [if_neg hp]
    exact Nat.zero_le _

theorem rc_inter (A B : ℕ → Prop) (s n : ℕ) :
    rc A s n + rc B s n ≤ rc (fun t => A t ∧ B t) s n + n := by
  unfold rc
  rw [← Finset.sum_add_distrib]
  calc ∑ i ∈ Finset.range n, ((if A (s + i) then 1 else 0) + (if B (s + i) then 1 else 0))
      ≤ ∑ i ∈ Finset.range n, ((if A (s + i) ∧ B (s + i) then 1 else 0) + 1) :=
        Finset.sum_le_sum (fun i _ => by
          by_cases ha : A (s + i) <;> by_cases hb : B (s + i) <;> simp [ha, hb])
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      simp only [Nat.cast_id]
      apply congrArg (fun a : ℕ => a + n)
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : A (s + i) ∧ B (s + i) <;> simp [h]

theorem exists_of_rc_pos (P : ℕ → Prop) (s n : ℕ) (h : 0 < rc P s n) :
    ∃ i, i < n ∧ P (s + i) := by
  by_contra hno
  push_neg at hno
  have h0 : rc P s n = 0 := by
    unfold rc
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (hno i (Finset.mem_range.1 hi))]
  omega

/-- Tiling by complete windows: if each of the first `q` consecutive windows of length `h` has at
least `3/4` of its ticks ready, so does their union. -/
theorem rc_tiling (ready : ℕ → Prop) (s h q : ℕ)
    (block : ∀ j < q, 3 * h ≤ 4 * rc ready (s + j * h) h) :
    3 * (q * h) ≤ 4 * rc ready s (q * h) := by
  induction q with
  | zero => simp [rc]
  | succ q ih =>
    have e : (q + 1) * h = q * h + h := by ring
    rw [e, rc_add]
    have h1 := ih (fun j hj => block j (by omega))
    have h2 := block q (by omega)
    omega

/-- **Tiling an `H`-window** with complete `h`-windows, each with at least `3/4` ready ticks, gives
at least `0.70 H` ready ticks when `15 h ≤ H` (the discarded tail is shorter than `h`). -/
theorem window_ready_count (ready : ℕ → Prop) (s h H : ℕ) (hh : 0 < h) (hH : 15 * h ≤ H)
    (block : ∀ j < H / h, 3 * h ≤ 4 * rc ready (s + j * h) h) :
    (7 : ℝ) / 10 * H ≤ rc ready s H := by
  have til := rc_tiling ready s h (H / h) block
  have hmono := rc_mono ready s (Nat.div_mul_le_self H h)
  have h1 := Nat.div_add_mod' H h
  have h2 := Nat.mod_lt H hh
  have hnat : 7 * H ≤ 10 * rc ready s H := by omega
  have hr : (7 : ℝ) * H ≤ 10 * rc ready s H := by exact_mod_cast hnat
  linarith

/-- `0.65 H + 0.70 H > H`: a tick that is ready for both paths exists in every `H`-window. -/
theorem common_ready_exists (A B : ℕ → Prop) (s H : ℕ) (hHpos : 0 < H)
    (hA : (13 : ℝ) / 20 * H ≤ rc A s H) (hB : (7 : ℝ) / 10 * H ≤ rc B s H) :
    ∃ t, s ≤ t ∧ t < s + H ∧ A t ∧ B t := by
  have h := rc_inter A B s H
  have hr : (rc A s H : ℝ) + rc B s H ≤ rc (fun t => A t ∧ B t) s H + H := by exact_mod_cast h
  have hHr : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hpos : (0 : ℝ) < rc (fun t => A t ∧ B t) s H := by linarith
  have hpos' : 0 < rc (fun t => A t ∧ B t) s H := by exact_mod_cast hpos
  obtain ⟨i, hi, hAB⟩ := exists_of_rc_pos _ s H hpos'
  exact ⟨s + i, by omega, by omega, hAB.1, hAB.2⟩

/-! ## 4. `D(b)` at the centres of the fresh walk -/

/-- `D(b)`, ordinary test, for the relaxation indicator `rel` of one path: every window of `h`
ticks that starts at a tick `s` with `inBall s` and ends by the cap has at least `p h` relaxed
ticks.  (`inBall s` says that the path is in `B(u,b)` at tick `s`.) -/
def OrdinaryTest (rel : ℕ → Prop) (inBall : ℕ → Prop) (cap h : ℕ) (p : ℝ) : Prop :=
  ∀ s, inBall s → s + h ≤ cap → p * h ≤ rc rel s h

/-- The window starting at a tick uses its own starting cell as centre: if `D(b)` holds at every
centre in `U` and the path stays in `U` for ticks `≤ m`, every window of `h` ticks inside the
first `m+1` ticks has `≥ 3/4` of its ticks relaxed. -/
theorem fresh_blocks {E : Type*} [PseudoMetricSpace E] (Y : ℕ → E) (U : Set E) (b : ℝ)
    (hb : 0 < b) (rel : ℕ → Prop) (cap h m : ℕ) (hh : 0 < h) (p : ℝ) (hp : 3 / 4 ≤ p)
    (hcap : m + 1 ≤ cap) (hU : ∀ s ≤ m, Y s ∈ U)
    (tests : ∀ u ∈ U, OrdinaryTest rel (fun s => Y s ∈ Metric.ball u b) cap h p) :
    ∀ s, s + h ≤ m + 1 → 3 * h ≤ 4 * rc rel s h := by
  intro s hs
  have hs0 : s ≤ m := by omega
  have hmem : Y s ∈ Metric.ball (Y s) b := Metric.mem_ball_self hb
  have key := tests (Y s) (hU s hs0) s hmem (hs.trans hcap)
  have h1 : (3 / 4 : ℝ) * h ≤ p * h := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg h)
  have h2 : (3 * h : ℝ) ≤ 4 * rc rel s h := by linarith
  exact_mod_cast h2

/-- **Fresh-window count.**  On the event that `D(b)` holds at every centre, every `H`-window
inside the first `m+1` ticks of the fresh path contains at least `0.70 H` ticks that are ready
(full-trace potential at most `(K+1) log m`): tile by complete `h_b`-windows, then pass from the
relaxed ticks to the ready ticks by the local-to-full bound. -/
theorem fresh_window_ready {E : Type*} [NormedAddCommGroup E] (Y : ℕ → E) (U : Set E) (K : ℝ)
    (m b h H cap : ℕ) (hb : 0 < b) (hh : 0 < h) (hH : 15 * h ≤ H) (hcap : m + 1 ≤ cap)
    (hbig : K * Real.log b + ((m : ℝ) + 1) / ((1 / 100) * (b : ℝ)) ^ 2 ≤ (K + 1) * Real.log m)
    (hU : ∀ s ≤ m, Y s ∈ U)
    (tests : ∀ u ∈ U, OrdinaryTest (RelaxedAt Y K b) (fun s => Y s ∈ Metric.ball u (b : ℝ)) cap h
      (3 / 4)) :
    ∀ s, s + H ≤ m + 1 → (7 : ℝ) / 10 * H ≤ rc (ReadyAt Y K m) s H := by
  intro s hs
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have blocks := fresh_blocks Y U (b : ℝ) hbR (RelaxedAt Y K b) cap h m hh (3 / 4) le_rfl hcap hU
    tests
  have hrel : (7 : ℝ) / 10 * H ≤ rc (RelaxedAt Y K b) s H := by
    apply window_ready_count (RelaxedAt Y K b) s h H hh hH
    intro j hj
    have hjh : (j + 1) * h ≤ H := by
      have : (j + 1) * h ≤ H / h * h := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hj)
      exact this.trans (Nat.div_mul_le_self H h)
    apply blocks (s + j * h)
    have : j * h + h = (j + 1) * h := by ring
    omega
  have hmono : rc (RelaxedAt Y K b) s H ≤ rc (ReadyAt Y K m) s H := by
    apply rc_mono_pred
    intro t ht1 ht2 hrt
    exact ready_of_relaxed Y K b m t (by omega) hb hrt hbig
  have hmono' : (rc (RelaxedAt Y K b) s H : ℝ) ≤ rc (ReadyAt Y K m) s H := by exact_mod_cast hmono
  linarith

/-- **Export: the usable-window input** of `MarkedRestart.retryStoppedError`.  Suppose that on the
window premise, every `H`-window before the stop contains at least `0.65 H` ticks that are ready
for the continuation and at least `0.70 H` ticks that are ready for the fresh path.  Then every
`H`-window contains a tick ready for both, which is the `windows` hypothesis (with
`ready w t := readyC w t ∧ readyF w t`). -/
theorem usable_window_input {Ωw : Type*} (kill : Ωw → ℕ) (readyC readyF : Ωw → ℕ → Prop)
    (premise : Set Ωw) (H : ℕ) (hH : 0 < H)
    (cont : ∀ w ∈ premise, ∀ s, s + H ≤ kill w → (13 : ℝ) / 20 * H ≤ rc (readyC w) s H)
    (fresh : ∀ w ∈ premise, ∀ s, s + H ≤ kill w → (7 : ℝ) / 10 * H ≤ rc (readyF w) s H) :
    ∀ w ∈ premise, ∀ s, s + H ≤ kill w →
      ∃ t, s ≤ t ∧ t < s + H ∧ (readyC w t ∧ readyF w t) := by
  intro w hw s hs
  exact common_ready_exists (readyC w) (readyF w) s H hH (cont w hw s hs) (fresh w hw s hs)

/-! ## 5. Lattice counting -/

section Packing

variable {d : ℕ}

/-- **Lattice counting.**  A finite set of points with pairwise distances `≥ s` inside a ball of
radius `R` has at most `(1 + 2R/s)^d` points (disjoint balls of radius `s/2`). -/
theorem packing_count (Λ : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    (R s : ℝ) (hs : 0 < s) (hR : 0 ≤ R)
    (hsep : ∀ y ∈ Λ, ∀ z ∈ Λ, y ≠ z → s ≤ dist y z) (hin : ∀ y ∈ Λ, dist y x ≤ R) :
    (Λ.card : ℝ) ≤ (1 + 2 * R / s) ^ d := by
  have hdisj : (Λ : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun y => Metric.ball y (s / 2)) := by
    intro y hy z hz hyz
    have := hsep y hy z hz hyz
    exact Metric.ball_disjoint_ball (by linarith)
  have hsub : (⋃ y ∈ Λ, Metric.ball y (s / 2)) ⊆ Metric.ball x (R + s / 2) := by
    intro p hp
    obtain ⟨y, hy, hpy⟩ := Set.mem_iUnion₂.1 hp
    rw [Metric.mem_ball] at hpy ⊢
    have := hin y hy
    have := dist_triangle p y x
    linarith
  have hsum := measure_biUnion_finset (s := Λ)
    (f := fun y => Metric.ball y (s / 2))
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hdisj
    (fun _ _ => Metric.isOpen_ball.measurableSet)
  have hr1 : 0 < s / 2 := by linarith
  have hr2 : 0 < R + s / 2 := by linarith
  have hb1 : ∀ y : EuclideanSpace ℝ (Fin d), MeasureTheory.volume (Metric.ball y (s / 2)) =
      ENNReal.ofReal ((s / 2) ^ d) * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro y
    rw [MeasureTheory.Measure.addHaar_ball_of_pos _ _ hr1, finrank_euclideanSpace_fin]
  have hb2 : MeasureTheory.volume (Metric.ball x (R + s / 2)) =
      ENNReal.ofReal ((R + s / 2) ^ d) *
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [MeasureTheory.Measure.addHaar_ball_of_pos _ _ hr2, finrank_euclideanSpace_fin]
  set ω : ℝ := (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have h0 : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      ENNReal.ofReal ω := (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hωpos : 0 < ω := ENNReal.toReal_pos
    (Metric.measure_ball_pos MeasureTheory.volume _ one_pos).ne' measure_ball_lt_top.ne
  have hle : MeasureTheory.volume (⋃ y ∈ Λ, Metric.ball y (s / 2)) ≤
      MeasureTheory.volume (Metric.ball x (R + s / 2)) := MeasureTheory.measure_mono hsub
  rw [hsum, hb2, h0] at hle
  simp only [hb1, h0, Finset.sum_const, nsmul_eq_mul] at hle
  have hp1 : 0 ≤ (s / 2) ^ d := by positivity
  have hp2 : 0 ≤ (R + s / 2) ^ d := by positivity
  rw [← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hp2,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hpd : 0 < (s / 2) ^ d := by positivity
  have hdiv : (Λ.card : ℝ) ≤ (R + s / 2) ^ d / (s / 2) ^ d := by
    rw [le_div_iff₀ hpd]
    have := hle
    nlinarith [hωpos]
  calc (Λ.card : ℝ) ≤ (R + s / 2) ^ d / (s / 2) ^ d := hdiv
    _ = (1 + 2 * R / s) ^ d := by
        rw [← div_pow]
        congr 1
        field_simp
        ring

/-- The cells within distance `Jm` of an initial cell number at most `C'(m+1)^d`, with
`C' = (1 + 2J/s)^d`, when the lattice has minimum spacing `s`. -/
theorem centres_count (Λ : Finset (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    (J s : ℝ) (m : ℕ) (hs : 0 < s) (hJ : 0 ≤ J)
    (hsep : ∀ y ∈ Λ, ∀ z ∈ Λ, y ≠ z → s ≤ dist y z) (hin : ∀ y ∈ Λ, dist y x ≤ J * m) :
    (Λ.card : ℝ) ≤ (1 + 2 * J / s) ^ d * ((m : ℝ) + 1) ^ d := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h := packing_count Λ x (J * m) s hs (mul_nonneg hJ hm) hsep hin
  have hle : 1 + 2 * (J * m) / s ≤ (1 + 2 * J / s) * ((m : ℝ) + 1) := by
    have h2 : 0 ≤ 2 * J / s := by positivity
    have e : (1 + 2 * J / s) * ((m : ℝ) + 1) = 1 + 2 * (J * m) / s + (m + 2 * J / s) := by
      field_simp
      ring
    rw [e]
    have h3 : 0 ≤ (m : ℝ) + 2 * J / s := by positivity
    linarith
  calc (Λ.card : ℝ) ≤ (1 + 2 * (J * m) / s) ^ d := h
    _ ≤ ((1 + 2 * J / s) * ((m : ℝ) + 1)) ^ d :=
        pow_le_pow_left₀ (by positivity) hle d
    _ = _ := mul_pow _ _ _

end Packing

/-! ## 6. Union bound, joint event, conditional law of the unread rows -/

/-- Union bound over the centres. -/
theorem fresh_window_failure {Ω ι : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (U : Finset ι) (Bad : ι → Set Ω) (ε : ℝ)
    (hbad : ∀ u ∈ U, ν.real (Bad u) ≤ ε) :
    ν.real (⋃ u ∈ U, Bad u) ≤ (U.card : ℝ) * ε := by
  have h1 : ν (⋃ u ∈ U, Bad u) ≤ ∑ u ∈ U, ν (Bad u) := measure_biUnion_finset_le U Bad
  calc ν.real (⋃ u ∈ U, Bad u) ≤ ∑ u ∈ U, ν.real (Bad u) := by
        simp only [measureReal_def]
        rw [← ENNReal.toReal_sum (fun u _ => measure_ne_top ν _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun u _ => measure_ne_top ν _) h1
    _ ≤ ∑ u ∈ U, ε := Finset.sum_le_sum hbad
    _ = (U.card : ℝ) * ε := by simp

/-- **The joint event.**  If the number of centres is at most `C (m+1)^d` and `D(b)` fails at each
centre with probability at most `b^{-P}`, `P > 2(1000+d)`, then for large `m` the probability that
`D(b)` fails at some centre is at most `m^{-1000}`.  This is an event of the fresh rows. -/
theorem fresh_failure_small {Ω ι : Type*} [MeasurableSpace Ω] (d : ℕ) (C P : ℝ) (hC : 0 ≤ C)
    (hP : 2 * (1000 + (d : ℝ)) < P) :
    ∀ᶠ m : ℕ in atTop, ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (U : Finset ι)
      (Bad : ι → Set Ω), (U.card : ℝ) ≤ C * ((m : ℝ) + 1) ^ d →
      (∀ u ∈ U, ν.real (Bad u) ≤ (freshB m : ℝ) ^ (-P)) →
      ν.real (⋃ u ∈ U, Bad u) ≤ (m : ℝ) ^ (-(1000 : ℝ)) := by
  filter_upwards [fresh_union_cost d C P hC hP] with m hm
  intro ν _ U Bad hcard hbad
  have h := fresh_window_failure ν U Bad _ hbad
  have hpos : 0 ≤ (freshB m : ℝ) ^ (-P) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact h.trans ((mul_le_mul_of_nonneg_right hcard hpos).trans hm)

/-- **The fresh law of the unread rows.**  At every observed stopping history of positive mass the
unread block has the iid law, so an event `Fresh` of the fresh rows has conditional probability
equal to its unconditional probability.  In particular the bound `m^{-1000}` of
`fresh_failure_small` holds conditionally at every observed history. -/
theorem fresh_event_conditional {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (ν : Measure A) [IsProbabilityMeasure ν] {N m : ℕ}
    (τ : (Fin N → A) → ℕ) (stop : ProposalStoppingRule τ) (w₀ : Fin N → A)
    (fit : τ w₀ + m ≤ N)
    (hpos : (iid ν N) (stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}) ≠ 0)
    (Fresh : Set (Fin m → A)) (hF : MeasurableSet Fresh) :
    (ProbabilityTheory.cond (iid ν N) (stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}))
      (proposalSuffix (τ w₀) m fit ⁻¹' Fresh) = iid ν m Fresh := by
  have law := stoppedSuffixLaw ν τ stop w₀ fit hpos
  exact law.measure_preimage hF.nullMeasurableSet

/-! ## 7. All the asymptotic requirements at once -/

/-- For large `m`: the cap exceeds `m+1`, the windows tile (`15 h_b ≤ H`), the local-to-full bound
is absorbed, the union bound costs at most `m^{-1000}`, and `b, h_b > 0`. -/
theorem fresh_scales (d : ℕ) (hd : 1 ≤ d) (C₀ K C : ℝ) (hC₀ : 0 < C₀) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∀ᶠ m : ℕ in atTop,
      m + 1 < visitCap C₀ (freshB m) ∧ 15 * freshh (freshB m) ≤ freshH m ∧
      K * Real.log (freshB m) + ((m : ℝ) + 1) / ((1 / 100) * (freshB m : ℝ)) ^ 2 ≤
        (K + 1) * Real.log m ∧
      C * ((m : ℝ) + 1) ^ d * (freshB m : ℝ) ^ (-Pstar d) ≤ (m : ℝ) ^ (-(1000 : ℝ)) ∧
      0 < freshB m ∧ 0 < freshh (freshB m) := by
  filter_upwards [fresh_cap_exceeds C₀ hC₀, fresh_tiling_scale, fresh_potential_log K hK,
    fresh_union_cost d C (Pstar d) hC (Pstar_large hd), eventually_ge_atTop 1600]
    with m h1 h2 h3 h4 h5
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · have hb := freshB_ge h5
    have h40 := sqrt_ge_forty h5
    have : (0 : ℝ) < freshB m := by linarith
    exact_mod_cast this
  · unfold freshh
    apply Nat.ceil_pos.2
    have hb := freshB_ge h5
    have h40 := sqrt_ge_forty h5
    have : (0 : ℝ) < freshB m := by linarith
    exact Real.rpow_pos_of_pos this _

#print axioms ORRW.Theorem11.Coupling.fresh_cap_exceeds
#print axioms ORRW.Theorem11.Coupling.fresh_union_cost
#print axioms ORRW.Theorem11.Coupling.fresh_tiling_scale
#print axioms ORRW.Theorem11.Coupling.potential_far_part
#print axioms ORRW.Theorem11.Coupling.ready_of_relaxed
#print axioms ORRW.Theorem11.Coupling.fresh_potential_log
#print axioms ORRW.Theorem11.Coupling.window_ready_count
#print axioms ORRW.Theorem11.Coupling.common_ready_exists
#print axioms ORRW.Theorem11.Coupling.fresh_window_ready
#print axioms ORRW.Theorem11.Coupling.usable_window_input
#print axioms ORRW.Theorem11.Coupling.packing_count
#print axioms ORRW.Theorem11.Coupling.centres_count
#print axioms ORRW.Theorem11.Coupling.fresh_failure_small
#print axioms ORRW.Theorem11.Coupling.fresh_event_conditional
#print axioms ORRW.Theorem11.Coupling.fresh_scales

end ORRW.Theorem11.Coupling
