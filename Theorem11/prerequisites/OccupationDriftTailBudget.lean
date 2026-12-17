import OccupationGaussianMoments
import BrownianMaximalTail

/-!
Task 56: remove the Brownian maximal-tail hypothesis `hε` (and the order-of-choices hypotheses `hC3`,
`ha₁`) from the occupation drift proof.

Write `ρ = rr b z x₀` and `m = ⌊a₀ ρ²⌋₊`.
* `hε_exp_bound`:  `P(∃ j ≤ m, ‖B_j‖ > ρ/8) ≤ 2d · exp (-(c_d / a₀))` with `c_d = 5/(704 d)`.
  It combines `good_event_compl_le` (`BrownianMaximalTail.lean`) with `m ≤ a₀ ρ²`.  The case `m = 0` is
  handled directly: `B_0 = 0`, so the bad event is empty.
* `exp_tail_small`: `2d · exp(-(c/a)) ≤ ζ a` as soon as `a ≤ ζ c² / (4d)` (from `exp x ≥ x²/2`).
* `tailCut d ζ₀`: a positive cutoff, `≤ 1`, below which `hε`, `hC3` and `a₀ ≤ 1` all hold for every `a₀`.
* `log_block_proxy_budget` (export): `log_block_proxy_gaussian` with `hε`, `hC3`, `ha₁` discharged by
  the single hypothesis `a₀ ≤ tailCut d ζ₀`.

Still hypotheses of the export: the hole-hit estimate `hzeta`, the walk-Brownian coupling facts
(`hcoup`, `hlin`, `hDb`, …), `hζ`, `hζ'` and the structure of the occupation record.

`BrownianMaximalTail.lean` is included unchanged from branch `lean/brownian-maximal-tail` (956c51d),
since the two files lived on different branches.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Classical Topology

namespace ORRW.Theorem11.Occupation

section Budget

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The exponent constant `c_d` of the maximal tail at scale `ρ/8`, `m ≤ a₀ ρ²`:
`(5/(11 d)) · (1/64) = 5/(704 d)`. -/
noncomputable def tailExp (d : ℕ) : ℝ := 5 / (704 * (d : ℝ))

theorem tailExp_pos (hd : 1 ≤ d) : 0 < tailExp d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold tailExp
  positivity

/-- For `m = 0` the bad event is empty (`B_0 = 0`). -/
theorem bad_event_zero (B : OccupationBrownian d Ξ) (s : ℝ) (hs : 0 ≤ s) :
    B.law.real {w | ∀ j : ℕ, j ≤ 0 → ‖B.path j w‖ ≤ s}ᶜ = 0 := by
  have e : {w : Ξ | ∀ j : ℕ, j ≤ 0 → ‖B.path j w‖ ≤ s}ᶜ = ∅ := by
    ext w
    simp only [mem_compl_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_not]
    intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0]
    simpa [B.zero] using hs
  rw [e]
  simp

/-- **The maximal tail at the block scale** (`hε`, exponential form). -/
theorem hε_exp_bound (hd : 1 ≤ d) (B : OccupationBrownian d Ξ) (ρ a₀ : ℝ) (hρ : 0 < ρ)
    (ha₀ : 0 < a₀) (m : ℕ) (hmle : (m : ℝ) ≤ a₀ * ρ ^ 2) :
    B.law.real {w | ∀ j ≤ m, ‖B.path j w‖ ≤ ρ / 8}ᶜ ≤
      (2 * d) * Real.exp (-(tailExp d / a₀)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos : 0 ≤ (2 * (d : ℝ)) * Real.exp (-(tailExp d / a₀)) := by positivity
  by_cases hm0 : m = 0
  · subst hm0
    rw [bad_event_zero B (ρ / 8) (by positivity)]
    exact hpos
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    refine (good_event_compl_le B hd m (ρ / 8) (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    have h1 : 1 / (64 * a₀) ≤ (ρ / 8) ^ 2 / m := by
      rw [le_div_iff₀ hmpos]
      calc 1 / (64 * a₀) * (m : ℝ) ≤ 1 / (64 * a₀) * (a₀ * ρ ^ 2) :=
            mul_le_mul_of_nonneg_left hmle (by positivity)
        _ = (ρ / 8) ^ 2 := by
            rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
            ring
    calc tailExp d / a₀ = (5 / (11 * (d : ℝ))) * (1 / (64 * a₀)) := by
          unfold tailExp
          ring
      _ ≤ (5 / (11 * (d : ℝ))) * ((ρ / 8) ^ 2 / m) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

end Budget

/-! ### The cutoff -/

/-- `2D · exp(-(c/a)) ≤ ζ a` for `a ≤ ζ c² / (4D)`. -/
theorem exp_tail_small {c ζ D a : ℝ} (hc : 0 < c) (hD : 0 < D) (ha : 0 < a)
    (hale : a ≤ ζ * c ^ 2 / (4 * D)) :
    (2 * D) * Real.exp (-(c / a)) ≤ ζ * a := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = c / a := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxa : x * a = c := by rw [hx]; exact div_mul_cancel₀ c ha.ne'
  have h1 : x ^ 2 / 2 ≤ Real.exp x := by
    have := Real.quadratic_le_exp_of_nonneg hx0
    linarith
  have h2 : Real.exp (-x) * (x ^ 2 / 2) ≤ 1 := by
    calc Real.exp (-x) * (x ^ 2 / 2) ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (-x) * c ^ 2 ≤ 2 * a ^ 2 := by
    have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg a)
    rw [← hxa]
    nlinarith [h4]
  have hc2 : 0 < c ^ 2 := by positivity
  have h5 : 4 * D * a ≤ ζ * c ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hale
    linarith
  rw [← hx]
  refine le_of_mul_le_mul_right ?_ hc2
  calc (2 * D) * Real.exp (-x) * c ^ 2 = (2 * D) * (Real.exp (-x) * c ^ 2) := by ring
    _ ≤ (2 * D) * (2 * a ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (4 * D * a) * a := by ring
    _ ≤ (ζ * c ^ 2) * a := mul_le_mul_of_nonneg_right h5 ha.le
    _ = ζ * a * c ^ 2 := by ring

/-- The positive cutoff on `a₀`, depending only on `d` and `ζ₀`. -/
noncomputable def tailCut (d : ℕ) (ζ₀ : ℝ) : ℝ :=
  min (min 1 (ζ₀ * tailExp d ^ 2 / (4 * (d : ℝ)))) ((1 / (300 * (blockC3 d + 1))) ^ 2)

theorem tailCut_pos {d : ℕ} (hd : 1 ≤ d) {ζ₀ : ℝ} (hζ₀ : 0 < ζ₀) : 0 < tailCut d ζ₀ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hC := blockC3_nonneg d
  have hT := tailExp_pos hd
  unfold tailCut
  refine lt_min (lt_min one_pos ?_) ?_
  · positivity
  · positivity

theorem tailCut_le_one (d : ℕ) (ζ₀ : ℝ) : tailCut d ζ₀ ≤ 1 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem tailCut_le_exp (d : ℕ) (ζ₀ : ℝ) :
    tailCut d ζ₀ ≤ ζ₀ * tailExp d ^ 2 / (4 * (d : ℝ)) :=
  (min_le_left _ _).trans (min_le_right _ _)

/-- `hC3` below the cutoff. -/
theorem hC3_of_cut (d : ℕ) (ζ₀ a₀ : ℝ) (h : a₀ ≤ tailCut d ζ₀) :
    15 * blockC3 d * Real.sqrt a₀ ≤ 1 / 20 := by
  have hC := blockC3_nonneg d
  have h1 : a₀ ≤ (1 / (300 * (blockC3 d + 1))) ^ 2 := h.trans (min_le_right _ _)
  have hpos : 0 < 300 * (blockC3 d + 1) := by positivity
  have hs : Real.sqrt a₀ ≤ 1 / (300 * (blockC3 d + 1)) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact h1
  have e : 15 * blockC3 d * (1 / (300 * (blockC3 d + 1))) ≤ 1 / 20 := by
    rw [mul_one_div, div_le_iff₀ hpos]
    linarith
  calc 15 * blockC3 d * Real.sqrt a₀ ≤ 15 * blockC3 d * (1 / (300 * (blockC3 d + 1))) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 1 / 20 := e

section Export

variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- `hε` below the cutoff, for every `a₀`: `P(∃ j ≤ m, ‖B_j‖ > ρ/8) ≤ ζ₀ a₀`. -/
theorem hε_of_cut (hd : 1 ≤ d) (B : OccupationBrownian d Ξ) (ζ₀ : ℝ)
    (ρ a₀ : ℝ) (hρ : 0 < ρ) (ha₀ : 0 < a₀) (m : ℕ) (hmle : (m : ℝ) ≤ a₀ * ρ ^ 2)
    (h : a₀ ≤ tailCut d ζ₀) :
    B.law.real {w | ∀ j ≤ m, ‖B.path j w‖ ≤ ρ / 8}ᶜ ≤ ζ₀ * a₀ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  exact (hε_exp_bound hd B ρ a₀ hρ ha₀ m hmle).trans
    (exp_tail_small (tailExp_pos hd) hd0 ha₀ (h.trans (tailCut_le_exp d ζ₀)))

/-- **Drift theorem with `hε`, `hC3` and `a₀ ≤ 1` discharged.**  For every `d ≥ 4` and `ζ₀ > 0` there
is the cutoff `tailCut d ζ₀ > 0` (`tailCut_pos`) such that every `a₀ ≤ tailCut d ζ₀` satisfies the
hypotheses of `log_block_proxy_gaussian` that concerned the Brownian maximal tail and the order of
choices.  The hole-hit estimate `hzeta`, the coupling facts and `hζ`, `hζ'` remain hypotheses. -/
theorem log_block_proxy_budget [Nonempty (EuclideanSpace ℝ (Fin d))] (hd : 4 ≤ d)
    (B : OccupationBrownian d Ξ) (ν : Measure Ω) (E D : Set Ω)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (region : Set (EuclideanSpace ℝ (Fin d))) (s m : ℕ)
    (cfg : Ω → Cfg (EuclideanSpace ℝ (Fin d))) (hY : ∀ v, (cfg v).Y = Y v)
    (b a₀ : ℝ) (z x₀ : EuclideanSpace ℝ (Fin d)) (hb : 0 < b) (ha₀ : 0 < a₀)
    (hab : 1 ≤ a₀ * b ^ 2) (hpar : ∀ v ∈ E, (cfg v).b = b ∧ (cfg v).z = z ∧ (cfg v).a = a₀)
    (hstart : ∀ v ∈ E, Y v s = x₀) (hm : m = ⌊a₀ * vr b z x₀⌋₊) (h2 : 2 ≤ a₀ * vr b z x₀)
    (H : Finset (EuclideanSpace ℝ (Fin d))) (Lr J : ℝ) (hLr : 0 ≤ Lr) (hJ : 0 ≤ J)
    (hUL : ∀ v ∈ E, ∀ x ∈ (cfg v).UL, ∃ h ∈ H, dist x h ≤ Lr)
    (hjump : ∀ v ∈ E, ∀ j, j < (cfg v).e → dist (Y v j) (Y v (j + 1)) ≤ J)
    (hDb : 4 * (J + skipB Lr J H.card) ≤ b)
    (hend : ∀ v ∈ E, (cfg v).e ≤ T v)
    (hreg : ∀ v ∈ E, ∀ i, s ≤ i → i < (cfg v).e → Y v i ∈ region)
    (hhit : ∀ v ∈ E, v ∉ D → ∀ j, s ≤ j → j ≤ s + m → j < (cfg v).e → Y v j ∉ (cfg v).U5)
    (hcoup : (m : ℝ) ^ (0.492 : ℝ) ≤ rr b z x₀ / 16)
    (ζ₀ : ℝ) (hcut : a₀ ≤ tailCut d ζ₀)
    (hlin : 3 * ((m : ℝ) ^ (0.492 : ℝ) + skipB Lr J H.card) / rr b z x₀ ≤ 4 / 100 * a₀)
    (hζ : ζ₀ ≤ 1 / (400 * blockCP d)) (hζ' : ζ₀ ≤ 1 / 100)
    (hzeta : (m : ℝ) ^ (-6 : ℝ) + ν.real D ≤ ζ₀ * a₀) :
    HasScoreProxy B ν E Y T region s m (fun v => blockScore (cfg v) s) (a₀ / 10) := by
  have hmle : (m : ℝ) ≤ a₀ * rr b z x₀ ^ 2 := by
    have h := Nat.floor_le (mul_nonneg ha₀.le (vr_pos hb z x₀).le)
    rw [← hm] at h
    rw [rr_sq hb z x₀]
    exact h
  exact log_block_proxy_gaussian hd B ν E D Y T region s m cfg hY b a₀ z x₀ hb ha₀
    (hcut.trans (tailCut_le_one d ζ₀)) hab hpar hstart hm h2 H Lr J hLr hJ hUL hjump hDb hend hreg
    hhit hcoup ζ₀ (hC3_of_cut d ζ₀ a₀ hcut) hlin
    (hε_of_cut (by omega) B ζ₀ (rr b z x₀) a₀ (rr_pos hb z x₀) ha₀ m hmle hcut) hζ hζ' hzeta

end Export

#print axioms hε_exp_bound
#print axioms exp_tail_small
#print axioms tailCut_pos
#print axioms hC3_of_cut
#print axioms hε_of_cut
#print axioms log_block_proxy_budget

end ORRW.Theorem11.Occupation
