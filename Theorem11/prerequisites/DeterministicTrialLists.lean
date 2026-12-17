import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Deterministic lists: weights, forbidden balls, catalogue, union bound

This formalizes the list construction and catalogue bound in `ORRW.tex`,
lines 933–938 at commit 804e6b7.

Proved here:
* `retained_weight`: deleting a failed set of at most `F₀` centres of weights in `[0,1]`
  loses at most `F₀` of the total weight;
* `rounded_weight`: rounding the retained weights down to multiples of `1/M`, `M ≥ 2J'+2`,
  over at most `J'` terms, loses at most `1/2 < 1`;
* `list_weight_total`: for `2(F₀+1) ≤ c√k` the rounded weights sum to at least `(c/2)√k`
  (so `c₂ = c/2`); `positive_weight_ge`: positive rounded weights are `≥ 1/M`;
* `forbidden_ball_misses`: the ball of radius `ρ` about a point within `δ` of `z̄` misses a set
  `F` all of whose points are at distance `≥ 16 ℓ` from `z̄`, whenever `ρ + δ ≤ 16 ℓ`;
* `construct_rounded_list`: take fixed candidate points on each tangent sphere, delete failed
  centres and omit zero weights to produce rounded points and integer weight codes;
* `card_listCode`, `catalogue_card_le`: the lists live in a fixed finite catalogue whose size is
  at most `R^(d J_* + 4 d J' + 2)`;
* `union_bound_selected`: the union bound holds for a list selected from the observed flags,
  because the selected list always lies in the catalogue (the selector need not be measurable).

The available points on the tangent spheres and the packing estimates for cells, points,
and scale and annulus data enter as hypotheses. The catalogue bound absorbs their fixed
multiplicative constants.
-/

open MeasureTheory Finset

namespace ORRW.DeterministicTrialLists

section Weights

variable {ι : Type*}

/-- Rounding down to a multiple of `1/M` loses less than `1/M`. -/
theorem round_down_ge (M : ℕ) (hM : 0 < M) (w : ℝ) (hw : 0 ≤ w) :
    w - 1 / (M : ℝ) ≤ (⌊(M : ℝ) * w⌋₊ : ℝ) / M ∧ (⌊(M : ℝ) * w⌋₊ : ℝ) / M ≤ w := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (⌊(M : ℝ) * w⌋₊ : ℝ) ≤ (M : ℝ) * w := Nat.floor_le (by positivity)
  have h2 : (M : ℝ) * w < (⌊(M : ℝ) * w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · rw [le_div_iff₀ hMp]
    have : (w - 1 / (M : ℝ)) * M = M * w - 1 := by
      field_simp
      ring
    rw [this]; linarith
  · rw [div_le_iff₀ hMp]; linarith

/-- A positive rounded weight is at least `1/M`. -/
theorem positive_weight_ge (M : ℕ) (hM : 0 < M) (w : ℝ)
    (hpos : 0 < (⌊(M : ℝ) * w⌋₊ : ℝ) / M) : 1 / (M : ℝ) ≤ (⌊(M : ℝ) * w⌋₊ : ℝ) / M := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hn : 0 < ⌊(M : ℝ) * w⌋₊ := by
    by_contra h
    have : ⌊(M : ℝ) * w⌋₊ = 0 := Nat.eq_zero_of_not_pos h
    rw [this] at hpos
    simp at hpos
  have : (1 : ℝ) ≤ (⌊(M : ℝ) * w⌋₊ : ℝ) := by exact_mod_cast hn
  exact div_le_div_of_nonneg_right this hMp.le

/-- Deleting at most `F₀` failed centres, each of weight at most one, loses at most `F₀`. -/
theorem retained_weight [DecidableEq ι] (s Fl : Finset ι) (hFl : Fl ⊆ s) (w : ι → ℝ)
    (hw1 : ∀ i, w i ≤ 1) (F₀ : ℕ) (hF : Fl.card ≤ F₀) (c k : ℝ)
    (hsum : c * Real.sqrt k ≤ ∑ i ∈ s, w i) :
    c * Real.sqrt k - F₀ ≤ ∑ i ∈ s \ Fl, w i := by
  classical
  have h1 : ∑ i ∈ s \ Fl, w i + ∑ i ∈ Fl, w i = ∑ i ∈ s, w i := Finset.sum_sdiff hFl
  have h2 : ∑ i ∈ Fl, w i ≤ (Fl.card : ℝ) := by
    calc ∑ i ∈ Fl, w i ≤ ∑ _i ∈ Fl, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hw1 i)
      _ = (Fl.card : ℝ) := by simp
  have h3 : (Fl.card : ℝ) ≤ F₀ := by exact_mod_cast hF
  linarith

/-- Rounding the retained weights (at most `J'` terms) down to multiples of `1/M`, `M ≥ 2J'+2`,
loses at most `1/2`. -/
theorem rounded_weight (T : Finset ι) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (J' M : ℕ)
    (hT : T.card ≤ J') (hM : 2 * J' + 2 ≤ M) :
    ∑ i ∈ T, w i - 1 / 2 ≤ ∑ i ∈ T, (⌊(M : ℝ) * w i⌋₊ : ℝ) / M := by
  have hM0 : 0 < M := by omega
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM0
  have h1 : ∑ i ∈ T, (w i - 1 / (M : ℝ)) ≤ ∑ i ∈ T, (⌊(M : ℝ) * w i⌋₊ : ℝ) / M :=
    Finset.sum_le_sum (fun i _ => (round_down_ge M hM0 (w i) (hw0 i)).1)
  have h2 : ∑ i ∈ T, (w i - 1 / (M : ℝ)) = ∑ i ∈ T, w i - (T.card : ℝ) * (1 / (M : ℝ)) := by
    rw [Finset.sum_sub_distrib]; simp
  have h3 : (T.card : ℝ) * (1 / (M : ℝ)) ≤ 1 / 2 := by
    have hc : (T.card : ℝ) ≤ J' := by exact_mod_cast hT
    have hMr : (2 * J' + 2 : ℝ) ≤ M := by exact_mod_cast hM
    rw [← div_eq_mul_one_div, div_le_iff₀ hMp]
    nlinarith
  linarith

/-- **Retained weight of the list.**  If the original weights sum to at least `c √k`, at most
`F₀` centres fail, at most `J'` remain, and `2 (F₀+1) ≤ c √k`, the rounded weights of the
remaining centres sum to at least `(c/2) √k`. -/
theorem list_weight_total [DecidableEq ι] (s Fl : Finset ι) (hFl : Fl ⊆ s) (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (F₀ J' M : ℕ) (hF : Fl.card ≤ F₀)
    (hT : (s \ Fl).card ≤ J') (hM : 2 * J' + 2 ≤ M) (c k : ℝ)
    (hsum : c * Real.sqrt k ≤ ∑ i ∈ s, w i) (hk : 2 * ((F₀ : ℝ) + 1) ≤ c * Real.sqrt k) :
    c / 2 * Real.sqrt k ≤ ∑ i ∈ s \ Fl, (⌊(M : ℝ) * w i⌋₊ : ℝ) / M := by
  have h1 := retained_weight s Fl hFl w hw1 F₀ hF c k hsum
  have h2 := rounded_weight (s \ Fl) w hw0 J' M hT hM
  linarith

/-- Dropping the zero rounded weights does not change the sum. -/
theorem sum_filter_pos (T : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ T.filter (fun i => 0 < a i), a i = ∑ i ∈ T, a i := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : 0 < a i
  · simp [h]
  · have : a i = 0 := le_antisymm (not_lt.1 h) (ha i)
    simp [h, this]

end Weights

section Geometry

variable {X : Type*} [PseudoMetricSpace X]

/-- If every point of `F` is at distance `≥ 16 ℓ` from `z̄`, `z` is within `δ` of `z̄`, and
`ρ + δ ≤ 16 ℓ`, then the ball of radius `ρ` about the rounded point `z` misses `F`. -/
theorem forbidden_ball_misses (F : Set X) (zbar z : X) (ℓ δ ρ : ℝ)
    (hF : ∀ x ∈ F, 16 * ℓ ≤ dist zbar x) (hz : dist z zbar ≤ δ) (hρ : ρ + δ ≤ 16 * ℓ) :
    Metric.ball z ρ ∩ F = ∅ := by
  rw [Set.eq_empty_iff_forall_not_mem]
  rintro x ⟨hx, hxF⟩
  rw [Metric.mem_ball] at hx
  have h1 := hF x hxF
  have h2 : dist zbar x ≤ dist zbar z + dist z x := dist_triangle _ _ _
  rw [dist_comm zbar z] at h2
  rw [dist_comm z x] at h2
  linarith

/-- Construct the rounded retained list from a fixed collection of
candidate points. The point code is interpreted on the sphere of its
centre, and the integer weight code lies between zero and M. -/
theorem construct_rounded_list {ι Pt : Type*} [DecidableEq ι] (F : Set X)
    (s failed : Finset ι) (subset : failed ⊆ s) (centre orig : ι → X) (point : ι → Pt → X)
    (w : ι → ℝ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, w i ≤ 1)
    (F₀ Jp M : ℕ) (failedCard : failed.card ≤ F₀) (size : (s \ failed).card ≤ Jp)
    (denom : 2*Jp+2 ≤ M) (ℓ c k : ℝ)
    (total : c*Real.sqrt k ≤ ∑ i ∈ s, w i) (large : 2*((F₀:ℝ)+1) ≤ c*Real.sqrt k)
    (outside : ∀ i ∈ s, ∀ x ∈ F, 16*ℓ ≤ dist (orig i) x)
    (cover : ∀ i ∈ s, ∃ p, dist (point i p) (orig i) ≤ (1/ℓ^2)/2 ∧
      dist (point i p) (centre i) = 16*ℓ) :
    ∃ T : Finset ι, T ⊆ s \ failed ∧ T.card ≤ Jp ∧
      ∃ (snap : T → Pt) (code : T → Fin (M+1)),
        (∀ i : T, dist (point i (snap i)) (centre i) = 16*ℓ ∧
          Metric.ball (point i (snap i)) (16*ℓ-1/ℓ^2) ∩ F = ∅ ∧
          1/(M:ℝ) ≤ ((code i).val:ℝ)/M ∧ ((code i).val:ℝ)/M ≤ w i) ∧
        c/2*Real.sqrt k ≤ ∑ i : T, ((code i).val:ℝ)/M := by
  classical
  let a (i : ι) := (⌊(M : ℝ)*w i⌋₊ : ℝ)/M
  let T := (s \ failed).filter (fun i => 0 < a i)
  have hM : 0 < M := by omega
  have a0 (i : ι) : 0 ≤ a i := by dsimp [a]; positivity
  have sub : T ⊆ s \ failed := Finset.filter_subset _ _
  have members (i : T) : (i:ι) ∈ s := (Finset.mem_sdiff.mp (sub i.property)).1
  have each (i : T) := cover i (members i)
  choose snap close sphere using each
  have cap (i : T) : ⌊(M : ℝ)*w i⌋₊ ≤ M := by
    have lo : (⌊(M : ℝ)*w i⌋₊:ℝ) ≤ (M:ℝ)*w i :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (w0 i))
    have hi : (M:ℝ)*w i ≤ M := by
      simpa using mul_le_mul_of_nonneg_left (w1 i) (Nat.cast_nonneg M : (0:ℝ) ≤ M)
    exact_mod_cast lo.trans hi
  let code (i : T) : Fin (M+1) := ⟨_,Nat.lt_succ_of_le (cap i)⟩
  refine ⟨T,sub,(Finset.card_le_card sub).trans size,snap,code,?_,?_⟩
  · intro i
    have safe := forbidden_ball_misses F (orig i) (point i (snap i)) ℓ ((1/ℓ^2)/2) (16*ℓ-1/ℓ^2)
      (outside i (members i)) (close i) (by linarith only [one_div_nonneg.mpr (sq_nonneg ℓ)])
    exact ⟨sphere i,safe,positive_weight_ge M hM _ (Finset.mem_filter.mp i.property).2,
      (round_down_ge M hM _ (w0 i)).2⟩
  · change _ ≤ ∑ i : T, a i
    rw [Finset.sum_coe_sort,show (∑ i ∈ T, a i) = ∑ i ∈ s \ failed, a i from
      sum_filter_pos (s \ failed) a a0]
    exact list_weight_total s failed subset w w0 w1 F₀ Jp M failedCard size denom c k total large

end Geometry

section Catalogue

/-- A list: scale/annulus datum, the net `𝓗` (≤ `J_*` cells), and at most `J'` terms, each a
retained centre, a rounded point and a weight `m/M`, `m ≤ M`. -/
abbrev ListCode (S Cell Pt : Type*) (Jstar Jp M : ℕ) : Type _ :=
  S × (Fin Jstar → Option Cell) × (Fin Jp → Option (Cell × Pt × Fin (M + 1)))

variable {S Cell Pt : Type*} [Fintype S] [Fintype Cell] [Fintype Pt]

theorem card_listCode (Jstar Jp M : ℕ) :
    Fintype.card (ListCode S Cell Pt Jstar Jp M) =
      Fintype.card S * (Fintype.card Cell + 1) ^ Jstar *
        (Fintype.card Cell * Fintype.card Pt * (M + 1) + 1) ^ Jp := by
  classical
  simp [ListCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
    mul_assoc]

/-- Catalogue size with the constants in the packing bounds. The
constant product is absorbed by taking the parent scale sufficiently large. -/
theorem catalogue_card_le (d Jstar Jp M : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (CS CC CP : ℝ) (hCS : 0 ≤ CS) (hCC : 0 ≤ CC)
    (hS : (Fintype.card S : ℝ) ≤ CS*R) (hC : (Fintype.card Cell : ℝ) ≤ CC*R^d)
    (hP : (Fintype.card Pt : ℝ) ≤ CP*R^(3*d))
    (hconst : CS*(CC+1)^Jstar*(CC*CP*((M:ℝ)+1)+1)^Jp ≤ R) :
    (Fintype.card (ListCode S Cell Pt Jstar Jp M) : ℝ) ≤ R ^ (d * Jstar + 4 * d * Jp + 2) := by
  classical
  rw [card_listCode]
  push_cast
  have hRd : 1 ≤ R ^ d := one_le_pow₀ hR
  have hR4 : 1 ≤ R ^ (4 * d) := one_le_pow₀ hR
  have hC0 : (0 : ℝ) ≤ Fintype.card Cell := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ Fintype.card Pt := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
  have h1 : (Fintype.card Cell : ℝ)+1 ≤ (CC+1)*R^d := by nlinarith only [hC,hRd]
  have h2 : (Fintype.card Cell : ℝ)*Fintype.card Pt ≤ (CC*CP)*R^(4*d) := by
    calc (Fintype.card Cell : ℝ)*Fintype.card Pt ≤ (CC*R^d)*(CP*R^(3*d)) :=
          mul_le_mul hC hP hP0 (by positivity)
      _ = (CC*CP)*R^(4*d) := by rw [show 4*d = d+3*d by omega,pow_add]; ring
  have h3 : (Fintype.card Cell : ℝ)*Fintype.card Pt*((M:ℝ)+1)+1 ≤
      (CC*CP*((M:ℝ)+1)+1)*R^(4*d) := by
    have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ M + 1 by linarith)
    nlinarith
  have h4 : ((Fintype.card Cell : ℝ)+1)^Jstar ≤ ((CC+1)*R^d)^Jstar :=
    pow_le_pow_left₀ (by positivity) h1 _
  have h5 : ((Fintype.card Cell : ℝ)*Fintype.card Pt*((M:ℝ)+1)+1)^Jp ≤
      ((CC*CP*((M:ℝ)+1)+1)*R^(4*d))^Jp := pow_le_pow_left₀ (by positivity) h3 _
  calc (Fintype.card S : ℝ) * ((Fintype.card Cell : ℝ) + 1) ^ Jstar *
        ((Fintype.card Cell : ℝ) * Fintype.card Pt * (M + 1) + 1) ^ Jp
      ≤ (CS*R) * ((CC+1)*R^d)^Jstar * ((CC*CP*((M:ℝ)+1)+1)*R^(4*d))^Jp := by
        gcongr
    _ = R * (CS*(CC+1)^Jstar*(CC*CP*((M:ℝ)+1)+1)^Jp) * R^(d*Jstar) * R^(4*d*Jp) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ R * R * R ^ (d * Jstar) * R ^ (4 * d * Jp) := by gcongr
    _ = R ^ (d * Jstar + 4 * d * Jp + 2) := by
        rw [pow_add, pow_add]; ring

end Catalogue

section Union

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Union bound for a list selected from the observed flags.**  If every list `ℓ` of a finite
catalogue has a bad event of measure `≤ p`, then the event that the *selected* list is bad has
measure `≤ |catalogue| · p`.  The selector `sel` is arbitrary (no measurability). -/
theorem union_bound_selected {Lc : Type*} [Fintype Lc] (μ : Measure Ω) (bad : Lc → Set Ω)
    (p : ENNReal) (hp : ∀ l, μ (bad l) ≤ p) (sel : Ω → Lc) :
    μ {ω | ω ∈ bad (sel ω)} ≤ (Fintype.card Lc : ENNReal) * p := by
  have hsub : {ω | ω ∈ bad (sel ω)} ⊆ ⋃ l, bad l := by
    intro ω hω
    exact Set.mem_iUnion.2 ⟨sel ω, hω⟩
  calc μ {ω | ω ∈ bad (sel ω)} ≤ μ (⋃ l, bad l) := measure_mono hsub
    _ ≤ ∑ l, μ (bad l) := measure_iUnion_fintype_le μ bad
    _ ≤ ∑ _l : Lc, p := Finset.sum_le_sum (fun l _ => hp l)
    _ = (Fintype.card Lc : ENNReal) * p := by simp

end Union

#print axioms ORRW.DeterministicTrialLists.list_weight_total
#print axioms ORRW.DeterministicTrialLists.forbidden_ball_misses
#print axioms ORRW.DeterministicTrialLists.construct_rounded_list
#print axioms ORRW.DeterministicTrialLists.card_listCode
#print axioms ORRW.DeterministicTrialLists.catalogue_card_le
#print axioms ORRW.DeterministicTrialLists.union_bound_selected

end ORRW.DeterministicTrialLists
