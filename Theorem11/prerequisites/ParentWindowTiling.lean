import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Recovering the parent fraction of relaxed ticks by tiling

This formalizes the parent-window count in `ORRW.tex`, lines 964–969 at commit 804e6b7.

The file is self-contained (imports only mathlib) and is purely combinatorial plus real
arithmetic: no probability is used.  The probabilistic inputs are hypotheses about one fixed
realisation of the path:

* `cell : ℕ → ι` is the cell visited at each tick;
* `hV`: in the `H`-window every cell is visited at most `V` times (the per-cell visit bound,
  `V = h_R^0.6` in the manuscript);
* `Ex : Finset ι` is ANY finite set of exceptional cells with `|Ex| ≤ n`; it may depend on the
  path, because the counting lemma quantifies over all such sets (`hEx`);
* `hguar`: every `h_r`-window that starts in the `H`-window, ends inside it and starts outside
  `Ex` has at least `p_r h_r` relaxed ticks.

Proved here:
* `bad_blocks_le`: the number of blocks whose starting cell lies in `Ex` is `≤ n V`;
* `relaxed_count_ge`: relaxed ticks `≥ p_r h_r ·` (number of eligible blocks);
* `discarded_le`: `H ≤ h_r · #eligible + h_r (1 + n V)`;
* `parent_fraction_recovery`: if `p_r - p_R ≥ 1/L` and `h_r (1 + n V) ≤ H / L`, the window
  has at least `p_R H` relaxed ticks;
* `scale_arith`: with `η = 1/(1000 d²)`, `r = ⌈R^η⌉`, `h_r = ⌈r^0.04⌉`, `h_R = ⌈R^0.04⌉`, and any
  constants `C, k₁ ≥ 0`, there is `R₀` with
  `h_r (1 + C k₁ (r^d+1)^d h_R^0.6) ≤ h_R / log R` for `R ≥ R₀`
  (exponent `0.04η + d²η + 0.024 ≤ 0.02504 < 0.04`);
* `tiling_recovery`: the combination of the above;
* `manuscript_tiling_recovery`: the same result with the explicit relaxed fractions at
  `r_R` and `R`.
-/

open Finset

namespace ORRW.ParentWindowTiling

section Counting

variable {ι : Type*} [DecidableEq ι]

/-- Blocks whose starting cell lies in `Ex` are at most `n V` in number, for every finite
`Ex` with `|Ex| ≤ n`, because distinct blocks start at distinct ticks of the window. -/
theorem bad_blocks_le (cell : ℕ → ι) (Ex : Finset ι) (s hr q H : ℕ) (hr0 : 0 < hr)
    (hqH : q * hr ≤ H) (V n : ℝ) (hV0 : 0 ≤ V) (hEx : (Ex.card : ℝ) ≤ n)
    (hV : ∀ c, (((Ico s (s + H)).filter (fun j => cell j = c)).card : ℝ) ≤ V) :
    ((((range q).filter (fun i => cell (s + i * hr) ∈ Ex)).card : ℕ) : ℝ) ≤ n * V := by
  have h1 : ((range q).filter (fun i => cell (s + i * hr) ∈ Ex)).card ≤
      ((Ico s (s + H)).filter (fun j => cell j ∈ Ex)).card := by
    apply Finset.card_le_card_of_injOn (fun i => s + i * hr)
    · intro i hi
      have hi' : i ∈ (range q).filter (fun i => cell (s + i * hr) ∈ Ex) := by simpa using hi
      rw [mem_filter, mem_range] at hi'
      have hm : (i + 1) * hr ≤ q * hr := Nat.mul_le_mul_right hr hi'.1
      have : s + i * hr ∈ (Ico s (s + H)).filter (fun j => cell j ∈ Ex) := by
        rw [mem_filter, mem_Ico]
        refine ⟨⟨Nat.le_add_right _ _, ?_⟩, hi'.2⟩
        nlinarith [hm, hqH]
      simpa using this
    · intro i _ j _ h
      have h' : s + i * hr = s + j * hr := h
      exact Nat.eq_of_mul_eq_mul_right hr0 (Nat.add_left_cancel h')
  have h2 : (Ico s (s + H)).filter (fun j => cell j ∈ Ex) ⊆
      Ex.biUnion (fun c => (Ico s (s + H)).filter (fun j => cell j = c)) := by
    intro j hj
    rw [mem_filter] at hj
    rw [mem_biUnion]
    exact ⟨cell j, hj.2, mem_filter.2 ⟨hj.1, rfl⟩⟩
  have h3 := (card_le_card h2).trans card_biUnion_le
  have h4 : ((((range q).filter (fun i => cell (s + i * hr) ∈ Ex)).card : ℕ) : ℝ) ≤
      ∑ c ∈ Ex, (((Ico s (s + H)).filter (fun j => cell j = c)).card : ℝ) := by
    have := h1.trans h3
    exact_mod_cast this
  have h5 : ∑ c ∈ Ex, (((Ico s (s + H)).filter (fun j => cell j = c)).card : ℝ) ≤
      (Ex.card : ℝ) * V := by
    calc _ ≤ ∑ _c ∈ Ex, V := Finset.sum_le_sum (fun c _ => hV c)
      _ = (Ex.card : ℝ) * V := by rw [Finset.sum_const, nsmul_eq_mul]
  exact h4.trans (h5.trans (mul_le_mul_of_nonneg_right hEx hV0))

/-- Relaxed ticks of the whole window dominate `p h_r` times the number of eligible blocks. -/
theorem relaxed_count_ge (cell : ℕ → ι) (rel : ℕ → Prop) [DecidablePred rel] (Ex : Finset ι)
    (s hr q H : ℕ) (hqH : q * hr ≤ H) (p : ℝ)
    (hguar : ∀ t, s ≤ t → t + hr ≤ s + H → cell t ∉ Ex →
      p * hr ≤ (((Ico t (t + hr)).filter rel).card : ℝ)) :
    p * hr * ((((range q).filter (fun i => cell (s + i * hr) ∉ Ex)).card : ℕ) : ℝ) ≤
      (((Ico s (s + H)).filter rel).card : ℝ) := by
  set I := (range q).filter (fun i => cell (s + i * hr) ∉ Ex) with hI
  set blocks : ℕ → Finset ℕ := fun i => (Ico (s + i * hr) (s + i * hr + hr)).filter rel
    with hblocks
  have hdisj : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [hblocks, mem_filter, mem_Ico] at hx hy
    rcases lt_or_gt_of_ne hij with h | h
    · have := Nat.mul_le_mul_right hr h
      nlinarith [hx.1, hx.2, hy.1, hy.2, this]
    · have := Nat.mul_le_mul_right hr h
      nlinarith [hx.1, hx.2, hy.1, hy.2, this]
  have hsub : I.biUnion blocks ⊆ (Ico s (s + H)).filter rel := by
    intro x hx
    rw [mem_biUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    rw [hI, mem_filter, mem_range] at hi
    have hm : (i + 1) * hr ≤ q * hr := Nat.mul_le_mul_right hr hi.1
    simp only [hblocks, mem_filter, mem_Ico] at hx
    rw [mem_filter, mem_Ico]
    refine ⟨⟨?_, ?_⟩, hx.2⟩
    · nlinarith [hx.1.1]
    · nlinarith [hx.1.2, hm, hqH]
  have hcard : (I.biUnion blocks).card = ∑ i ∈ I, (blocks i).card :=
    Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)
  have hle : p * hr * (I.card : ℝ) ≤ ((I.biUnion blocks).card : ℝ) := by
    rw [hcard]
    push_cast
    calc p * hr * (I.card : ℝ) = ∑ _i ∈ I, p * hr := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ I, ((blocks i).card : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [hI, mem_filter, mem_range] at hi
          have hm : (i + 1) * hr ≤ q * hr := Nat.mul_le_mul_right hr hi.1
          exact hguar (s + i * hr) (Nat.le_add_right _ _) (by nlinarith [hm, hqH]) hi.2
  exact hle.trans (by exact_mod_cast card_le_card hsub)

/-- The discarded length is at most `h_r (1 + n V)`: the incomplete final piece costs less than
`h_r`, each bad block costs `h_r`, and there are at most `n V` bad blocks.  Holds for every
exceptional set `Ex` with `|Ex| ≤ n`, so `Ex` may be chosen after observing the path. -/
theorem discarded_le (cell : ℕ → ι) (Ex : Finset ι) (s hr H : ℕ) (hr0 : 0 < hr) (V n : ℝ)
    (hV0 : 0 ≤ V) (hEx : (Ex.card : ℝ) ≤ n)
    (hV : ∀ c, (((Ico s (s + H)).filter (fun j => cell j = c)).card : ℝ) ≤ V) :
    (H : ℝ) ≤ (hr : ℝ) * ((((range (H / hr)).filter
        (fun i => cell (s + i * hr) ∉ Ex)).card : ℕ) : ℝ) + (hr : ℝ) * (1 + n * V) := by
  set q := H / hr with hq
  have hqH : q * hr ≤ H := Nat.div_mul_le_self H hr
  have hmod : hr * q + H % hr = H := Nat.div_add_mod H hr
  have hlt : H % hr < hr := Nat.mod_lt H hr0
  have hsplit : (((range q).filter (fun i => cell (s + i * hr) ∈ Ex)).card +
      ((range q).filter (fun i => cell (s + i * hr) ∉ Ex)).card) = q := by
    have := Finset.filter_card_add_filter_neg_card_eq_card
      (s := range q) (fun i => cell (s + i * hr) ∈ Ex)
    simpa [card_range] using this
  have hbad := bad_blocks_le cell Ex s hr q H hr0 hqH V n hV0 hEx hV
  have hH : (H : ℝ) ≤ (hr : ℝ) * (q : ℝ) + hr := by
    have h1 : (H : ℝ) = (hr : ℝ) * q + ((H % hr : ℕ) : ℝ) := by exact_mod_cast hmod.symm
    have h2 : ((H % hr : ℕ) : ℝ) ≤ hr := by exact_mod_cast hlt.le
    linarith
  have hqR : (q : ℝ) = ((((range q).filter (fun i => cell (s + i * hr) ∈ Ex)).card : ℕ) : ℝ) +
      ((((range q).filter (fun i => cell (s + i * hr) ∉ Ex)).card : ℕ) : ℝ) := by
    exact_mod_cast hsplit.symm
  have hrr : (0 : ℝ) ≤ hr := Nat.cast_nonneg _
  rw [hqR] at hH
  nlinarith [mul_le_mul_of_nonneg_left hbad hrr]

end Counting

section Recovery

variable {ι : Type*} [DecidableEq ι]

/-- **Recovery of the fraction `p_R`.**  If `p_r - p_R ≥ 1/L` and the discarded length is at most
`H / L`, then the `H`-window has at least `p_R H` relaxed ticks. -/
theorem parent_fraction_recovery (cell : ℕ → ι) (rel : ℕ → Prop) [DecidablePred rel]
    (Ex : Finset ι) (s hr H : ℕ) (hr0 : 0 < hr) (pr pR L V n : ℝ)
    (hp0 : 0 ≤ pr) (hp1 : pr ≤ 1) (hgap : pR + 1 / L ≤ pr)
    (hV0 : 0 ≤ V) (hEx : (Ex.card : ℝ) ≤ n)
    (hV : ∀ c, (((Ico s (s + H)).filter (fun j => cell j = c)).card : ℝ) ≤ V)
    (hguar : ∀ t, s ≤ t → t + hr ≤ s + H → cell t ∉ Ex →
      pr * hr ≤ (((Ico t (t + hr)).filter rel).card : ℝ))
    (hsmall : (hr : ℝ) * (1 + n * V) ≤ (H : ℝ) / L) :
    pR * (H : ℝ) ≤ (((Ico s (s + H)).filter rel).card : ℝ) := by
  have hqH : (H / hr) * hr ≤ H := Nat.div_mul_le_self H hr
  have hn : 0 ≤ n := le_trans (Nat.cast_nonneg _) hEx
  have hdisc := discarded_le cell Ex s hr H hr0 V n hV0 hEx hV
  have hrel := relaxed_count_ge cell rel Ex s hr (H / hr) H hqH pr hguar
  set I : ℝ := ((((range (H / hr)).filter (fun i => cell (s + i * hr) ∉ Ex)).card : ℕ) : ℝ)
    with hI
  have hrr : (0 : ℝ) ≤ hr := Nat.cast_nonneg _
  have hD0 : 0 ≤ (hr : ℝ) * (1 + n * V) := by positivity
  have hHnn : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h1 : (H : ℝ) - (hr : ℝ) * (1 + n * V) ≤ (hr : ℝ) * I := by linarith
  have h2 : pr * ((H : ℝ) - (hr : ℝ) * (1 + n * V)) ≤ pr * ((hr : ℝ) * I) :=
    mul_le_mul_of_nonneg_left h1 hp0
  have h3 : pr * ((hr : ℝ) * (1 + n * V)) ≤ (hr : ℝ) * (1 + n * V) := by
    nlinarith [mul_le_mul_of_nonneg_right hp1 hD0]
  have h4 : (pR + 1 / L) * (H : ℝ) ≤ pr * (H : ℝ) := mul_le_mul_of_nonneg_right hgap hHnn
  have h5 : (H : ℝ) / L = (H : ℝ) * (1 / L) := by ring
  have h6 : pr * (hr : ℝ) * I = pr * ((hr : ℝ) * I) := by ring
  nlinarith [h2, h3, h4, h5, h6, hrel, hsmall]

end Recovery

section Scales

/-- `η = 1 / (1000 d²)`. -/
noncomputable def eta (d : ℕ) : ℝ := 1 / (1000 * (d : ℝ) ^ 2)

/-- `r_b = ⌈b^η⌉`. -/
noncomputable def rScale (d : ℕ) (b : ℝ) : ℕ := ⌈b ^ eta d⌉₊

/-- `h_b = ⌈b^{0.04}⌉`. -/
noncomputable def hScale (b : ℝ) : ℕ := ⌈b ^ (0.04 : ℝ)⌉₊

theorem ceil_le_two {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  linarith

theorem ceil_rpow_le {R e : ℝ} (hR : 1 ≤ R) (he : 0 ≤ e) : (⌈R ^ e⌉₊ : ℝ) ≤ 2 * R ^ e :=
  ceil_le_two (Real.one_le_rpow hR he)

theorem eta_pos {d : ℕ} (hd : 1 ≤ d) : 0 < eta d := by
  unfold eta
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  positivity

theorem eta_le {d : ℕ} (hd : 1 ≤ d) : eta d ≤ 1 / 1000 := by
  unfold eta
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ h1
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem eta_mul_sq {d : ℕ} (hd : 1 ≤ d) : eta d * (d : ℝ) * d = 1 / 1000 := by
  unfold eta
  have : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  field_simp
  ring

/-- `r_R ≤ 2 R^η` for `R ≥ 1`. -/
theorem rScale_le {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) :
    (rScale d R : ℝ) ≤ 2 * R ^ eta d :=
  ceil_rpow_le hR (eta_pos hd).le

theorem one_le_rScale {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) : (1 : ℝ) ≤ rScale d R := by
  have h1 := Nat.le_ceil (R ^ eta d)
  have h2 := Real.one_le_rpow hR (eta_pos hd).le
  unfold rScale
  linarith

/-- `h_{r_R} ≤ 4 R^{0.04 η}`. -/
theorem hScale_r_le {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) :
    (hScale (rScale d R : ℝ) : ℝ) ≤ 4 * R ^ (eta d * 0.04) := by
  have hr1 := one_le_rScale hd hR
  have hR0 : 0 ≤ R := by linarith
  have h1 : (hScale (rScale d R : ℝ) : ℝ) ≤ 2 * (rScale d R : ℝ) ^ (0.04 : ℝ) :=
    ceil_rpow_le hr1 (by norm_num)
  have h2 : (rScale d R : ℝ) ^ (0.04 : ℝ) ≤ (2 * R ^ eta d) ^ (0.04 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (rScale_le hd hR) (by norm_num)
  have h3 : (2 * R ^ eta d) ^ (0.04 : ℝ) = (2 : ℝ) ^ (0.04 : ℝ) * R ^ (eta d * 0.04) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hR0 _), ← Real.rpow_mul hR0]
  have h4 : (2 : ℝ) ^ (0.04 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (0.04 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hp : 0 ≤ R ^ (eta d * 0.04) := Real.rpow_nonneg hR0 _
  rw [h3] at h2
  nlinarith [mul_le_mul_of_nonneg_right h4 hp]

/-- `(r_R^d + 1)^d ≤ (2^{d+1})^d R^{η d d}`. -/
theorem cellCount_le {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 1 ≤ R) :
    ((rScale d R : ℝ) ^ d + 1) ^ d ≤ ((2 : ℝ) ^ (d + 1)) ^ d * R ^ (eta d * d * d) := by
  have hR0 : 0 ≤ R := by linarith
  have hr1 := one_le_rScale hd hR
  have hp1 : (1 : ℝ) ≤ (rScale d R : ℝ) ^ d := one_le_pow₀ hr1
  have h1 : (rScale d R : ℝ) ^ d ≤ (2 * R ^ eta d) ^ d :=
    pow_le_pow_left₀ (by linarith) (rScale_le hd hR) d
  have h2 : (2 * R ^ eta d) ^ d = 2 ^ d * R ^ (eta d * d) := by
    rw [mul_pow, ← Real.rpow_natCast (R ^ eta d) d, ← Real.rpow_mul hR0]
  have h3 : (rScale d R : ℝ) ^ d + 1 ≤ 2 ^ (d + 1) * R ^ (eta d * d) := by
    have : (0 : ℝ) ≤ R ^ (eta d * d) := Real.rpow_nonneg hR0 _
    rw [h2] at h1
    have h4 : (1 : ℝ) ≤ 2 ^ d * R ^ (eta d * d) :=
      hp1.trans h1
    calc (rScale d R : ℝ) ^ d + 1 ≤ 2 * (2 ^ d * R ^ (eta d * d)) := by linarith
      _ = 2 ^ (d + 1) * R ^ (eta d * d) := by ring
  calc ((rScale d R : ℝ) ^ d + 1) ^ d ≤ (2 ^ (d + 1) * R ^ (eta d * d)) ^ d :=
        pow_le_pow_left₀ (by positivity) h3 d
    _ = ((2 : ℝ) ^ (d + 1)) ^ d * R ^ (eta d * d * d) := by
        rw [mul_pow, ← Real.rpow_natCast (R ^ (eta d * d)) d, ← Real.rpow_mul hR0]

/-- `R^{0.04} ≤ h_R ≤ 2 R^{0.04}` and `h_R^{0.6} ≤ 2 R^{0.024}`. -/
theorem hScale_ge (R : ℝ) : R ^ (0.04 : ℝ) ≤ (hScale R : ℝ) := Nat.le_ceil _

theorem hScale_rpow_le {R : ℝ} (hR : 1 ≤ R) :
    (hScale R : ℝ) ^ (0.6 : ℝ) ≤ 2 * R ^ (0.024 : ℝ) := by
  have hR0 : 0 ≤ R := by linarith
  have h1 : (hScale R : ℝ) ≤ 2 * R ^ (0.04 : ℝ) := ceil_rpow_le hR (by norm_num)
  have h2 : (hScale R : ℝ) ^ (0.6 : ℝ) ≤ (2 * R ^ (0.04 : ℝ)) ^ (0.6 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by norm_num)
  have h3 : (2 * R ^ (0.04 : ℝ)) ^ (0.6 : ℝ) = (2 : ℝ) ^ (0.6 : ℝ) * R ^ (0.024 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hR0 _), ← Real.rpow_mul hR0]
    norm_num
  have h4 : (2 : ℝ) ^ (0.6 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (0.6 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hp : 0 ≤ R ^ (0.024 : ℝ) := Real.rpow_nonneg hR0 _
  rw [h3] at h2
  nlinarith [mul_le_mul_of_nonneg_right h4 hp]

/-- **Scale arithmetic.**  For fixed `d ≥ 1` and constants `C, k₁ ≥ 0` there is `R₀` such that for
`R ≥ R₀` the discarded length `h_r (1 + C k₁ (r^d+1)^d h_R^{0.6})` is at most `h_R / log R`.
The exponent is `0.04 η + d² η + 0.024 ≤ 0.026 < 0.04`, with `d² η = 1/1000`. -/
theorem scale_arith {d : ℕ} (hd : 1 ≤ d) (C k1 : ℝ) (hC : 0 ≤ C) (hk : 0 ≤ k1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (hScale (rScale d R : ℝ) : ℝ) *
          (1 + (C * k1 * ((rScale d R : ℝ) ^ d + 1) ^ d) * (hScale R : ℝ) ^ (0.6 : ℝ)) ≤
        (hScale R : ℝ) / Real.log R := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((2 : ℝ) ^ (d + 1)) ^ d := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * (1 + 2 * C * k1 * P) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨max 2 ((K / 0.007) ^ (1 / (0.007 : ℝ))), le_max_left _ _, ?_⟩
  intro R hRR
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hRR
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hRpow : K / 0.007 ≤ R ^ (0.007 : ℝ) := by
    have h1 : (K / 0.007) ^ (1 / (0.007 : ℝ)) ≤ R := (le_max_right _ _).trans hRR
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 0.007 by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h2
    have e : (1 / (0.007 : ℝ)) * 0.007 = 1 := by norm_num
    rw [e, Real.rpow_one] at h2
    exact h2
  have hA := hScale_r_le hd hR1
  have hN := cellCount_le hd hR1
  have hW := hScale_rpow_le hR1
  rw [eta_mul_sq hd, ← hP] at hN
  have hRa : R ^ (1 / 1000 : ℝ) * R ^ (0.024 : ℝ) = R ^ (0.025 : ℝ) := by
    rw [← Real.rpow_add hR0]; norm_num
  have hCk : 0 ≤ C * k1 := mul_nonneg hC hk
  have hWn : 0 ≤ (hScale R : ℝ) ^ (0.6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hin : 1 + (C * k1 * ((rScale d R : ℝ) ^ d + 1) ^ d) * (hScale R : ℝ) ^ (0.6 : ℝ) ≤
      (1 + 2 * C * k1 * P) * R ^ (0.025 : ℝ) := by
    have h1 : C * k1 * ((rScale d R : ℝ) ^ d + 1) ^ d ≤ C * k1 * (P * R ^ (1 / 1000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hN hCk
    have h2 : (C * k1 * ((rScale d R : ℝ) ^ d + 1) ^ d) * (hScale R : ℝ) ^ (0.6 : ℝ) ≤
        (C * k1 * (P * R ^ (1 / 1000 : ℝ))) * (2 * R ^ (0.024 : ℝ)) :=
      mul_le_mul h1 hW hWn (by positivity)
    have h3 : (C * k1 * (P * R ^ (1 / 1000 : ℝ))) * (2 * R ^ (0.024 : ℝ)) =
        2 * C * k1 * P * R ^ (0.025 : ℝ) := by
      rw [← hRa]; ring
    have h4 : 1 ≤ R ^ (0.025 : ℝ) := Real.one_le_rpow hR1 (by norm_num)
    have h5 : 0 ≤ 2 * C * k1 * P := by positivity
    nlinarith [h2, h3, h4, h5]
  have hD : (hScale (rScale d R : ℝ) : ℝ) *
      (1 + (C * k1 * ((rScale d R : ℝ) ^ d + 1) ^ d) * (hScale R : ℝ) ^ (0.6 : ℝ)) ≤
        K * R ^ (0.026 : ℝ) := by
    have h1 : 4 * R ^ (eta d * 0.04) ≤ 4 * R ^ (0.001 : ℝ) := by
      have hη := eta_le hd
      have : R ^ (eta d * 0.04) ≤ R ^ (0.001 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hR1 (by nlinarith)
      linarith
    calc _ ≤ (4 * R ^ (0.001 : ℝ)) * ((1 + 2 * C * k1 * P) * R ^ (0.025 : ℝ)) :=
          mul_le_mul (hA.trans h1) hin (by positivity) (by positivity)
      _ = K * R ^ (0.026 : ℝ) := by
          rw [hK, show (0.026 : ℝ) = 0.001 + 0.025 by norm_num, Real.rpow_add hR0]; ring
  have hlog : 0 < Real.log R := Real.log_pos (by linarith)
  have hlogle : Real.log R ≤ R ^ (0.007 : ℝ) / 0.007 :=
    Real.log_le_rpow_div hR0.le (by norm_num)
  have hhR : R ^ (0.04 : ℝ) ≤ (hScale R : ℝ) := hScale_ge R
  have e3 : R ^ (0.007 : ℝ) * (R ^ (0.026 : ℝ) * R ^ (0.007 : ℝ)) = R ^ (0.04 : ℝ) := by
    rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]; norm_num
  rw [le_div_iff₀ hlog]
  calc _ ≤ (K * R ^ (0.026 : ℝ)) * Real.log R := mul_le_mul_of_nonneg_right hD hlog.le
    _ ≤ (K * R ^ (0.026 : ℝ)) * (R ^ (0.007 : ℝ) / 0.007) :=
        mul_le_mul_of_nonneg_left hlogle (by positivity)
    _ = (K / 0.007) * (R ^ (0.026 : ℝ) * R ^ (0.007 : ℝ)) := by ring
    _ ≤ R ^ (0.007 : ℝ) * (R ^ (0.026 : ℝ) * R ^ (0.007 : ℝ)) :=
        mul_le_mul_of_nonneg_right hRpow (by positivity)
    _ = R ^ (0.04 : ℝ) := e3
    _ ≤ (hScale R : ℝ) := hhR

theorem hScale_pos {x : ℝ} (hx : 0 < x) : 0 < hScale x :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos hx _)

/-- The relaxed fraction prescribed by the manuscript at each scale. -/
noncomputable def relaxedFraction (b : ℝ) : ℝ := 0.75 + 1 / Real.log b

theorem manuscript_fraction_bounds {d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    (hR : Real.exp (4 / eta d) ≤ R) :
    0 ≤ relaxedFraction (rScale d R : ℝ) ∧
      relaxedFraction (rScale d R : ℝ) ≤ 1 ∧
      relaxedFraction R + 1 / Real.log R ≤ relaxedFraction (rScale d R : ℝ) := by
  have ep := eta_pos hd
  have e4 : 0 < (4:ℝ)/eta d := div_pos (by norm_num) ep
  have R1 : 1 < R := (Real.one_lt_exp_iff.mpr e4).trans_le hR
  have logR : 0 < Real.log R := Real.log_pos R1
  have q := Real.log_le_log (Real.exp_pos (4/eta d)) hR
  rw [Real.log_exp] at q
  have big : 4 ≤ eta d * Real.log R := by
    linarith only [(div_le_iff₀ ep).mp q]
  have low : eta d * Real.log R ≤ Real.log (rScale d R : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans R1) _) (Nat.le_ceil (R ^ eta d))
    rw [Real.log_rpow (zero_lt_one.trans R1)] at h
    exact h
  have rlog : 0 < Real.log (rScale d R : ℝ) := by linarith
  have upper : Real.log (rScale d R : ℝ) ≤ (Real.log R)/2 := by
    have h := Real.log_le_log (zero_lt_one.trans_le (one_le_rScale hd R1.le))
      (rScale_le hd R1.le)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (zero_lt_one.trans R1) _).ne',
      Real.log_rpow (zero_lt_one.trans R1)] at h
    have log2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have small := mul_le_mul_of_nonneg_right (eta_le hd) logR.le
    linarith only [h,log2,small,big]
  have inv1 : 1 / Real.log (rScale d R : ℝ) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (big.trans low)
  have inv2 : 1 / (Real.log R/2) ≤ 1 / Real.log (rScale d R : ℝ) :=
    one_div_le_one_div_of_le rlog upper
  have eq : 1 / (Real.log R/2) = 1/Real.log R + 1/Real.log R := by
    rw [div_div_eq_mul_div]
    ring
  rw [eq] at inv2
  unfold relaxedFraction
  refine ⟨by positivity,by linarith only [inv1],by linarith only [inv2]⟩

end Scales

section Combined

/-- **Parent fraction from relaxed `h_r`-windows.**  For fixed `d, C, k₁` there is `R₀` such that
for all `R ≥ R₀`, every realisation satisfying the three inputs (per-cell visit bound
`h_R^{0.6}`; ANY exceptional cell set of size `≤ C k₁ (r^d+1)^d`; eligible `h_r`-windows have
`≥ p_r h_r` relaxed ticks) and `p_r - p_R ≥ 1/log R`, has at least `p_R h_R` relaxed ticks in
the `h_R`-window. -/
theorem tiling_recovery {ι : Type*} [DecidableEq ι] {d : ℕ} (hd : 1 ≤ d) (C k1 : ℝ)
    (hC : 0 ≤ C) (hk : 0 ≤ k1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ (cell : ℕ → ι) (rel : ℕ → Prop) [DecidablePred rel] (Ex : Finset ι) (s : ℕ)
        (pr pR : ℝ), 0 ≤ pr → pr ≤ 1 → pR + 1 / Real.log R ≤ pr →
        (Ex.card : ℝ) ≤ C * k1 * ((rScale d R : ℝ) ^ d + 1) ^ d →
        (∀ c, (((Ico s (s + hScale R)).filter (fun j => cell j = c)).card : ℝ) ≤
            (hScale R : ℝ) ^ (0.6 : ℝ)) →
        (∀ t, s ≤ t → t + hScale (rScale d R : ℝ) ≤ s + hScale R → cell t ∉ Ex →
            pr * (hScale (rScale d R : ℝ) : ℝ) ≤
              (((Ico t (t + hScale (rScale d R : ℝ))).filter rel).card : ℝ)) →
        pR * (hScale R : ℝ) ≤ (((Ico s (s + hScale R)).filter rel).card : ℝ) := by
  obtain ⟨R₀, h2, h⟩ := scale_arith hd C k1 hC hk
  refine ⟨R₀, h2, ?_⟩
  intro R hR cell rel inst Ex s pr pR hp0 hp1 hgap hEx hV hguar
  have hR1 : 1 ≤ R := by linarith
  have hr0 : 0 < hScale (rScale d R : ℝ) :=
    hScale_pos (lt_of_lt_of_le one_pos (one_le_rScale hd hR1))
  exact parent_fraction_recovery cell rel Ex s (hScale (rScale d R : ℝ)) (hScale R) hr0 pr pR
    (Real.log R) ((hScale R : ℝ) ^ (0.6 : ℝ)) (C * k1 * ((rScale d R : ℝ) ^ d + 1) ^ d)
    hp0 hp1 hgap (Real.rpow_nonneg (Nat.cast_nonneg _) _) hEx hV hguar (h R hR)

/-- The specified parent fraction follows for any path and any exceptional
set satisfying the per-cell count and eligible child-window estimates. -/
theorem manuscript_tiling_recovery {ι : Type*} [DecidableEq ι] {d : ℕ}
    (hd : 1 ≤ d) (C k1 : ℝ) (hC : 0 ≤ C) (hk : 0 ≤ k1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ (cell : ℕ → ι) (rel : ℕ → Prop) [DecidablePred rel] (Ex : Finset ι) (s : ℕ),
        (Ex.card : ℝ) ≤ C*k1*((rScale d R : ℝ)^d+1)^d →
        (∀ c, (((Ico s (s+hScale R)).filter (fun t => cell t = c)).card : ℝ) ≤
          (hScale R : ℝ)^(0.6:ℝ)) →
        (∀ t, s ≤ t → t+hScale (rScale d R : ℝ) ≤ s+hScale R → cell t ∉ Ex →
          relaxedFraction (rScale d R : ℝ) * hScale (rScale d R : ℝ) ≤
            (((Ico t (t+hScale (rScale d R : ℝ))).filter rel).card : ℝ)) →
        relaxedFraction R * hScale R ≤ (((Ico s (s+hScale R)).filter rel).card : ℝ) := by
  obtain ⟨R₀, h2, bound⟩ := tiling_recovery (ι := ι) hd C k1 hC hk
  refine ⟨max R₀ (Real.exp (4/eta d)),h2.trans (le_max_left _ _),?_⟩
  intro R large cell rel inst Ex s hEx hV hguar
  obtain ⟨p0,p1,gap⟩ := manuscript_fraction_bounds hd ((le_max_right _ _).trans large)
  exact bound R ((le_max_left _ _).trans large) cell rel Ex s _ _ p0 p1 gap hEx hV hguar

end Combined

#print axioms ORRW.ParentWindowTiling.bad_blocks_le
#print axioms ORRW.ParentWindowTiling.relaxed_count_ge
#print axioms ORRW.ParentWindowTiling.discarded_le
#print axioms ORRW.ParentWindowTiling.parent_fraction_recovery
#print axioms ORRW.ParentWindowTiling.scale_arith
#print axioms ORRW.ParentWindowTiling.tiling_recovery
#print axioms ORRW.ParentWindowTiling.manuscript_tiling_recovery

end ORRW.ParentWindowTiling
