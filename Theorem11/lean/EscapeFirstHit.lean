/-
  Task 73.  Brownian occupation, first-hit decomposition and hit mass for Lemma `flux`.

  Integrated locally with the Gaussian endpoint estimates and directed entrance.

  Manuscript (proof of Lemma `flux`): "`sup_x E_x ∫ 1_E(B_t) dt ≤ C|E|^{2/d}` ... From each endpoint the
  expected occupation of `E` ... is at least `c|E| R^{2-d}` ... Apply the strong Markov property at the first
  hit of `A` and the uniform upper bound on occupation to obtain the asserted mass."

  Everything is at the integer times, uniformly in the comparison Brownian motion (every covariance with
  spectrum in `[0.9, 1.1]`).

  * `split_sum_bound`: generic form of the checked `occupation_upper` for any sequence bounded by `1` and by
    the small-ball bound.
  * `split_sum_optimal`: the optimized upper bound in EVERY `d ≥ 4`:
    `Σ ≤ (1 + e^{1/2}) k^{2/d} ρ²/0.9 + 1` (cutoff `n₀ = ⌈k^{2/d} ρ²/0.9⌉`).
  * `gb`, `nearSet_le_gb`: the per-time occupation bound `min(1, k e^{1/2}(ρ²/(0.9 j))^{d/2})` (`1` at `j = 0`).
  * `firstIn`, `hitBy`, `firstIn_measurable`, `firstIn_disjoint`: the integer-time first hit of a measurable set.
  * `first_block`: the discrete strong Markov step at a first hit, from `indep_past_block` and the checked
    `block_upper`.
  * `first_hit_mass`: **integer-time first-hit decomposition**:
    `Σ_{n≤N} P(y + B_n ∈ E_ρ) ≤ (Σ_{j≤N} gb j) · P(y + B_k ∈ A for some k ≤ N)` whenever `E_ρ ⊆ A`.
  * `FreeEndpointLower`: the endpoint interface, discharged in GaussianHitMass.
  * `occupation_lower`, `occupation_lower_killed`: the occupation lower bound at one time for `k` disjoint balls,
    free and confined (the latter through the checked `killed_of_free`).
  * `hit_mass_lower`: the hit probability from a single start is at least
    `(#window) k c (ρ/√N)^d / (Σ_{j≤N} gb j)`; in `d = 4` with `ρ = l/3` and a window of length `≍ R²`,
    this is `≍ √k l²/R²`, the manuscript's `c k^{1-2/d} l^{d-2} R² / R^d` per unit of initial volume.
-/
import EscapeExport
import KilledScale

open MeasureTheory ProbabilityTheory Finset
open scoped Classical

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.PathMaximum ORRW.Theorem11.Occupation

/-! ## 1. Deterministic sums -/

section Sums

variable {d : ℕ}

/-- The split bound of `occupation_upper`, for any sequence bounded by `1` and by the small-ball bound. -/
theorem split_sum_bound (hd : 4 ≤ d) (k : ℝ) (hk : 0 ≤ k) {ρ : ℝ} (hρ : 0 < ρ) (f : ℕ → ℝ)
    (f0 : ∀ i, 0 ≤ f i) (f1 : ∀ i, f i ≤ 1)
    (fk : ∀ i, f i ≤ k * (Real.exp (1 / 2) * (ρ ^ 2 / (0.9 * ((i + 1 : ℕ) : ℝ))) ^ ((d : ℝ) / 2)))
    (n0 : ℕ) (hn0 : 1 ≤ n0) (N : ℕ) :
    ∑ i ∈ range N, f i ≤
      (n0 : ℝ) + k * Real.exp (1 / 2) *
        (ρ ^ 2 / (0.9 * (n0 : ℝ))) ^ ((d : ℝ) / 2 - 2) * ((ρ ^ 2 / 0.9) ^ 2 / n0) := by
  have hn0R : (0 : ℝ) < n0 := by exact_mod_cast hn0
  have q0 : 0 < ρ ^ 2 / 0.9 := by positivity
  have mono : ∑ i ∈ range N, f i ≤ ∑ i ∈ range (n0 + N), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => f0 i)
  rw [Finset.sum_range_add] at mono
  have head : ∑ i ∈ range n0, f i ≤ n0 := by
    have h := Finset.sum_le_card_nsmul (range n0) f 1 (fun i _ => f1 i)
    rw [Finset.card_range, nsmul_eq_mul, mul_one] at h
    exact h
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = k * Real.exp (1 / 2) *
      (ρ ^ 2 / (0.9 * (n0 : ℝ))) ^ ((d : ℝ) / 2 - 2) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have term : ∀ i, f (n0 + i) ≤ K * ((ρ ^ 2 / 0.9) ^ 2 * (1 / ((n0 : ℝ) + 1 + (i : ℝ)) ^ 2)) := by
    intro i
    have h1 := fk (n0 + i)
    have cast : ((n0 + i + 1 : ℕ) : ℝ) = (n0 : ℝ) + 1 + (i : ℝ) := by push_cast; ring
    rw [cast] at h1
    have hle : (n0 : ℝ) ≤ (n0 : ℝ) + 1 + (i : ℝ) := by
      have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
      linarith
    have h2 := rpow_split hd q0 hn0R hle
    have e1 : ρ ^ 2 / (0.9 * ((n0 : ℝ) + 1 + (i : ℝ))) = (ρ ^ 2 / 0.9) / ((n0 : ℝ) + 1 + (i : ℝ)) :=
      (div_div _ _ _).symm
    have e2 : ρ ^ 2 / (0.9 * (n0 : ℝ)) = (ρ ^ 2 / 0.9) / (n0 : ℝ) := (div_div _ _ _).symm
    have e3 : ((ρ ^ 2 / 0.9) / ((n0 : ℝ) + 1 + (i : ℝ))) ^ 2 =
        (ρ ^ 2 / 0.9) ^ 2 * (1 / ((n0 : ℝ) + 1 + (i : ℝ)) ^ 2) := by
      rw [div_pow]; ring
    rw [e1] at h1
    rw [hK, e2]
    rw [e3] at h2
    have hc0 : 0 ≤ k * Real.exp (1 / 2) := by positivity
    calc f (n0 + i)
        ≤ k * (Real.exp (1 / 2) *
            ((ρ ^ 2 / 0.9) / ((n0 : ℝ) + 1 + (i : ℝ))) ^ ((d : ℝ) / 2)) := h1
      _ = k * Real.exp (1 / 2) *
            ((ρ ^ 2 / 0.9) / ((n0 : ℝ) + 1 + (i : ℝ))) ^ ((d : ℝ) / 2) := by ring
      _ ≤ k * Real.exp (1 / 2) * (((ρ ^ 2 / 0.9) / (n0 : ℝ)) ^ ((d : ℝ) / 2 - 2) *
            ((ρ ^ 2 / 0.9) ^ 2 * (1 / ((n0 : ℝ) + 1 + (i : ℝ)) ^ 2))) :=
          mul_le_mul_of_nonneg_left h2 hc0
      _ = _ := by ring
  have tail : ∑ i ∈ range N, f (n0 + i) ≤ K * ((ρ ^ 2 / 0.9) ^ 2 / n0) := by
    calc ∑ i ∈ range N, f (n0 + i)
        ≤ ∑ i ∈ range N, K * ((ρ ^ 2 / 0.9) ^ 2 * (1 / ((n0 : ℝ) + 1 + (i : ℝ)) ^ 2)) :=
          Finset.sum_le_sum (fun i _ => term i)
      _ = K * ((ρ ^ 2 / 0.9) ^ 2 * ∑ i ∈ range N, 1 / ((n0 : ℝ) + 1 + (i : ℝ)) ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ K * ((ρ ^ 2 / 0.9) ^ 2 * (1 / (n0 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_sq_tail hn0R N)
            (sq_nonneg _)) K0
      _ = K * ((ρ ^ 2 / 0.9) ^ 2 / n0) := by ring
  rw [← hK]
  linarith [mono, head, tail]

/-- The exponent identity `k^{2/d} · k^{(2/d)(d/2-2)} · k^{2/d} = k`. -/
theorem rpow_exponent_identity (hd : 4 ≤ d) {k : ℝ} (hk : 0 < k) :
    k ^ (2 / (d : ℝ)) * k ^ ((2 / (d : ℝ)) * ((d : ℝ) / 2 - 2)) * k ^ (2 / (d : ℝ)) = k := by
  have hdR : (d : ℝ) ≠ 0 := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [← Real.rpow_add hk, ← Real.rpow_add hk]
  have e : 2 / (d : ℝ) + 2 / (d : ℝ) * ((d : ℝ) / 2 - 2) + 2 / (d : ℝ) = 1 := by
    field_simp
    ring
  rw [e, Real.rpow_one]

/-- **The optimized occupation upper bound in every dimension `d ≥ 4`.** -/
theorem split_sum_optimal (hd : 4 ≤ d) {k : ℝ} (hk : 1 ≤ k) {ρ : ℝ} (hρ : 0 < ρ) (f : ℕ → ℝ)
    (f0 : ∀ i, 0 ≤ f i) (f1 : ∀ i, f i ≤ 1)
    (fk : ∀ i, f i ≤ k * (Real.exp (1 / 2) * (ρ ^ 2 / (0.9 * ((i + 1 : ℕ) : ℝ))) ^ ((d : ℝ) / 2)))
    (N : ℕ) :
    ∑ i ∈ range N, f i ≤ (1 + Real.exp (1 / 2)) * k ^ (2 / (d : ℝ)) * (ρ ^ 2 / 0.9) + 1 := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have q0 : 0 < ρ ^ 2 / 0.9 := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = k ^ (2 / (d : ℝ)) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; exact Real.rpow_pos_of_pos hk0 _
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = a * (ρ ^ 2 / 0.9) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have hn0 : 1 ≤ ⌈s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr s0).ne'
  have up := split_sum_bound hd k hk0.le hρ f f0 f1 fk ⌈s⌉₊ hn0 N
  have c1 : (⌈s⌉₊ : ℝ) ≤ s + 1 := (Nat.ceil_lt_add_one s0.le).le
  have c2 : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
  have hexp : 0 ≤ (d : ℝ) / 2 - 2 := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  -- (q/n₀)^{p-2} ≤ (q/s)^{p-2}
  have e2 : ρ ^ 2 / (0.9 * (⌈s⌉₊ : ℝ)) = (ρ ^ 2 / 0.9) / (⌈s⌉₊ : ℝ) := (div_div _ _ _).symm
  have p1 : ((ρ ^ 2 / 0.9) / (⌈s⌉₊ : ℝ)) ^ ((d : ℝ) / 2 - 2) ≤
      ((ρ ^ 2 / 0.9) / s) ^ ((d : ℝ) / 2 - 2) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left q0.le s0 c2) hexp
  have p2 : (ρ ^ 2 / 0.9) ^ 2 / (⌈s⌉₊ : ℝ) ≤ (ρ ^ 2 / 0.9) ^ 2 / s :=
    div_le_div_of_nonneg_left (sq_nonneg _) s0 c2
  -- the identity `k (q/s)^{p-2} q²/s = k^{2/d} q`
  have a0' : a ≠ 0 := a0.ne'
  have q0' : ρ ^ 2 / 0.9 ≠ 0 := q0.ne'
  have qs : (ρ ^ 2 / 0.9) / s = a⁻¹ := by
    rw [hs]
    field_simp
    ring
  obtain ⟨bb, hbb⟩ : ∃ bb : ℝ, bb = k ^ ((2 / (d : ℝ)) * ((d : ℝ) / 2 - 2)) := ⟨_, rfl⟩
  have bb0 : 0 < bb := by rw [hbb]; exact Real.rpow_pos_of_pos hk0 _
  have bb0' : bb ≠ 0 := bb0.ne'
  have ainv : (a⁻¹) ^ ((d : ℝ) / 2 - 2) = bb⁻¹ := by
    rw [Real.inv_rpow a0.le, ha, ← Real.rpow_mul hk0.le, hbb]
  have kab : a * bb * a = k := by
    rw [ha, hbb]
    exact rpow_exponent_identity hd hk0
  have key : k * ((ρ ^ 2 / 0.9) / s) ^ ((d : ℝ) / 2 - 2) * ((ρ ^ 2 / 0.9) ^ 2 / s) =
      a * (ρ ^ 2 / 0.9) := by
    rw [qs, ainv, hs, ← kab]
    field_simp
    ring
  have hc0 : 0 ≤ k * Real.exp (1 / 2) := by positivity
  have tailb : k * Real.exp (1 / 2) * (ρ ^ 2 / (0.9 * (⌈s⌉₊ : ℝ))) ^ ((d : ℝ) / 2 - 2) *
      ((ρ ^ 2 / 0.9) ^ 2 / ⌈s⌉₊) ≤ Real.exp (1 / 2) * (a * (ρ ^ 2 / 0.9)) := by
    rw [e2, ← key]
    have h1 := mul_le_mul p1 p2 (div_nonneg (sq_nonneg _) (by positivity)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hc0
    calc k * Real.exp (1 / 2) * ((ρ ^ 2 / 0.9) / (⌈s⌉₊ : ℝ)) ^ ((d : ℝ) / 2 - 2) *
          ((ρ ^ 2 / 0.9) ^ 2 / ⌈s⌉₊)
        = k * Real.exp (1 / 2) * (((ρ ^ 2 / 0.9) / (⌈s⌉₊ : ℝ)) ^ ((d : ℝ) / 2 - 2) *
          ((ρ ^ 2 / 0.9) ^ 2 / ⌈s⌉₊)) := by ring
      _ ≤ k * Real.exp (1 / 2) * (((ρ ^ 2 / 0.9) / s) ^ ((d : ℝ) / 2 - 2) *
          ((ρ ^ 2 / 0.9) ^ 2 / s)) := h2
      _ = _ := by ring
  have c1' : (⌈s⌉₊ : ℝ) ≤ a * (ρ ^ 2 / 0.9) + 1 := by rw [← hs]; exact c1
  rw [← ha]
  linarith [up, c1', tailb]

end Sums

/-! ## 2. First hits at integer times -/

section FirstHit

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The per-time occupation bound: `1` at time `0`, `min(1, k e^{1/2}(ρ²/(0.9 j))^{d/2})` afterwards. -/
noncomputable def gb (d : ℕ) (k ρ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else min 1 (k * (Real.exp (1 / 2) * (ρ ^ 2 / (0.9 * (j : ℝ))) ^ ((d : ℝ) / 2)))

theorem gb_nonneg (d : ℕ) {k ρ : ℝ} (hk : 0 ≤ k) (j : ℕ) : 0 ≤ gb d k ρ j := by
  unfold gb
  split
  · exact zero_le_one
  · exact le_min zero_le_one (by positivity)

theorem gb_le_one (d : ℕ) (k ρ : ℝ) (j : ℕ) : gb d k ρ j ≤ 1 := by
  unfold gb
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem nearSet_le_gb (B : OccupationBrownian d Ξ) (y : Cell d) (E : Finset (Cell d)) {ρ : ℝ}
    (hρ : 0 < ρ) (j : ℕ) : B.law.real (nearSet B y E ρ j) ≤ gb d E.card ρ j := by
  unfold gb
  split
  · exact nearSet_le_one B y E ρ j
  · rename_i h
    exact le_min (nearSet_le_one B y E ρ j) (nearSet_le B y E hρ j (Nat.one_le_iff_ne_zero.mpr h))

/-- The walk started at `y` meets `A` at some integer time `k ≤ N`. -/
def hitBy (B : OccupationBrownian d Ξ) (y : Cell d) (A : Set (Cell d)) (N : ℕ) : Set Ξ :=
  {b | ∃ k ≤ N, y + B.path (k : ℝ) b ∈ A}

/-- The first integer time at which the walk started at `y` is in `A` equals `k`. -/
def firstIn (B : OccupationBrownian d Ξ) (y : Cell d) (A : Set (Cell d)) (k : ℕ) : Set Ξ :=
  {b | (∀ i < k, y + B.path (i : ℝ) b ∉ A) ∧ y + B.path (k : ℝ) b ∈ A}

theorem firstIn_measurable (B : OccupationBrownian d Ξ) (y : Cell d) {A : Set (Cell d)}
    (hA : MeasurableSet A) (k : ℕ) : MeasurableSet (firstIn B y A k) := by
  have e : firstIn B y A k = (⋂ i ∈ range k, (fun b => y + B.path (i : ℝ) b) ⁻¹' Aᶜ) ∩
      (fun b => y + B.path (k : ℝ) b) ⁻¹' A := by
    ext b
    simp only [firstIn, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_compl_iff, Finset.mem_range]
  rw [e]
  exact (Finset.measurableSet_biInter _ (fun i _ =>
    (measurable_const.add (B.measurablePath _)) hA.compl)).inter
    ((measurable_const.add (B.measurablePath _)) hA)

theorem firstIn_disjoint (B : OccupationBrownian d Ξ) (y : Cell d) (A : Set (Cell d)) (N : ℕ) :
    Set.PairwiseDisjoint (↑(range (N + 1)) : Set ℕ) (firstIn B y A) := by
  intro k _ k' _ ne
  rw [Function.onFun, Set.disjoint_left]
  intro b hb hb'
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact hb'.1 k h hb.2
  · exact hb.1 k' h hb'.2

/-- **The discrete strong Markov step at a first hit.** -/
theorem first_block (B : OccupationBrownian d Ξ) (y : Cell d) {A : Set (Cell d)}
    (hA : MeasurableSet A) (E : Finset (Cell d)) {ρ : ℝ} (hρ : 0 < ρ) (k j : ℕ) :
    B.law.real (firstIn B y A k ∩ nearSet B y E ρ (k + j)) ≤
      gb d E.card ρ j * B.law.real (firstIn B y A k) := by
  haveI := B.probability
  let Z := fun b (i : Fin (k + 1)) => B.path ((i.val : ℕ) : ℝ) b
  let W := fun b (i : Fin (j + 1)) => B.path ((k + i.val : ℕ) : ℝ) b - B.path (k : ℝ) b
  have mz : Measurable Z := measurable_pi_lambda _ fun _ => B.measurablePath _
  have mw : Measurable W := measurable_pi_lambda _ fun _ =>
    (B.measurablePath _).sub (B.measurablePath _)
  have hi : IndepFun Z W B.law := indep_past_block B k j
  let sk := (Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.val < k)
  let G : Set (Fin (k + 1) → Cell d) :=
    (⋂ i ∈ sk, (fun z : Fin (k + 1) → Cell d => y + z i) ⁻¹' Aᶜ) ∩
      (fun z : Fin (k + 1) → Cell d => y + z (Fin.last k)) ⁻¹' A
  let H : Set ((Fin (k + 1) → Cell d) × (Fin (j + 1) → Cell d)) :=
    ⋃ x ∈ E, {p | ‖y + p.1 (Fin.last k) + p.2 (Fin.last j) - x‖ ≤ ρ}
  have hG : MeasurableSet G :=
    (Finset.measurableSet_biInter _ (fun i _ =>
      (measurable_const.add (measurable_pi_apply i)) hA.compl)).inter
      ((measurable_const.add (measurable_pi_apply _)) hA)
  have hH : MeasurableSet H :=
    Finset.measurableSet_biUnion E (fun x _ => measurableSet_le
      ((((measurable_const.add ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).add
        ((measurable_pi_apply (Fin.last j)).comp measurable_snd)).sub measurable_const).norm)
      measurable_const)
  have hc : ∀ z ∈ G, B.law.real {b | (z, W b) ∈ H} ≤ gb d E.card ρ j := by
    intro z _
    refine le_trans (measureReal_mono ?_) (nearSet_le_gb (shiftBM B k) (y + z (Fin.last k)) E hρ j)
    intro b hb
    obtain ⟨x, hx, hd⟩ := Set.mem_iUnion₂.mp hb
    refine ⟨x, hx, ?_⟩
    rw [shiftBM_path]
    have e : y + z (Fin.last k) + (B.path ((k + j : ℕ) : ℝ) b - B.path (k : ℝ) b) =
        y + z (Fin.last k) + W b (Fin.last j) := rfl
    rw [e]
    exact hd
  have main := block_upper B.law Z W mz mw hi G H hG hH (gb d E.card ρ j)
    (gb_nonneg d (Nat.cast_nonneg _) j) hc
  have s1 : firstIn B y A k ∩ nearSet B y E ρ (k + j) ⊆ {b | Z b ∈ G ∧ (Z b, W b) ∈ H} := by
    rintro b ⟨⟨hfirst, hk⟩, hnear⟩
    obtain ⟨x, hx, hd⟩ := hnear
    refine ⟨⟨?_, hk⟩, ?_⟩
    · refine Set.mem_iInter₂.mpr (fun i hi => ?_)
      have hi' : i.val < k := (Finset.mem_filter.mp hi).2
      exact hfirst i.val hi'
    · refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
      show ‖y + B.path ((k : ℕ) : ℝ) b + (B.path ((k + j : ℕ) : ℝ) b - B.path (k : ℝ) b) - x‖ ≤ ρ
      have e : y + B.path ((k : ℕ) : ℝ) b + (B.path ((k + j : ℕ) : ℝ) b - B.path (k : ℝ) b) =
          y + B.path ((k + j : ℕ) : ℝ) b := by abel
      rw [e]
      exact hd
  have s2 : Z ⁻¹' G ⊆ firstIn B y A k := by
    rintro b ⟨hpre, hk⟩
    refine ⟨fun i hi => ?_, hk⟩
    have hmem := Set.mem_iInter₂.mp hpre ⟨i, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    exact hmem
  calc B.law.real (firstIn B y A k ∩ nearSet B y E ρ (k + j))
      ≤ B.law.real {b | Z b ∈ G ∧ (Z b, W b) ∈ H} := measureReal_mono s1
    _ ≤ gb d E.card ρ j * B.law.real (Z ⁻¹' G) := main
    _ ≤ gb d E.card ρ j * B.law.real (firstIn B y A k) :=
        mul_le_mul_of_nonneg_left (measureReal_mono s2) (gb_nonneg d (Nat.cast_nonneg _) j)

/-- **Integer-time first-hit decomposition.**  If the `ρ`-neighbourhood of the centres lies in `A`, the
expected occupation of that neighbourhood through `N` is at most the hit probability of `A` by `N`
times the uniform occupation bound `Σ_{j≤N} gb j`. -/
theorem first_hit_mass (B : OccupationBrownian d Ξ) (y : Cell d) {A : Set (Cell d)}
    (hA : MeasurableSet A) (E : Finset (Cell d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hEA : ∀ x ∈ E, Metric.closedBall x ρ ⊆ A) (N : ℕ) :
    ∑ n ∈ range (N + 1), B.law.real (nearSet B y E ρ n) ≤
      (∑ j ∈ range (N + 1), gb d E.card ρ j) * B.law.real (hitBy B y A N) := by
  haveI := B.probability
  set F : ℕ → ℝ := fun k => B.law.real (firstIn B y A k) with hF
  have F0 : ∀ k, 0 ≤ F k := fun k => measureReal_nonneg
  have g0 : ∀ j, 0 ≤ gb d E.card ρ j := gb_nonneg d (Nat.cast_nonneg _)
  -- each time is split at the first hit
  have each : ∀ n ∈ range (N + 1),
      B.law.real (nearSet B y E ρ n) ≤ ∑ k ∈ range (n + 1), gb d E.card ρ (n - k) * F k := by
    intro n _
    have sub : nearSet B y E ρ n ⊆
        ⋃ k ∈ range (n + 1), (firstIn B y A k ∩ nearSet B y E ρ (k + (n - k))) := by
      intro b hb
      have hin : y + B.path (n : ℝ) b ∈ A := by
        obtain ⟨x, hx, hd⟩ := hb
        exact hEA x hx (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hd)
      have ex : ∃ m : ℕ, y + B.path (m : ℝ) b ∈ A := ⟨n, hin⟩
      have hle : Nat.find ex ≤ n := Nat.find_min' ex hin
      refine Set.mem_iUnion₂.mpr ⟨Nat.find ex, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · exact ⟨fun i hi => Nat.find_min ex hi, Nat.find_spec ex⟩
      · rw [Nat.add_sub_of_le hle]
        exact hb
    calc B.law.real (nearSet B y E ρ n)
        ≤ B.law.real (⋃ k ∈ range (n + 1), (firstIn B y A k ∩ nearSet B y E ρ (k + (n - k)))) :=
          measureReal_mono sub
      _ ≤ ∑ k ∈ range (n + 1), B.law.real (firstIn B y A k ∩ nearSet B y E ρ (k + (n - k))) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ range (n + 1), gb d E.card ρ (n - k) * F k :=
          Finset.sum_le_sum (fun k _ => first_block B y hA E hρ k (n - k))
  have swap : ∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1), gb d E.card ρ (n - k) * F k =
      ∑ k ∈ range (N + 1), ∑ n ∈ Ico k (N + 1), gb d E.card ρ (n - k) * F k := by
    apply Finset.sum_comm'
    intro n k
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  have inner : ∀ k ∈ range (N + 1),
      ∑ n ∈ Ico k (N + 1), gb d E.card ρ (n - k) * F k ≤
        (∑ j ∈ range (N + 1), gb d E.card ρ j) * F k := by
    intro k _
    rw [← Finset.sum_mul, Finset.sum_Ico_eq_sum_range]
    apply mul_le_mul_of_nonneg_right _ (F0 k)
    have e : ∀ j, gb d E.card ρ (k + j - k) = gb d E.card ρ j := fun j => by
      rw [Nat.add_sub_cancel_left]
    simp only [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ => g0 j)
  have hits : ∑ k ∈ range (N + 1), F k ≤ B.law.real (hitBy B y A N) := by
    have hu := measureReal_biUnion_finset (μ := B.law) (firstIn_disjoint B y A N)
      (fun k _ => firstIn_measurable B y hA k)
    calc ∑ k ∈ range (N + 1), F k = B.law.real (⋃ k ∈ range (N + 1), firstIn B y A k) := hu.symm
      _ ≤ B.law.real (hitBy B y A N) := ?_
    refine measureReal_mono ?_
    intro b hb
    obtain ⟨k, hk, hbk⟩ := Set.mem_iUnion₂.mp hb
    exact ⟨k, by have := Finset.mem_range.mp hk; omega, hbk.2⟩
  have S0 : 0 ≤ ∑ j ∈ range (N + 1), gb d E.card ρ j := Finset.sum_nonneg (fun j _ => g0 j)
  calc ∑ n ∈ range (N + 1), B.law.real (nearSet B y E ρ n)
      ≤ ∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1), gb d E.card ρ (n - k) * F k :=
        Finset.sum_le_sum each
    _ = ∑ k ∈ range (N + 1), ∑ n ∈ Ico k (N + 1), gb d E.card ρ (n - k) * F k := swap
    _ ≤ ∑ k ∈ range (N + 1), (∑ j ∈ range (N + 1), gb d E.card ρ j) * F k :=
        Finset.sum_le_sum inner
    _ = (∑ j ∈ range (N + 1), gb d E.card ρ j) * ∑ k ∈ range (N + 1), F k := by
        rw [Finset.mul_sum]
    _ ≤ (∑ j ∈ range (N + 1), gb d E.card ρ j) * B.law.real (hitBy B y A N) :=
        mul_le_mul_of_nonneg_left hits S0

/-- The uniform occupation bound `Σ_{j≤N} gb j ≤ 2 + (1 + e^{1/2}) k^{2/d} ρ²/0.9` in every `d ≥ 4`. -/
theorem gb_sum_le (hd : 4 ≤ d) {k : ℝ} (hk : 1 ≤ k) {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ∑ j ∈ range (N + 1), gb d k ρ j ≤ 2 + (1 + Real.exp (1 / 2)) * k ^ (2 / (d : ℝ)) * (ρ ^ 2 / 0.9) := by
  rw [Finset.sum_range_succ']
  have h0 : gb d k ρ 0 = 1 := by simp [gb]
  have tail : ∑ i ∈ range N, gb d k ρ (i + 1) ≤
      (1 + Real.exp (1 / 2)) * k ^ (2 / (d : ℝ)) * (ρ ^ 2 / 0.9) + 1 :=
    split_sum_optimal hd hk hρ (fun i => gb d k ρ (i + 1))
    (fun i => gb_nonneg d (by linarith) _) (fun i => gb_le_one d k ρ _)
    (fun i => by
      show gb d k ρ (i + 1) ≤ _
      unfold gb
      rw [if_neg (Nat.succ_ne_zero i)]
      exact min_le_right _ _) N
  rw [h0]
  linarith [tail]

end FirstHit

/-! ## 3. Occupation lower bounds and hit mass -/

section Lower

variable {d : ℕ}

/-- The unrestricted Gaussian endpoint lower bound, uniformly in
the comparison Brownian motion. -/
def FreeEndpointLower (d : ℕ) (c A : ℝ) : Prop :=
  ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ) (n : ℕ), 2 ≤ n →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ Real.sqrt n → ∀ x : Cell d, ‖x‖ ≤ A * Real.sqrt n →
      c * (ρ / Real.sqrt n) ^ d ≤ B.law.real {b | ‖B.path (n : ℝ) b - x‖ ≤ ρ}

variable {Ξ : Type} [MeasurableSpace Ξ]

/-- Disjoint balls: the union probability is the sum. -/
theorem nearSet_eq_sum (B : OccupationBrownian d Ξ) (y : Cell d) (E : Finset (Cell d)) {ρ : ℝ}
    (hsep : ∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 2 * ρ < dist x x') (n : ℕ) (P : Ξ → Prop)
    (hP : MeasurableSet {b | P b}) :
    B.law.real {b | (∃ x ∈ E, ‖y + B.path (n : ℝ) b - x‖ ≤ ρ) ∧ P b} =
      ∑ x ∈ E, B.law.real {b | ‖B.path (n : ℝ) b - (x - y)‖ ≤ ρ ∧ P b} := by
  haveI := B.probability
  have e : {b | (∃ x ∈ E, ‖y + B.path (n : ℝ) b - x‖ ≤ ρ) ∧ P b} =
      ⋃ x ∈ E, {b | ‖B.path (n : ℝ) b - (x - y)‖ ≤ ρ ∧ P b} := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨x, hx, hd⟩, hp⟩
      refine ⟨x, hx, ?_, hp⟩
      have e : B.path (n : ℝ) b - (x - y) = y + B.path (n : ℝ) b - x := by abel
      rw [e]; exact hd
    · rintro ⟨x, hx, hd, hp⟩
      refine ⟨⟨x, hx, ?_⟩, hp⟩
      have e : y + B.path (n : ℝ) b - x = B.path (n : ℝ) b - (x - y) := by abel
      rw [e]; exact hd
  rw [e]
  refine measureReal_biUnion_finset ?_ ?_
  · intro x hx x' hx' ne
    rw [Function.onFun, Set.disjoint_left]
    intro b hb hb'
    have h1 := hb.1
    have h2 := hb'.1
    have tri : dist x x' ≤ ‖B.path (n : ℝ) b - (x - y)‖ + ‖B.path (n : ℝ) b - (x' - y)‖ := by
      rw [dist_eq_norm]
      have e : x - x' = (B.path (n : ℝ) b - (x' - y)) - (B.path (n : ℝ) b - (x - y)) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    linarith [hsep x hx x' hx' ne]
  · intro x _
    exact (measurableSet_le ((B.measurablePath _).sub measurable_const).norm measurable_const).inter hP

/-- **Occupation lower bound at one time** (free). -/
theorem occupation_lower {c A : ℝ} (free : FreeEndpointLower d c A) (B : OccupationBrownian d Ξ)
    (y : Cell d) (E : Finset (Cell d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 2 * ρ < dist x x') (n : ℕ) (hn : 2 ≤ n)
    (hρn : ρ ≤ Real.sqrt n) (hfar : ∀ x ∈ E, ‖x - y‖ ≤ A * Real.sqrt n) :
    (E.card : ℝ) * (c * (ρ / Real.sqrt n) ^ d) ≤ B.law.real (nearSet B y E ρ n) := by
  haveI := B.probability
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc ∑ _x ∈ E, c * (ρ / Real.sqrt n) ^ d
      ≤ ∑ x ∈ E, B.law.real {b | ‖B.path (n : ℝ) b - (x - y)‖ ≤ ρ ∧ True} :=
        Finset.sum_le_sum (fun x hx => (free Ξ B n hn ρ hρ hρn (x - y) (hfar x hx)).trans
          (measureReal_mono (fun b hb => ⟨hb, trivial⟩)))
    _ = B.law.real {b | (∃ x ∈ E, ‖y + B.path (n : ℝ) b - x‖ ≤ ρ) ∧ True} :=
        (nearSet_eq_sum B y E hsep n (fun _ => True) MeasurableSet.univ).symm
    _ ≤ B.law.real (nearSet B y E ρ n) := measureReal_mono (fun b hb => hb.1)

/-- **Occupation lower bound at one time, confined** (through the checked `killed_of_free`): the confinement
radius `K √n` depends only on the dimension and the free constant. -/
theorem occupation_lower_killed (hd : 1 ≤ d) {c A : ℝ} (hc : 0 < c) (free : FreeEndpointLower d c A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : OccupationBrownian d Ξ) (y : Cell d) (E : Finset (Cell d)) (ρ : ℝ),
      0 < ρ → (∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 2 * ρ < dist x x') → ∀ n : ℕ, 2 ≤ n →
      ρ ≤ Real.sqrt n → (∀ x ∈ E, ‖x - y‖ ≤ A * Real.sqrt n) →
      (E.card : ℝ) * ((c / 2) * (ρ / Real.sqrt n) ^ d) ≤
        B.law.real {b | (∃ x ∈ E, ‖y + B.path (n : ℝ) b - x‖ ≤ ρ) ∧
          ∀ j ≤ n, ‖B.path (j : ℝ) b‖ ≤ K * Real.sqrt n} := by
  obtain ⟨K, hK, kill⟩ := killed_of_free.{0} (d := d) hd hc
  refine ⟨K, hK, ?_⟩
  intro B y E ρ hρ hsep n hn hρn hfar
  have hP : MeasurableSet {b : Ξ | ∀ j ≤ n, ‖B.path (j : ℝ) b‖ ≤ K * Real.sqrt n} := by
    have e : {b : Ξ | ∀ j ≤ n, ‖B.path (j : ℝ) b‖ ≤ K * Real.sqrt n} =
        ⋂ j ∈ range (n + 1), {b | ‖B.path (j : ℝ) b‖ ≤ K * Real.sqrt n} := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    rw [e]
    exact Finset.measurableSet_biInter _ (fun j _ =>
      measurableSet_le (B.measurablePath _).norm measurable_const)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc ∑ _x ∈ E, (c / 2) * (ρ / Real.sqrt n) ^ d
      ≤ ∑ x ∈ E, B.law.real {b | ‖B.path (n : ℝ) b - (x - y)‖ ≤ ρ ∧
          ∀ j ≤ n, ‖B.path (j : ℝ) b‖ ≤ K * Real.sqrt n} :=
        Finset.sum_le_sum (fun x hx =>
          kill B n hn ρ hρ (x - y) (free Ξ B n hn ρ hρ hρn (x - y) (hfar x hx)))
    _ = _ := (nearSet_eq_sum B y E hsep n
          (fun b => ∀ j ≤ n, ‖B.path (j : ℝ) b‖ ≤ K * Real.sqrt n) hP).symm

/-- **Hit mass from a single start.**  Over a window `[n₁, N]` of times at which the free lower bound
applies, the hit probability of `A ⊇ E_ρ` by time `N` is at least the window occupation divided by the
uniform occupation bound. -/
theorem hit_mass_lower {c A : ℝ} (hc : 0 ≤ c) (free : FreeEndpointLower d c A)
    (B : OccupationBrownian d Ξ) (y : Cell d) {Aset : Set (Cell d)} (hA : MeasurableSet Aset)
    (E : Finset (Cell d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 2 * ρ < dist x x')
    (hEA : ∀ x ∈ E, Metric.closedBall x ρ ⊆ Aset) (n₁ N : ℕ) (hn₁ : 2 ≤ n₁)
    (hρn : ρ ≤ Real.sqrt n₁) (hfar : ∀ x ∈ E, ‖x - y‖ ≤ A * Real.sqrt n₁) (hA0 : 0 ≤ A) :
    ((N + 1 - n₁ : ℕ) : ℝ) * ((E.card : ℝ) * (c * (ρ / Real.sqrt N) ^ d)) ≤
      (∑ j ∈ range (N + 1), gb d E.card ρ j) * B.law.real (hitBy B y Aset N) := by
  refine le_trans ?_ (first_hit_mass B y hA E hρ hEA N)
  have hsub : Ico n₁ (N + 1) ⊆ range (N + 1) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    exact Finset.mem_range.mpr hn.2
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => measureReal_nonneg))
  have card : ((Ico n₁ (N + 1)).card : ℝ) = ((N + 1 - n₁ : ℕ) : ℝ) := by rw [Nat.card_Ico]
  rw [← card, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro n hn
  rw [Finset.mem_Ico] at hn
  have hnN : n ≤ N := by omega
  have sq1 : Real.sqrt n₁ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hn.1)
  have sqN : Real.sqrt n ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hnN)
  have sq0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans hn₁ hn.1)
    linarith)
  have low := occupation_lower free B y E hρ hsep n (le_trans hn₁ hn.1) (hρn.trans sq1)
    (fun x hx => (hfar x hx).trans (mul_le_mul_of_nonneg_left sq1 hA0))
  refine le_trans ?_ low
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hc
  apply pow_le_pow_left₀ (div_nonneg hρ.le (Real.sqrt_nonneg _))
  exact div_le_div_of_nonneg_left hρ.le sq0 sqN

end Lower

end ORRW.Theorem11.Coupling
