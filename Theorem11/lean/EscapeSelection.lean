/-
  Task 72, part 2.  From aggregate escape mass on a tangent net to the `Flux` data.

  Checked in the cumulative escape selection build. See README.md.

  Manuscript: last paragraph of the proof of Lemma `flux`: "Take weights a small fixed multiple of `a_z`.
  Greedily keep the largest remaining weight and delete all whose nearest centres are within `100l` of its
  centre.  At most a fixed number are deleted per choice by net separation and the distance `16l` to assigned
  centres.  The retained sum is at least `c k^{1-2/d} ≥ c√k`."

  Proved here (everything deterministic):
  * `greedy_separated`: greedy extraction.  If every element has at most `K` conflicts (assigned centres
    within `ρ`), some subset has pairwise `ρ`-separated assigned centres and keeps `1/K` of the total weight.
  * `conflict_card`: for an `l`-separated net whose points are at distance `16l` from their assigned centres,
    the number of conflicts at separation `100l` is at most `265^d` (`packing_count`).
  * `tangent_of_infDist`: a point of `∂F^{16l}` (infimal distance `16l` to the finite flag set) has an
    assigned centre at distance exactly `16l` and clearance `16l` from every flag.
  * `sqrt_le_rpow_dim`: `√k ≤ k^{1-2/d}` for `d ≥ 4` and `k ≥ 1` (equality in dimension four).
  * `TangentNet`: the output of the analytic part of Lemma `flux` (an `l`-net of tangent points with
    supported weights of total mass `c₀ k^{1-2/d}`).
  * `flux_of_tangentNet`: every `TangentNet` yields `Family.Flux` with escape constant
    `c₀ / (265^d · A_max)`, for every support predicate that is monotone in the weight.
-/
import EscapeSupport

open Finset
open scoped Classical

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.PathMaximum
open ORRW.ControllerTriggers

/-! ## 1. Greedy extraction -/

section Greedy

variable {ι X : Type*} [PseudoMetricSpace X]

/-- **Greedy extraction of separated centres.** -/
theorem greedy_separated (u : ι → X) (a : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) :
    ∀ (n : ℕ) (Z : Finset ι), Z.card ≤ n → (∀ z ∈ Z, 0 ≤ a z) →
      (∀ z ∈ Z, (Z.filter (fun z' => dist (u z) (u z') < ρ)).card ≤ K) →
      ∃ S ⊆ Z, (↑S : Set ι).Pairwise (fun i j => ρ ≤ dist (u i) (u j)) ∧
        ∑ z ∈ Z, a z ≤ (K : ℝ) * ∑ z ∈ S, a z := by
  intro n
  induction n with
  | zero =>
    intro Z hZ _ _
    have e : Z = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hZ)
    subst e
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ n ih =>
    intro Z hZ ha hK
    rcases Z.eq_empty_or_nonempty with e | hne
    · subst e
      exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    obtain ⟨z0, hz0, hmax⟩ := Z.exists_max_image a hne
    obtain ⟨Nb, hNb⟩ : ∃ Nb : Finset ι, Nb = Z.filter (fun z' => dist (u z0) (u z') < ρ) :=
      ⟨_, rfl⟩
    have hNbZ : Nb ⊆ Z := by
      rw [hNb]
      exact Finset.filter_subset _ _
    have hz0N : z0 ∈ Nb := by
      rw [hNb, Finset.mem_filter, dist_self]
      exact ⟨hz0, hρ⟩
    have hcardN : 1 ≤ Nb.card := Finset.card_pos.mpr ⟨z0, hz0N⟩
    have hcard' : (Z \ Nb).card ≤ n := by
      rw [Finset.card_sdiff hNbZ]
      omega
    have ha' : ∀ z ∈ Z \ Nb, 0 ≤ a z := fun z hz => ha z (Finset.mem_sdiff.mp hz).1
    have hK' : ∀ z ∈ Z \ Nb,
        ((Z \ Nb).filter (fun z' => dist (u z) (u z') < ρ)).card ≤ K := by
      intro z hz
      exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
        (hK z (Finset.mem_sdiff.mp hz).1)
    obtain ⟨S', hS', sep', sum'⟩ := ih (Z \ Nb) hcard' ha' hK'
    have hz0S' : z0 ∉ S' := fun h => (Finset.mem_sdiff.mp (hS' h)).2 hz0N
    refine ⟨insert z0 S', Finset.insert_subset hz0 (hS'.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨sep', fun b hb _ => ?_⟩
      have hbN : b ∉ Nb := (Finset.mem_sdiff.mp (hS' hb)).2
      have hbZ : b ∈ Z := (Finset.mem_sdiff.mp (hS' hb)).1
      have hfar : ρ ≤ dist (u z0) (u b) := by
        by_contra hlt
        exact hbN (by rw [hNb, Finset.mem_filter]; exact ⟨hbZ, lt_of_not_ge hlt⟩)
      exact ⟨hfar, by rw [dist_comm]; exact hfar⟩
    · have split := Finset.sum_sdiff (f := a) hNbZ
      have hNsum : ∑ z ∈ Nb, a z ≤ (K : ℝ) * a z0 := by
        have h1 : ∑ z ∈ Nb, a z ≤ Nb.card • a z0 :=
          Finset.sum_le_card_nsmul Nb a (a z0) (fun z hz => hmax z (hNbZ hz))
        rw [nsmul_eq_mul] at h1
        have h2 : (Nb.card : ℝ) ≤ K := by
          have := hK z0 hz0
          rw [← hNb] at this
          exact_mod_cast this
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (ha z0 hz0))
      rw [Finset.sum_insert hz0S', mul_add]
      linarith [split, hNsum, sum']

end Greedy

/-! ## 2. Conflicts on a tangent net -/

section Conflicts

variable {d : ℕ}

/-- **At most `265^d` conflicts.**  On an `l`-separated net whose points are at distance `16l` from their
assigned centres, the points whose assigned centres lie within `100l` of the assigned centre of `z` are
within `132l` of `z`. -/
theorem conflict_card {ell : ℝ} (hell : 0 < ell) (Z : Finset (Cell d)) (u : Cell d → Cell d)
    (sep : ∀ y ∈ Z, ∀ z ∈ Z, y ≠ z → ell ≤ dist y z)
    (tangent : ∀ z ∈ Z, dist z (u z) = 16 * ell) (z : Cell d) (hz : z ∈ Z) :
    (Z.filter (fun z' => dist (u z) (u z') < 100 * ell)).card ≤ 265 ^ d := by
  have hin : ∀ y ∈ Z.filter (fun z' => dist (u z) (u z') < 100 * ell), dist y z ≤ 132 * ell := by
    intro y hy
    obtain ⟨hyZ, hyc⟩ := Finset.mem_filter.mp hy
    have h1 := dist_triangle4 y (u y) (u z) z
    have h2 := tangent y hyZ
    have h3 : dist (u z) z = 16 * ell := by rw [dist_comm]; exact tangent z hz
    rw [dist_comm (u y) (u z)] at h1
    linarith [h1, h2, h3, hyc]
  have hsep : ∀ y ∈ Z.filter (fun z' => dist (u z) (u z') < 100 * ell),
      ∀ w ∈ Z.filter (fun z' => dist (u z) (u z') < 100 * ell), y ≠ w → ell ≤ dist y w :=
    fun y hy w hw ne => sep y (Finset.mem_filter.mp hy).1 w (Finset.mem_filter.mp hw).1 ne
  have h := packing_count (Z.filter (fun z' => dist (u z) (u z') < 100 * ell)) z (132 * ell) ell
    hell (by linarith) hsep hin
  have e : (1 + 2 * (132 * ell) / ell) = (265 : ℝ) := by
    field_simp
    ring
  rw [e] at h
  exact_mod_cast h

/-- **Tangent points.**  If the infimal distance from `z` to the finite nonempty set `F` is `16l`, the
nearest point of `F` is at distance exactly `16l` and every point of `F` is at distance at least `16l`. -/
theorem tangent_of_infDist {U : Finset (Cell d)} (F : Finset U) (hF : F.Nonempty) (z : Cell d)
    {ell : ℝ} (h : Metric.infDist z ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16 * ell) :
    (∃ j ∈ F, dist z j.val = 16 * ell) ∧ ∀ j ∈ F, 16 * ell ≤ dist z j.val := by
  have hne : ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)).Nonempty := by
    obtain ⟨j, hj⟩ := hF
    exact ⟨j.val, by simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨j, hj, rfl⟩⟩
  have hcpt : IsCompact ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) :=
    (Finset.finite_toSet _).isCompact
  obtain ⟨x, hx, hxd⟩ := hcpt.exists_infDist_eq_dist hne z
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨j, hj, by rw [← hxd, h]⟩
  · rw [← h]
    exact Metric.infDist_le_dist_of_mem (by
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨j, hj, rfl⟩)

/-- **`√k ≤ k^{1-2/d}` for `d ≥ 4`** (equality in dimension four). -/
theorem sqrt_le_rpow_dim (hd : 4 ≤ d) {k : ℝ} (hk : 1 ≤ k) :
    Real.sqrt k ≤ k ^ (1 - 2 / (d : ℝ)) := by
  rw [Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le hk
  have h4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have h2 : 2 / (d : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hdpos]
    linarith
  linarith

end Conflicts

/-! ## 3. Tangent nets and the `Flux` data -/

section TangentNet

variable {d : ℕ}

/-- **The analytic output of Lemma `flux`**: an `l`-separated finite set of tangent points on
`∂F^{16l}`, each with an assigned flagged centre at distance `16l` and clearance `16l` from all flags,
and escape weights in `[0, A_max]` supported by `supports`, of total mass at least `c₀ k^{1-2/d}`.
In the manuscript this is the family `(z, a_z)` over the `l`-net of `∂A ∩ B_{1.6R}`, with
`Σ_z a_z ≥ c k^{1-2/d}` and `a_z ≤ |B(0,2)|`. -/
structure TangentNet {U : Finset (Cell d)} (F : Finset U) (ell c₀ Amax : ℝ) (k : ℕ)
    (supports : U → Cell d → ℝ → Prop) where
  points : Finset (Cell d)
  sep : ∀ y ∈ points, ∀ z ∈ points, y ≠ z → ell ≤ dist y z
  near : Cell d → U
  near_mem : ∀ z ∈ points, near z ∈ F
  tangent : ∀ z ∈ points, dist z (near z).val = 16 * ell
  clear : ∀ z ∈ points, ∀ j ∈ F, 16 * ell ≤ dist z j.val
  weight : Cell d → ℝ
  weight0 : ∀ z ∈ points, 0 ≤ weight z
  weight1 : ∀ z ∈ points, weight z ≤ Amax
  supported : ∀ z ∈ points, supports (near z) z (weight z)
  mass : c₀ * (k : ℝ) ^ (1 - 2 / (d : ℝ)) ≤ ∑ z ∈ points, weight z

/-- The escape constant obtained from a tangent net. -/
noncomputable def netEscape (d : ℕ) (c₀ Amax : ℝ) : ℝ := c₀ / ((265 : ℝ) ^ d * Amax)

/-- **The `Flux` data from a tangent net.** -/
theorem flux_of_tangentNet (hd : 4 ≤ d) {U : Finset (Cell d)} {F : Finset U} {ell c₀ Amax : ℝ}
    {k : ℕ} {supports : U → Cell d → ℝ → Prop} (hell : 0 < ell) (hA : 1 ≤ Amax) (hc : 0 ≤ c₀)
    (hk : 1 ≤ k)
    (mono : ∀ j z w w', supports j z w → 0 ≤ w' → w' ≤ w → supports j z w')
    (N : TangentNet F ell c₀ Amax k supports) :
    Nonempty (OuterEntrance.Family.Flux F ell (netEscape d c₀ Amax) k supports) := by
  have hApos : 0 < Amax := lt_of_lt_of_le zero_lt_one hA
  have hρ : 0 < 100 * ell := by linarith
  obtain ⟨S, hSZ, sepS, sumS⟩ := greedy_separated (fun z => (N.near z).val) N.weight hρ (265 ^ d)
    N.points.card N.points le_rfl N.weight0
    (fun z hz => conflict_card hell N.points (fun z => (N.near z).val) N.sep N.tangent z hz)
  -- injectivity of the assigned centres on `S`
  have inj : ∀ z1 ∈ S, ∀ z2 ∈ S, N.near z1 = N.near z2 → z1 = z2 := by
    intro z1 h1 z2 h2 e
    by_contra ne
    have := sepS h1 h2 ne
    dsimp only at this
    rw [e, dist_self] at this
    linarith
  -- the chosen preimage
  let pre : U → Prop := fun j => ∃ z ∈ S, N.near z = j
  have pre_spec : ∀ j (h : pre j), Classical.choose h ∈ S ∧ N.near (Classical.choose h) = j :=
    fun j h => Classical.choose_spec h
  have pre_eq : ∀ z ∈ S, ∀ h : pre (N.near z), Classical.choose h = z := by
    intro z hz h
    exact inj _ (pre_spec _ h).1 z hz (pre_spec _ h).2
  let original : U → Cell d := fun j => if h : pre j then Classical.choose h else 0
  let raw : U → ℝ := fun j => if h : pre j then N.weight (Classical.choose h) / Amax else 0
  have orig_eq : ∀ z ∈ S, original (N.near z) = z := by
    intro z hz
    have h : pre (N.near z) := ⟨z, hz, rfl⟩
    show (if h : pre (N.near z) then Classical.choose h else 0) = z
    rw [dif_pos h]
    exact pre_eq z hz h
  have raw_eq : ∀ z ∈ S, raw (N.near z) = N.weight z / Amax := by
    intro z hz
    have h : pre (N.near z) := ⟨z, hz, rfl⟩
    show (if h : pre (N.near z) then N.weight (Classical.choose h) / Amax else 0) = _
    rw [dif_pos h, pre_eq z hz h]
  have centres_mem : ∀ j ∈ S.image N.near, ∃ z ∈ S, N.near z = j := fun j hj =>
    Finset.mem_image.mp hj
  refine ⟨⟨S.image N.near, ?_, ?_, original, ?_, raw, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j hj
    obtain ⟨z, hz, rfl⟩ := centres_mem j hj
    exact N.near_mem z (hSZ hz)
  · intro i hi j hj ne
    obtain ⟨z1, h1, rfl⟩ := centres_mem i hi
    obtain ⟨z2, h2, rfl⟩ := centres_mem j hj
    have ne' : z1 ≠ z2 := fun e => ne (by rw [e])
    exact sepS h1 h2 ne'
  · intro j hj
    obtain ⟨z, hz, rfl⟩ := centres_mem j hj
    rw [orig_eq z hz]
    exact N.tangent z (hSZ hz)
  · intro j
    show 0 ≤ (if h : pre j then N.weight (Classical.choose h) / Amax else 0)
    split
    · next h => exact div_nonneg (N.weight0 _ (hSZ (pre_spec j h).1)) hApos.le
    · exact le_rfl
  · intro j
    show (if h : pre j then N.weight (Classical.choose h) / Amax else 0) ≤ 1
    split
    · next h =>
      rw [div_le_one hApos]
      exact N.weight1 _ (hSZ (pre_spec j h).1)
    · exact zero_le_one
  · intro j hj a ha0 hle
    obtain ⟨z, hz, rfl⟩ := centres_mem j hj
    rw [orig_eq z hz]
    rw [raw_eq z hz] at hle
    have hw0 := N.weight0 z (hSZ hz)
    have hdiv : N.weight z / Amax ≤ N.weight z := div_le_self hw0 hA
    exact mono _ _ _ _ (N.supported z (hSZ hz)) ha0 (hle.trans hdiv)
  · -- the mass
    have hsum : ∑ j ∈ S.image N.near, raw j = (∑ z ∈ S, N.weight z) / Amax := by
      rw [Finset.sum_image inj, Finset.sum_div]
      exact Finset.sum_congr rfl (fun z hz => raw_eq z hz)
    rw [hsum]
    have hK : (0 : ℝ) < (265 : ℝ) ^ d := by positivity
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hroot := sqrt_le_rpow_dim hd hkR
    have h1 : c₀ * Real.sqrt k ≤ ∑ z ∈ N.points, N.weight z :=
      (mul_le_mul_of_nonneg_left hroot hc).trans N.mass
    have h2 : ∑ z ∈ N.points, N.weight z ≤ (265 : ℝ) ^ d * ∑ z ∈ S, N.weight z := by
      have := sumS
      push_cast at this
      exact this
    have h3 : c₀ * Real.sqrt k ≤ (265 : ℝ) ^ d * ∑ z ∈ S, N.weight z := h1.trans h2
    unfold netEscape
    calc c₀ / ((265 : ℝ) ^ d * Amax) * Real.sqrt k
        = (c₀ * Real.sqrt k) / ((265 : ℝ) ^ d * Amax) := by ring
      _ ≤ ((265 : ℝ) ^ d * ∑ z ∈ S, N.weight z) / ((265 : ℝ) ^ d * Amax) :=
          div_le_div_of_nonneg_right h3 (mul_pos hK hApos).le
      _ = (∑ z ∈ S, N.weight z) / Amax := mul_div_mul_left _ _ hK.ne'
  · intro i hi j hj
    obtain ⟨z, hz, rfl⟩ := centres_mem i hi
    rw [orig_eq z hz]
    exact N.clear z (hSZ hz) j hj

end TangentNet

end ORRW.Theorem11.Coupling
