import LevyPath

/-!
# Coefficient vectors of the Lévy increments

`D z m k` is a fixed linear form `∑ p, cc m k p * z p` in the finitely many noise coordinates
`z (m', q)` with `m' ≤ m`, `q ≤ k`; the forms for different `k` are orthogonal of squared norm
`(1/2)^m`.  This is what makes the dyadic increments jointly Gaussian with independent coordinates.
-/

open Finset
open scoped BigOperators Classical

namespace ORRW.Theorem11.Coupling.Levy

/-- The sign `±γ_m` according to the parity of `k`. -/
noncomputable def sgn (m k : ℕ) : ℝ := if k % 2 = 0 then gam m else -gam m

/-- Coefficient of the noise coordinate `p` in `D z m k`. -/
noncomputable def cc : ℕ → ℕ → ℕ × ℕ → ℝ
  | 0, k, p => if p = (0, k) then 1 else 0
  | m + 1, k, p => cc m (k / 2) p / 2 + sgn m k * (if p = (m + 1, k / 2) then 1 else 0)

/-- The finite box of noise coordinates relevant for levels `≤ m` and positions `< M`. -/
def bx (m M : ℕ) : Finset (ℕ × ℕ) := range (m + 1) ×ˢ range M

lemma mem_bx {m M : ℕ} {p : ℕ × ℕ} : p ∈ bx m M ↔ p.1 ≤ m ∧ p.2 < M := by
  simp [bx, Nat.lt_succ_iff]

lemma bx_mono (m M : ℕ) : bx m M ⊆ bx (m + 1) M := by
  intro p hp
  rw [mem_bx] at hp ⊢
  exact ⟨by omega, hp.2⟩

lemma cc_supp : ∀ (m k : ℕ) (p : ℕ × ℕ), cc m k p ≠ 0 → p.1 ≤ m ∧ p.2 ≤ k := by
  intro m
  induction m with
  | zero =>
    intro k p hne
    by_cases hp : p = (0, k)
    · subst hp
      exact ⟨le_refl _, le_refl _⟩
    · exfalso
      apply hne
      simp [cc, hp]
  | succ m ih =>
    intro k p hne
    by_cases h1 : cc m (k / 2) p = 0
    · have h2 : p = (m + 1, k / 2) := by
        by_contra hp
        apply hne
        simp [cc, h1, hp]
      subst h2
      exact ⟨le_refl _, Nat.div_le_self k 2⟩
    · obtain ⟨a, b⟩ := ih (k / 2) p h1
      exact ⟨by omega, by omega⟩

lemma cc_zero_of_level {m k : ℕ} {p : ℕ × ℕ} (h : m < p.1) : cc m k p = 0 := by
  by_contra hne
  have := (cc_supp m k p hne).1
  omega

lemma sum_bx_succ {m M : ℕ} (f : ℕ × ℕ → ℝ) (hf : ∀ p ∈ bx (m + 1) M, p ∉ bx m M → f p = 0) :
    ∑ p ∈ bx (m + 1) M, f p = ∑ p ∈ bx m M, f p :=
  (Finset.sum_subset (bx_mono m M) hf).symm

/-- Representation of the level-`m` increment as a linear form. -/
theorem D_rep : ∀ (m M : ℕ) (z : ℕ × ℕ → ℝ) (k : ℕ), k < M →
    D z m k = ∑ p ∈ bx m M, cc m k p * z p := by
  intro m
  induction m with
  | zero =>
    intro M z k hk
    rw [D, Finset.sum_eq_single (0, k)]
    · simp [cc]
    · intro p _ hp
      simp [cc, hp]
    · intro h
      exfalso
      apply h
      rw [mem_bx]
      exact ⟨le_refl _, hk⟩
  | succ m ih =>
    intro M z k hk
    have hk2 : k / 2 < M := lt_of_le_of_lt (Nat.div_le_self k 2) hk
    have hmem : ((m + 1, k / 2) : ℕ × ℕ) ∈ bx (m + 1) M := by
      rw [mem_bx]
      exact ⟨le_refl _, hk2⟩
    have e1 : ∑ p ∈ bx (m + 1) M, cc m (k / 2) p / 2 * z p =
        (∑ p ∈ bx m M, cc m (k / 2) p * z p) / 2 := by
      rw [Finset.sum_div, sum_bx_succ]
      · exact Finset.sum_congr rfl (fun p _ => by ring)
      · intro p hp hnp
        have h1 : cc m (k / 2) p = 0 := by
          by_contra hne
          have hs := cc_supp m (k / 2) p hne
          apply hnp
          rw [mem_bx]
          rw [mem_bx] at hp
          exact ⟨hs.1, by omega⟩
        simp [h1]
    have e2 : ∑ p ∈ bx (m + 1) M,
        (sgn m k * (if p = (m + 1, k / 2) then 1 else 0)) * z p =
        sgn m k * z (m + 1, k / 2) := by
      rw [Finset.sum_eq_single ((m + 1, k / 2) : ℕ × ℕ)]
      · simp
      · intro p _ hp
        simp [hp]
      · intro h
        exact absurd hmem h
    have hD : D z (m + 1) k = D z m (k / 2) / 2 + sgn m k * z (m + 1, k / 2) := rfl
    rw [hD, ih M z (k / 2) hk2]
    simp only [cc, add_mul, Finset.sum_add_distrib]
    rw [e1, e2]

lemma sign_sq (m k : ℕ) : sgn m k * sgn m k = (1 / 2 : ℝ) ^ (m + 2) := by
  rw [← gam_sq, sq]
  unfold sgn
  split_ifs <;> ring

lemma sign_mul_ne (m k k' : ℕ) (h : k / 2 = k' / 2) (hne : k ≠ k') :
    sgn m k * sgn m k' = -(1 / 2 : ℝ) ^ (m + 2) := by
  rw [← gam_sq, sq]
  unfold sgn
  by_cases h1 : k % 2 = 0
  · have h2 : ¬ (k' % 2 = 0) := by omega
    rw [if_pos h1, if_neg h2]
    ring
  · have h2 : k' % 2 = 0 := by omega
    rw [if_neg h1, if_pos h2]
    ring

/-- Orthogonality of the coefficient vectors. -/
theorem cc_orth : ∀ (m M k k' : ℕ), k < M → k' < M →
    ∑ p ∈ bx m M, cc m k p * cc m k' p = if k = k' then (1 / 2 : ℝ) ^ m else 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro M k k' hk hk'
    by_cases hkk : k = k'
    · subst hkk
      rw [if_pos rfl, Finset.sum_eq_single ((0, k) : ℕ × ℕ)]
      · simp [cc]
      · intro p _ hp
        simp [cc, hp]
      · intro h
        exfalso
        apply h
        rw [mem_bx]
        exact ⟨le_refl _, hk⟩
    · rw [if_neg hkk]
      refine Finset.sum_eq_zero (fun p _ => ?_)
      by_cases hp : p = (0, k)
      · have hp' : p ≠ (0, k') := by
          intro h
          apply hkk
          have := hp.symm.trans h
          exact (Prod.mk.inj this).2
        simp [cc, hp']
      · simp [cc, hp]
  | succ m ih =>
    intro M k k' hk hk'
    have hk2 : k / 2 < M := lt_of_le_of_lt (Nat.div_le_self k 2) hk
    have hk2' : k' / 2 < M := lt_of_le_of_lt (Nat.div_le_self k' 2) hk'
    have hpt : ∀ p : ℕ × ℕ, cc (m + 1) k p * cc (m + 1) k' p =
        cc m (k / 2) p * cc m (k' / 2) p / 4 +
          sgn m k * sgn m k' * ((if p = (m + 1, k / 2) then (1 : ℝ) else 0) *
            (if p = (m + 1, k' / 2) then (1 : ℝ) else 0)) := by
      intro p
      simp only [cc]
      by_cases h1 : p = (m + 1, k / 2)
      · have hl : p.1 = m + 1 := by rw [h1]
        have z1 : cc m (k / 2) p = 0 := cc_zero_of_level (by omega)
        have z2 : cc m (k' / 2) p = 0 := cc_zero_of_level (by omega)
        rw [z1, z2]
        by_cases h2 : p = (m + 1, k' / 2)
        · simp [h1, h2]
        · simp [h1, h2]
      · by_cases h2 : p = (m + 1, k' / 2)
        · have hl : p.1 = m + 1 := by rw [h2]
          have z1 : cc m (k / 2) p = 0 := cc_zero_of_level (by omega)
          have z2 : cc m (k' / 2) p = 0 := cc_zero_of_level (by omega)
          rw [z1, z2]
          simp [h1, h2]
        · simp [h1, h2]
          ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hmem : ((m + 1, k / 2) : ℕ × ℕ) ∈ bx (m + 1) M := by
      rw [mem_bx]
      exact ⟨le_refl _, hk2⟩
    have hA : ∑ p ∈ bx (m + 1) M, cc m (k / 2) p * cc m (k' / 2) p =
        ∑ p ∈ bx m M, cc m (k / 2) p * cc m (k' / 2) p := by
      refine sum_bx_succ _ (fun p hp hnp => ?_)
      have h1 : cc m (k / 2) p = 0 := by
        by_contra hne
        have hsupp := cc_supp m (k / 2) p hne
        apply hnp
        rw [mem_bx]
        rw [mem_bx] at hp
        exact ⟨hsupp.1, by omega⟩
      simp [h1]
    have hB : ∑ p ∈ bx (m + 1) M, ((if p = (m + 1, k / 2) then (1 : ℝ) else 0) *
        (if p = (m + 1, k' / 2) then (1 : ℝ) else 0)) =
        if k / 2 = k' / 2 then 1 else 0 := by
      by_cases hq : k / 2 = k' / 2
      · rw [if_pos hq, Finset.sum_eq_single ((m + 1, k / 2) : ℕ × ℕ)]
        · simp [hq]
        · intro p _ hp
          simp [hp]
        · intro h
          exact absurd hmem h
      · rw [if_neg hq]
        refine Finset.sum_eq_zero (fun p _ => ?_)
        by_cases h1 : p = (m + 1, k / 2)
        · have h2 : p ≠ (m + 1, k' / 2) := by
            intro h
            apply hq
            have := h1.symm.trans h
            exact (Prod.mk.inj this).2
          simp [h2]
        · simp [h1]
    rw [hA, hB, ih M (k / 2) (k' / 2) hk2 hk2']
    by_cases hq : k / 2 = k' / 2
    · by_cases hkk : k = k'
      · subst hkk
        rw [if_pos hq, if_pos rfl, if_pos rfl, sign_sq m k]
        ring
      · have h3 : sgn m k * sgn m k' = -(1 / 2 : ℝ) ^ (m + 2) := sign_mul_ne m k k' hq hkk
        rw [if_pos hq, if_pos hq, if_neg hkk, h3]
        ring
    · have hkk : k ≠ k' := fun h => hq (by rw [h])
      rw [if_neg hq, if_neg hq, if_neg hkk]
      ring

#print axioms cc_orth
#print axioms D_rep
end ORRW.Theorem11.Coupling.Levy
