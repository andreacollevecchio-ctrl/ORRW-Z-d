/-
  Task 61 (partial).  The retry estimate at an observed atom, for every word length `m`, with the
  complement of the good-window event accounted for under the same conditional law.

  UNCHECKED: this file has not been compiled by its author (no built mathlib was available).

  What is proved here (no unproved placeholders, no axioms):

  * `rate_half_le`: for `m ≥ 4`, `m^{-450} + m^{-1000} ≤ m^{-100} / 2`.
  * `observed_retry_atom_general`: the same proof as `observed_retry_atom_uniform`
    (`RecordedRetryAtStart.lean`), with the word length `m` an arbitrary natural number and not `j²`.
    The square window `m = j²` there is used only through `start_rate_le`
    (`(j²)^{-450} + (j²)^{-1000} ≤ j^{-200}`); `retry_uniform` and `fresh_union_cost` are stated for every
    sufficiently large `m`, with threshold depending only on `(J, L₀)`, respectively `(d, C, P)`.
    So no square-window rounding is needed: the conclusion is
    `(iid ν N).real (S ∩ (Fail ∩ Good)) ≤ (m^{-100}/2) · (iid ν N).real S`, for every `m ≥ m₀(J,C,P,L₀,d)`,
    uniformly in the alphabet, the law `ν`, the horizon `N`, the stopping rule `τ`, and the atom.
  * `atom_fail_le`: failure intersected with the atom is bounded by (failure ∩ good) plus the complement of the
    good event, under the same law.
  * `observed_retry_atom_fail`: the combination: if the complement of the good-window event has atom mass
    at most `ε₂ · real S`, then `(iid ν N).real (S ∩ Fail) ≤ (m^{-100}/2 + ε₂) · (iid ν N).real S`.

  What is NOT proved here: the five analytic premises of `observed_retry_atom_general`, instantiated for the
  actual policy state with its marks: `windows`, `trial`, the fresh-centre cover `card`/`bad`, and the inclusion
  `incl`, together with the bound `ε₂` on the complement of `Good`.  See README.md for the exact residual
  statement, its consumer (`PolicyOffsetRetry`, then `cmp_of_offsetRetry`) and the needed manuscript inference.
-/
import RecordedRetryAtStart

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace ORRW.RecordedScaleComparison
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays
open ORRW.Theorem11.PathMaximum

universe u

/-- `m^{-450} + m^{-1000} ≤ m^{-100}/2` for `m ≥ 4`. -/
theorem rate_half_le {m : ℕ} (hm : 4 ≤ m) :
    ((m : ℝ)) ^ (-450 : ℝ) + ((m : ℝ)) ^ (-1000 : ℝ) ≤ ((m : ℝ)) ^ (-100 : ℝ) / 2 := by
  have hx : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : (0 : ℝ) < m := by linarith
  have hx1 : (1 : ℝ) ≤ m := by linarith
  have e : ((m : ℝ)) ^ (-101 : ℝ) = ((m : ℝ)) ^ (-1 : ℝ) * ((m : ℝ)) ^ (-100 : ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have a1 : ((m : ℝ)) ^ (-450 : ℝ) ≤ ((m : ℝ)) ^ (-101 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have a2 : ((m : ℝ)) ^ (-1000 : ℝ) ≤ ((m : ℝ)) ^ (-101 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have inv : ((m : ℝ)) ^ (-1 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hx
  have pos : 0 ≤ ((m : ℝ)) ^ (-100 : ℝ) := Real.rpow_nonneg hx0.le _
  have key := mul_le_mul_of_nonneg_right inv pos
  rw [e] at a1 a2
  nlinarith [key]

/-- **The retry estimate at an observed atom, for an arbitrary word length `m`.**  This is
`observed_retry_atom_uniform` with `m` in place of `j²`: the proof is the same, with `retry_uniform`
and `fresh_union_cost` used at `m` itself and `rate_half_le` replacing `start_rate_le`. -/
theorem observed_retry_atom_general {A : Type u} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {ι : Type*} (d : ℕ)
    (J C P : ℝ) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hP : 2 * (1000 + (d : ℝ)) < P) (L₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (ν : Measure A) [IsProbabilityMeasure ν],
      ∀ (N : ℕ) (τ : (Fin N → A) → ℕ), ProposalStoppingRule τ →
      ∀ (v : Fin N → A) (fit : τ v + m ≤ N),
      let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ v}
      let read := proposalSuffix (A := A) (τ v) m fit
      let μ := iid ν m
      ∀ (Z : (Fin m → A) → ℕ → Cell d) (ready : (Fin m → A) → ℕ → Prop)
        (failure : (Fin m → A) → ℕ → ℕ → Prop) (kill : (Fin m → A) → ℕ),
      ProposalStoppingRule kill → (∀ w, kill w ≤ m) →
      (∀ t w v, (∀ i : Fin m, i.val < t → w i = v i) → (ready w t ↔ ready v t)) →
      (∀ s t w v, (∀ i : Fin m, i.val < t → w i = v i) → (failure w s t ↔ failure v s t)) →
      ∀ (premise : Set (Fin m → A)), (∀ w, Z w 0 = 0) →
      (∀ w t, t < kill w → ‖Z w (t + 1) - Z w t‖ ≤ 2 * J) →
      (∀ w a t, a + L₀ < t → Z w t ≠ Z w (a + L₀) → failure w a t) →
      (∀ w ∈ premise, ∀ b, b + ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊ ≤ kill w →
        ∃ t, b ≤ t ∧ t < b + ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊ ∧ ready w t) →
      (∀ k < ⌈(m : ℝ) ^ (0.003 : ℝ)⌉₊, ∀ w,
        let start := fun u => retryStartTick (ready u) (failure u) (kill u) k
        let H := stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}
        start w < kill w → μ H ≠ 0 → (cond μ H)
          {u | retryFailureTick (failure u) (kill u) (start u) < kill u} ≤
          ENNReal.ofReal (1 - (m : ℝ) ^ (-0.001 : ℝ))) →
      ∀ (U : Finset ι) (Bad : ι → Set (Fin m → A)),
      (U.card : ℝ) ≤ C * ((m : ℝ) + 1) ^ d →
      (∀ u ∈ U, μ.real (Bad u) ≤ (freshB m : ℝ) ^ (-P)) →
      ∀ Fail Good : Set (Fin N → A),
      let err := {w | ∃ t ≤ kill w, (m : ℝ) ^ (0.05 : ℝ) < ‖Z w t‖}
      S ∩ (Fail ∩ Good) ⊆ read ⁻¹' ((premise ∩ err) ∪ ⋃ u ∈ U, Bad u) →
      (iid ν N).real (S ∩ (Fail ∩ Good)) ≤ (m : ℝ) ^ (-100 : ℝ) / 2 * (iid ν N).real S := by
  filter_upwards [retry_uniform.{u} J hJ L₀, fresh_union_cost d C P hC hP,
    eventually_ge_atTop 4] with m retry fresh hm
  intro ν _ N τ stop v fit S read μ Z ready failure kill ks kb rk fk premise same step report win
    trial U Bad card bad Fail Good err incl
  have r := retry d A m μ Z ready failure kill ks kb rk fk premise same step report win trial
  have f := (fresh_window_failure μ U Bad _ bad).trans
    ((mul_le_mul_of_nonneg_right card (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans fresh)
  apply atom_joint_of_conditional _ _ _ (Set.to_countable S).measurableSet
  intro hS
  let Q := ProbabilityTheory.cond (iid ν N) S
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hS
  let E := (premise ∩ err) ∪ ⋃ u ∈ U, Bad u
  have hle : Q.real (Fail ∩ Good) ≤ Q.real (read ⁻¹' E) := by
    have e := cond_inter_self (Set.to_countable S).measurableSet (Fail ∩ Good) (iid ν N)
    change (Q (Fail ∩ Good)).toReal ≤ _
    rw [← e]
    exact measureReal_mono incl
  have law := fresh_event_conditional ν τ stop v fit hS E (Set.to_countable E).measurableSet
  have hr : Q.real (read ⁻¹' E) = μ.real E := congrArg ENNReal.toReal law
  exact hle.trans (hr.le.trans ((real_union_le''' μ _ _).trans
    ((add_le_add r f).trans (rate_half_le hm))))

/-- Failure on the atom is failure on the good-window event plus the bad-window event. -/
theorem atom_fail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S Fail Good : Set Ω) (ε₁ ε₂ : ℝ)
    (h1 : μ.real (S ∩ (Fail ∩ Good)) ≤ ε₁ * μ.real S)
    (h2 : μ.real (S ∩ Goodᶜ) ≤ ε₂ * μ.real S) :
    μ.real (S ∩ Fail) ≤ (ε₁ + ε₂) * μ.real S := by
  have sub : S ∩ Fail ⊆ S ∩ (Fail ∩ Good) ∪ S ∩ Goodᶜ := by
    rintro w ⟨hS, hF⟩
    by_cases hG : w ∈ Good
    · exact Or.inl ⟨hS, hF, hG⟩
    · exact Or.inr ⟨hS, hG⟩
  have h3 : μ.real (S ∩ Fail) ≤ μ.real (S ∩ (Fail ∩ Good) ∪ S ∩ Goodᶜ) := measureReal_mono sub
  have h4 := measureReal_union_le (μ := μ) (S ∩ (Fail ∩ Good)) (S ∩ Goodᶜ)
  rw [add_mul]
  linarith

/-- **Failure on an atom: the good-window part and its complement under the same law.**  If the
atom mass of the complement of `Good` is at most `ε₂ · real S`, then the offset event `Fail` has atom
mass at most `(m^{-100}/2 + ε₂) · real S`; for `ε₂ ≤ m^{-100}/2` this is `m^{-100}`. -/
theorem observed_retry_atom_fail {A : Type u} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (N : ℕ) (ν : Measure A) [IsProbabilityMeasure ν]
    (S Fail Good : Set (Fin N → A)) (m : ℕ) (ε₂ : ℝ)
    (hgood : (iid ν N).real (S ∩ Goodᶜ) ≤ ε₂ * (iid ν N).real S)
    (hretry : (iid ν N).real (S ∩ (Fail ∩ Good)) ≤ (m : ℝ) ^ (-100 : ℝ) / 2 * (iid ν N).real S) :
    (iid ν N).real (S ∩ Fail) ≤ ((m : ℝ) ^ (-100 : ℝ) / 2 + ε₂) * (iid ν N).real S :=
  atom_fail_le (iid ν N) S Fail Good _ _ hretry hgood

#print axioms rate_half_le
#print axioms observed_retry_atom_general
#print axioms atom_fail_le
#print axioms observed_retry_atom_fail

end ORRW.RecordedScaleComparison
