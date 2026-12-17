import FreshRetryWindows
import MarkedRestart
import Mathlib.Tactic

/-!
# The proposal-clock splice step

Manuscript: Lemma `retry` and the paragraph "Using the coupling at stage `N`" (`ORRW.tex`).  The
target is the estimate `hSstep` of `ControllerInductionOrder.lean`: for a fresh ORRW of length `n`
and a deterministic cut `i`, the event `FullBad T s i n` (the displacement discrepancy between the
actual continuation and a fresh walk from the vertex reached at `i`, using the same unread proposals,
exceeds `n^.06`) has probability at most `n^{-200}`.

## What is proved
* `fullBad_zero`: at the cut `i = 0` the two paths agree exactly, `FullBad T s 0 n = ∅`.
* `extension_prefix_law`, `suffix_block_law`: **extension preserves the suffix law.**  If the first
  `m` rows of a longer iid word are read, or the block of `m` rows starting at a cut `k`, the law is
  `iid ν m`.  So a fresh path of length `m ≤ N` is a prefix of a fresh path of length `N`, and the
  unread suffix after a deterministic cut is again fresh.
* `retry_uniform`: `MarkedRestart.retryStoppedError` with the threshold `m ≥ m₀(J, L₀)` **uniform**
  in the space, the horizon `M`, the stopping rule and the clocks (the proof is the proof of
  `retryStoppedError`, with the quantifiers moved inside `∀ᶠ m`).
* `tail_sum_le`: `m^{-450} + m^{-1000} + m^{-300} ≤ m^{-200}` for `m ≥ 2`.
* `splice_probability`: the assembly.  Joint good-window event
  `premise = Cont ∩ Fresh`; the window premise of `retryStoppedError` is produced by
  `FreshRetryWindows.usable_window_input` from the `.65 H` and `.70 H` ready counts; the retry bound
  is applied on the joint event (`m^{-450}`), and the two window failure probabilities
  (`Cont`: the controller `D(⌊√m/20⌋)`; `Fresh`: `m^{-1000}` from `fresh_failure_small`) are added.
  Conclusion `μ.real Bad ≤ 1/m^200` for all large `m`, with the threshold depending only on
  `J, J₀, L₀` and *not* on the horizon, the cut, the starting type or the space.
* `splices_of_retry`: the export in the form of `FullBad` and `Splices`:
  `(words ν m).real (FullBad T s i m) ≤ 1/m^200` for every `s`, `i ≤ m`, `m₀ ≤ m ≤ N`, given the
  inputs below at each `(s, i, m)`.

## Inputs that remain hypotheses
* `trial`: at every observed retry start the conditional failure probability is at most `1 - m^{-.001}`.
  The proposal-clock construction must establish this conditional estimate. An accepted-jump attempt uses a different clock. The related one-attempt estimate (`AcceptedJumpRestart.one_attempt_accepted_jumps` / Task 45
  `AcceptedJumpStoppedRows.conditional_success`) with the **Green estimate at horizon `m-1 ≤ N-1`**
  as its input, at a cut `i ≥ 1`.
* `hCont`: the continuation's windows (`≥ .65 H` ready ticks in each `H`-window with potential at
  most `B log m`) fail with probability at most `m^{-300}`: the controller `D(⌊√m/20⌋)`, available at
  stage `100 ⌊√m/20⌋² ≤ m/4`.
* `hFresh`: the fresh path's windows fail with probability at most `m^{-1000}`
  (`FreshRetryWindows.fresh_failure_small`).
* `bridge`: the identification of the actual/fresh displacement discrepancy with `Z`, `kill`, the
  ready/failure clocks (this is the coupling of the manuscript; it is the combinatorial content of
  `FullBad`), including that `Bad` is contained in the complement of the window events and the
  retry error event `m^.05 < ‖Z‖` (note `m^.05 ≤ m^.06`).
* The cut `i = 0` needs nothing (`fullBad_zero`).  Finite initial cutoffs `m < m₀` are the
  first-mismatch input `hS0` of `ControllerInductionOrder` (`splice_mismatch`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical Topology

universe u

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

/-! ## 1. The cut at zero and the extension law -/

/-- At the cut `i = 0` the actual continuation and the fresh walk are the same walk: there is no
discrepancy. -/
theorem fullBad_zero {G I L : Type*} [NormedAddCommGroup G] (T : Table G I L) (s : I) (n : ℕ) :
    FullBad T s 0 n = ∅ := by
  ext w
  simp only [FullBad, SpliceOK, mem_setOf_eq, mem_empty_iff_false, iff_false, not_not]
  intro t _
  have h0 : run T (0, s, (∅ : Marks G I)) [] = (0, s, ∅) := by simp [run]
  simp only [List.take_zero, h0, sub_zero, pos, sub_self, norm_zero]
  exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- **Extension preserves the law.**  The first `m` rows of a fresh word of length `N ≥ m` form a
fresh word of length `m`. -/
theorem extension_prefix_law {A : Type*} [MeasurableSpace A] (ν : Measure A)
    [IsProbabilityMeasure ν] {m N : ℕ} (h : m ≤ N) :
    Measure.map (proposalPrefix m h) (iid ν N) = iid ν m := by
  have hp := proposalSplitLaw ν N m 0 (by omega : m + 0 ≤ N)
  have e := congrArg (Measure.map Prod.fst) hp.map_eq
  rw [Measure.map_map measurable_fst hp.measurable, Measure.map_fst_prod] at e
  simpa [Function.comp_def] using e

/-- **The unread suffix is fresh.**  The block of `m` rows starting at a deterministic cut `k` of a
fresh word of length `N` is a fresh word of length `m`. -/
theorem suffix_block_law {A : Type*} [MeasurableSpace A] (ν : Measure A)
    [IsProbabilityMeasure ν] {k m N : ℕ} (fit : k + m ≤ N) :
    Measure.map (proposalSuffix k m fit) (iid ν N) = iid ν m := by
  have hp := proposalSplitLaw ν N k m fit
  have e := congrArg (Measure.map Prod.snd) hp.map_eq
  rw [Measure.map_map measurable_snd hp.measurable, Measure.map_snd_prod] at e
  simpa [Function.comp_def] using e

/-! ## 2. The retry lemma, uniformly -/

set_option maxHeartbeats 1000000 in
/-- `MarkedRestart.retryStoppedError` with a threshold `m₀` that depends only on `J`, `L₀`: it is
uniform in the alphabet `A`, the dimension `d`, the horizon `M`, the law `μ`, the stopping rule and
the clocks. -/
theorem retry_uniform (J : ℝ) (J0 : 0 ≤ J) (L₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      ∀ (d : ℕ) (A : Type u) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        (M : ℕ) (μ : Measure (Fin M → A)) [IsProbabilityMeasure μ]
        (Z : (Fin M → A) → ℕ → Cell d)
        (ready : (Fin M → A) → ℕ → Prop) (failure : (Fin M → A) → ℕ → ℕ → Prop)
        (kill : (Fin M → A) → ℕ) (_kStop : ProposalStoppingRule kill)
        (_killBound : ∀ w, kill w ≤ M)
        (_readyKnown : ∀ t w v, (∀ i : Fin M, i.val < t → w i = v i) → (ready w t ↔ ready v t))
        (_failKnown : ∀ s t w v, (∀ i : Fin M, i.val < t → w i = v i) →
          (failure w s t ↔ failure v s t))
        (premise : Set (Fin M → A))
        (_same : ∀ w, Z w 0 = 0)
        (_step : ∀ w t, t < kill w → ‖Z w (t + 1) - Z w t‖ ≤ 2 * J)
        (_report : ∀ w a t, a + L₀ < t → Z w t ≠ Z w (a + L₀) → failure w a t),
      let H := ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊
      let n := ⌈(m : ℝ) ^ (0.003 : ℝ)⌉₊
      let q := 1 - (m : ℝ) ^ (-0.001 : ℝ)
      (∀ w ∈ premise, ∀ begin, begin + H ≤ kill w → ∃ t, begin ≤ t ∧ t < begin + H ∧ ready w t) →
      (∀ j < n, ∀ w,
        let τ := fun v => retryStartTick (ready v) (failure v) (kill v) j
        let H' := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}
        τ w < kill w → μ H' ≠ 0 →
        (ProbabilityTheory.cond μ H')
          {v | retryFailureTick (failure v) (kill v) (τ v) < kill v} ≤ ENNReal.ofReal q) →
      μ.real (premise ∩ {w | ∃ t ≤ kill w, (m : ℝ) ^ (0.05 : ℝ) < ‖Z w t‖}) ≤ (m : ℝ) ^ (-450 : ℝ) := by
  filter_upwards [retryErrorBudget J J0 L₀, retryPolynomialFailure, eventually_ge_atTop 1]
    with m budget tail hm
  intro d A _ _ _ M μ _ Z ready failure kill kStop killBound readyKnown failKnown premise same step
    report H n q windows trial
  let error := {w | ∃ t ≤ kill w, (m : ℝ) ^ (0.05 : ℝ) < ‖Z w t‖}
  have sub : premise ∩ error ⊆ {v | retryFailureTick (failure v) (kill v)
      (retryStartTick (ready v) (failure v) (kill v) (n - 1)) < kill v} := by
    intro w hw
    by_contra absent
    have no : kill w ≤ retryFailureTick (failure w) (kill w)
        (retryStartTick (ready w) (failure w) (kill w) (n - 1)) := le_of_not_gt absent
    have few := le_antisymm (retryFailure_bounded (failure w) (kill w) _) no
    obtain ⟨t, ht, h⟩ := hw.2
    have err := retryScheduleError (Z w) (ready w) (failure w) (kill w) H L₀ (n - 1) J J0
      (windows w hw.1) (step w) (report w) few t ht
    rw [same w, sub_zero] at err
    have cast : ((n - 1 : ℕ) : ℝ) + 1 ≤ 1 + (n : ℝ) := by
      have l : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      linarith
    have er := err.trans (mul_le_mul_of_nonneg_left cast (by positivity :
      0 ≤ 2 * J * ((H : ℝ) + L₀ + 1)))
    exact not_le_of_gt h (er.trans budget.le)
  exact (retryJointWindowFailure μ ready failure kill kStop killBound readyKnown failKnown
    m hm premise error trial sub).trans tail

/-! ## 3. Arithmetic -/

theorem tail_sum_le {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ^ (-450 : ℝ) + (m : ℝ) ^ (-1000 : ℝ) + (m : ℝ) ^ (-300 : ℝ) ≤ 1 / (m : ℝ) ^ 200 := by
  have hx : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : (0 : ℝ) ≤ m := by linarith
  have hx1 : (1 : ℝ) ≤ m := by linarith
  have conv : ∀ k : ℕ, (m : ℝ) ^ (-(k : ℝ)) = 1 / (m : ℝ) ^ k := fun k => by
    rw [Real.rpow_neg hx0, Real.rpow_natCast, one_div]
  have e450 : (m : ℝ) ^ (-450 : ℝ) = 1 / (m : ℝ) ^ 450 := by simpa using conv 450
  have e1000 : (m : ℝ) ^ (-1000 : ℝ) = 1 / (m : ℝ) ^ 1000 := by simpa using conv 1000
  have e300 : (m : ℝ) ^ (-300 : ℝ) = 1 / (m : ℝ) ^ 300 := by simpa using conv 300
  have pos300 : (0 : ℝ) < (m : ℝ) ^ 300 := pow_pos (by linarith) 300
  have h450 : 1 / (m : ℝ) ^ 450 ≤ 1 / (m : ℝ) ^ 300 :=
    one_div_le_one_div_of_le pos300 (pow_le_pow_right₀ hx1 (by norm_num))
  have h1000 : 1 / (m : ℝ) ^ 1000 ≤ 1 / (m : ℝ) ^ 300 :=
    one_div_le_one_div_of_le pos300 (pow_le_pow_right₀ hx1 (by norm_num))
  have hsplit : 1 / (m : ℝ) ^ 300 = 1 / (m : ℝ) ^ 200 * (1 / (m : ℝ) ^ 100) := by ring
  have h3 : (3 : ℝ) ≤ (m : ℝ) ^ 100 := by
    have : (2 : ℝ) ^ 100 ≤ (m : ℝ) ^ 100 := pow_le_pow_left₀ (by norm_num) hx 100
    have h2 : (3 : ℝ) ≤ 2 ^ 100 := by norm_num
    linarith
  have hsmall : 1 / (m : ℝ) ^ 100 ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) h3
  have hpos : 0 ≤ 1 / (m : ℝ) ^ 200 := div_nonneg zero_le_one (pow_nonneg hx0 _)
  rw [e450, e1000, e300]
  rw [hsplit] at h450 h1000
  nlinarith [mul_le_mul_of_nonneg_left hsmall hpos]

/-! ## 4. Real-valued measure helpers -/

theorem real_mono' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S T : Set Ω} (h : S ⊆ T) : μ.real S ≤ μ.real T := by
  simp only [measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

theorem real_union_le' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S T : Set Ω) : μ.real (S ∪ T) ≤ μ.real S + μ.real T := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (measure_union_le S T)

/-! ## 5. The assembly -/

set_option maxHeartbeats 1000000 in
/-- **The splice step on the joint good-window event.**  For all large `m` (threshold depending only
on `J`, `L₀`): if the continuation windows have `≥ .65 H` ready ticks and the fresh windows `≥ .70 H`
ready ticks in every `H`-window before the stop, the retry attempts fail conditionally with
probability at most `1 - m^{-.001}` at every observed start, the displacement-discrepancy event is
contained in "a window event fails, or the joint event holds and the retry error exceeds `m^.05`",
and the two window events fail with probabilities at most `m^{-300}` and `m^{-1000}`, then the
discrepancy event has probability at most `m^{-200}`. -/
theorem splice_probability (J : ℝ) (J0 : 0 ≤ J) (L₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      ∀ (d : ℕ) (A : Type u) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        (μ : Measure (Fin m → A)) [IsProbabilityMeasure μ]
        (Z : (Fin m → A) → ℕ → Cell d)
        (readyC readyF : (Fin m → A) → ℕ → Prop) (failure : (Fin m → A) → ℕ → ℕ → Prop)
        (kill : (Fin m → A) → ℕ) (_kStop : ProposalStoppingRule kill)
        (_killBound : ∀ w, kill w ≤ m)
        (_readyCKnown : ∀ t w v, (∀ i : Fin m, i.val < t → w i = v i) →
          (readyC w t ↔ readyC v t))
        (_readyFKnown : ∀ t w v, (∀ i : Fin m, i.val < t → w i = v i) →
          (readyF w t ↔ readyF v t))
        (_failKnown : ∀ s t w v, (∀ i : Fin m, i.val < t → w i = v i) →
          (failure w s t ↔ failure v s t))
        (Cont Fresh Bad : Set (Fin m → A))
        (_same : ∀ w, Z w 0 = 0)
        (_step : ∀ w t, t < kill w → ‖Z w (t + 1) - Z w t‖ ≤ 2 * J)
        (_report : ∀ w a t, a + L₀ < t → Z w t ≠ Z w (a + L₀) → failure w a t)
        (_contWin : ∀ w ∈ Cont ∩ Fresh, ∀ b, b + ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊ ≤ kill w →
          (13 : ℝ) / 20 * ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊ ≤
            rc (readyC w) b ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊)
        (_freshWin : ∀ w ∈ Cont ∩ Fresh, ∀ b, b + ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊ ≤ kill w →
          (7 : ℝ) / 10 * ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊ ≤
            rc (readyF w) b ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊)
        (_trial : ∀ j < ⌈(m : ℝ) ^ (0.003 : ℝ)⌉₊, ∀ w,
          let τ := fun v => retryStartTick (fun t => readyC v t ∧ readyF v t) (failure v) (kill v) j
          let H' := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}
          τ w < kill w → μ H' ≠ 0 →
          (ProbabilityTheory.cond μ H')
            {v | retryFailureTick (failure v) (kill v) (τ v) < kill v} ≤
              ENNReal.ofReal (1 - (m : ℝ) ^ (-0.001 : ℝ)))
        (_bridge : Bad ⊆ Contᶜ ∪ Freshᶜ ∪
          ((Cont ∩ Fresh) ∩ {w | ∃ t ≤ kill w, (m : ℝ) ^ (0.05 : ℝ) < ‖Z w t‖}))
        (_hCont : μ.real Contᶜ ≤ (m : ℝ) ^ (-300 : ℝ))
        (_hFresh : μ.real Freshᶜ ≤ (m : ℝ) ^ (-1000 : ℝ)),
        μ.real Bad ≤ 1 / (m : ℝ) ^ 200 := by
  filter_upwards [retry_uniform.{u} J J0 L₀, eventually_ge_atTop 2] with m hret hm2
  intro d A _ _ _ μ _ Z readyC readyF failure kill kStop killBound readyCKnown readyFKnown failKnown
    Cont Fresh Bad same step report contWin freshWin trial bridge hCont hFresh
  have hH : 0 < ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊ := by
    apply Nat.ceil_pos.2
    exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m)) _
  have win := usable_window_input kill readyC readyF (Cont ∩ Fresh)
    ⌈(m : ℝ) ^ (0.035 : ℝ)⌉₊ hH contWin freshWin
  have readyKnown : ∀ t w v, (∀ i : Fin m, i.val < t → w i = v i) →
      ((fun w t => readyC w t ∧ readyF w t) w t ↔ (fun w t => readyC w t ∧ readyF w t) v t) :=
    fun t w v hwv => and_congr (readyCKnown t w v hwv) (readyFKnown t w v hwv)
  have key := hret d A m μ Z (fun w t => readyC w t ∧ readyF w t) failure kill kStop killBound
    readyKnown failKnown (Cont ∩ Fresh) same step report win trial
  have hbad : μ.real Bad ≤ μ.real Contᶜ + μ.real Freshᶜ +
      μ.real ((Cont ∩ Fresh) ∩ {w | ∃ t ≤ kill w, (m : ℝ) ^ (0.05 : ℝ) < ‖Z w t‖}) := by
    refine (real_mono' μ bridge).trans ?_
    refine (real_union_le' μ _ _).trans ?_
    have := real_union_le' μ Contᶜ Freshᶜ
    linarith
  have hsum := tail_sum_le hm2
  linarith

/-! ## 6. Export in the form of `FullBad` and `Splices` -/

/-- **`hSstep`-shaped export.**  Let `m₀` be a threshold.  Suppose the `FullBad` bound
`(words ν m).real (FullBad T s i m) ≤ 1/m^200` holds for the small lengths `2 ≤ m < m₀` (the
first-mismatch input `hS0` of `ControllerInductionOrder`) and for every `s`, `1 ≤ i ≤ m`,
`m₀ ≤ m ≤ N` (supplied by `splice_probability` on the actual coupling, with its inputs `trial`,
`hCont`, `hFresh`, `bridge`).  Then `Splices T ν N` holds in full: the cut `i = 0` is exact
(`fullBad_zero`). -/
theorem splices_of_retry {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (N m₀ : ℕ)
    (small : ∀ (s : I) (m i : ℕ), i ≤ m → 2 ≤ m → m < m₀ → m ≤ N →
      (words ν m).real (FullBad T s i m) ≤ 1 / (m : ℝ) ^ 200)
    (large : ∀ (s : I) (m i : ℕ), 1 ≤ i → i ≤ m → m₀ ≤ m → m ≤ N →
      (words ν m).real (FullBad T s i m) ≤ 1 / (m : ℝ) ^ 200) :
    Splices T ν N := by
  unfold Splices
  intro s m i him hm2 hmN
  by_cases hi : i = 0
  · subst hi
    rw [fullBad_zero, measureReal_def, measure_empty, ENNReal.toReal_zero]
    positivity
  · by_cases hm : m < m₀
    · exact small s m i him hm2 hm hmN
    · exact large s m i (Nat.one_le_iff_ne_zero.2 hi) him (not_lt.1 hm) hmN

#print axioms ORRW.Theorem11.Coupling.fullBad_zero
#print axioms ORRW.Theorem11.Coupling.extension_prefix_law
#print axioms ORRW.Theorem11.Coupling.suffix_block_law
#print axioms ORRW.Theorem11.Coupling.retry_uniform
#print axioms ORRW.Theorem11.Coupling.tail_sum_le
#print axioms ORRW.Theorem11.Coupling.splice_probability
#print axioms ORRW.Theorem11.Coupling.splices_of_retry

end ORRW.Theorem11.Coupling
