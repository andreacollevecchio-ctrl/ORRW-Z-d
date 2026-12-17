import RecordedContinuationWindows
import RecordedAnnulusPadding
import ControllerGreenStep

/-!
# Entrance-weighted recorded comparison (Task 49, `EntranceFailure`)

This module derives the entrance-weighted comparison from its controller input.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

section AtomCopy
open ProposalArrays PathMaximum TypeSynchronization
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L
local notation "State" => Cell d × I × Marks (Cell d) I

/-- Copy of `recorded_atom_probability` with the start type `i` and the centre `x` moved
after the eventual threshold in `b`. The proof is unchanged: its filter list never used them.
Actual joint probability at an observed cut. Inputs are the one-attempt
synchronization/Green estimate and the per-centre ordinary test estimate. The
continuation window premise is retained inside the bounded event. -/
theorem recorded_atom_probability_uniform_law [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (B K J C P c α : ℝ) (L₀ : ℕ) (lab : I → L)
    (hK : 0 ≤ K) (hJ : 0≤J) (hStep : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ J)
    (hC : 0≤C) (hP : 2*(1000+(d:ℝ)) < P) (hc : 0<c) (hα : α ≤ 0.0005) :
    ∀ᶠ b : ℕ in atTop, ∀ (ν : Measure Row) [IsProbabilityMeasure ν] (i : I) (x : Cell d) (cap N : ℕ) (τ : (Fin N → Row) → ℕ), ProposalStoppingRule τ →
      ∀ (w₀ : Fin N → Row) (fit : τ w₀ + b^2 ≤ N),
      let p := (List.ofFn w₀).take (τ w₀)
      let s := recordedState T i p p.length
      let ready := jointUsable T i b B K p
      let fail := recordedAttempt T s lab L₀ (m := b^2)
      let kill := recordedKill T i x cap b p (m := b^2)
      let μ := iid ν (b^2)
      (∀ k < ⌈((b^2:ℕ):ℝ)^(0.003:ℝ)⌉₊, ∀ w : Fin (b^2) → Row,
        let a := fun v => retryStartTick (ready v) (fail v) (kill v) k
        let H := stoppedProposalHistory a ⁻¹' {stoppedProposalHistory a w}
        a w < kill w → μ H ≠ 0 → c*Real.exp (-(α*Real.log (b^2:ℕ))) ≤
          (ProbabilityTheory.cond μ H).real (successfulAttempt T s lab L₀ a kill)) →
      ∀ U : Finset (Cell d), (U.card:ℝ) ≤ C*(((b^2:ℕ):ℝ)+1)^d →
      (∀ v : Fin (b^2) → Row, ∀ t ≤ b^2, pos T s.2.1 (List.ofFn v) t ∈ U) →
      (∀ u ∈ U, μ.real (freshCentreBad T s.2.1 K (b^2) u) ≤ (freshB (b^2):ℝ)^(-P)) →
      let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
      let read := proposalSuffix (A := Row) (τ w₀) (b^2) fit
      (iid ν N).real (S ∩ (recordedStartFail T i x b cap τ ∩ read ⁻¹' contWindows T i x b cap B p)) ≤
        (b:ℝ)^(-200:ℝ) * (iid ν N).real S := by
  have sq : Tendsto (fun b : ℕ => b^2) atTop atTop := tendsto_pow_atTop (by decide)
  have rate := retryTrialRateFromLog c α 1 hc (by simpa using hα)
  filter_upwards [ORRW.RecordedScaleComparison.observed_retry_atom_uniform (A := Row) (ι := Cell d) d J C P hJ hC hP L₀,
    sq.eventually rate,sq.eventually (fresh_potential_log K hK), sq.eventually fresh_tiling_scale,
    sq.eventually (eventually_ge_atTop 1600), eventually_ge_atTop 2] with b atom rate far tile big hb
  intro ν _ i x cap N τ stop w₀ fit p s ready fail kill μ chance U card coverage perCentre S read
  let m := b^2
  let bad := freshCentreBad T s.2.1 K m
  let Good := contWindows T i x b cap B p
  let premise := Good ∩ (⋃ u ∈ U, bad u)ᶜ
  have fb : 0 < freshB (b^2) := by
    have g := freshB_ge big
    have g' : 0 < Real.sqrt ((b^2:ℕ):ℝ)/40 := by positivity
    exact_mod_cast lt_of_lt_of_le g' g
  have fh : 0 < freshh (freshB (b^2)) := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast fb) _)
  have hH : 0 < freshH m := by unfold freshH; apply Nat.ceil_pos.mpr; positivity
  apply atom ν N τ stop w₀ fit (fun v t => recordedOffset T s (List.ofFn v) t)
    ready fail kill (recordedKill_stop _ _ _ _ _ _ _) (recordedKill_le _ _ _ _ _ _) _
    (recordedAttempt_known _ _ _ _ _) premise _ _ _ _ _ U bad card perCentre
    (recordedStartFail T i x b cap τ) (read ⁻¹' Good)
  · intro w hw
    have herr := recordedStartFail_on_atom T i x b cap (by omega) τ w₀ fit ⟨hw.1,hw.2.1⟩
    by_cases ob : read w ∈ ⋃ u ∈ U, bad u
    · exact Or.inr ob
    · exact Or.inl ⟨⟨hw.2.2,ob⟩,herr⟩
  · intro t w v known
    simp only [ready,jointUsable,proposalReadPrefix_eq t w v known]
  · intro w
    simp [recordedOffset,pos,run]
  · intro w t ht
    exact recordedOffset_step _ _ _ hStep _ _ (ht.trans_le (recordedKill_le _ _ _ _ _ _ _))
  · intro w a t ha ne
    exact Or.inr ⟨ha,Or.inl ne⟩
  · apply usable_window_input kill _ _ premise _ hH
    · exact fun w hw => hw.1
    · intro w hw a ha
      apply recorded_fresh_windows _ _ b K w U fb fh tile far (coverage w) hw.2 a
      exact ha.trans (recordedKill_le _ _ _ _ _ _ _)
  · intro k hk w a H live mass
    let Q := ProbabilityTheory.cond μ H
    haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure mass
    apply rate Q _ _ (success_avoids_failure T s lab L₀ a kill)
    simpa using chance k hk w live mass

theorem recorded_atom_probability_unif [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (ν : Measure Row)
    [IsProbabilityMeasure ν] (B K J C P c α : ℝ) (L₀ : ℕ) (lab : I → L)
    (hK : 0 ≤ K) (hJ : 0≤J) (hStep : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ J)
    (hC : 0≤C) (hP : 2*(1000+(d:ℝ)) < P) (hc : 0<c) (hα : α ≤ 0.0005) :
    ∀ᶠ b : ℕ in atTop, ∀ (i : I) (x : Cell d) (cap N : ℕ) (τ : (Fin N → Row) → ℕ), ProposalStoppingRule τ →
      ∀ (w₀ : Fin N → Row) (fit : τ w₀ + b^2 ≤ N),
      let p := (List.ofFn w₀).take (τ w₀)
      let s := recordedState T i p p.length
      let ready := jointUsable T i b B K p
      let fail := recordedAttempt T s lab L₀ (m := b^2)
      let kill := recordedKill T i x cap b p (m := b^2)
      let μ := iid ν (b^2)
      (∀ k < ⌈((b^2:ℕ):ℝ)^(0.003:ℝ)⌉₊, ∀ w : Fin (b^2) → Row,
        let a := fun v => retryStartTick (ready v) (fail v) (kill v) k
        let H := stoppedProposalHistory a ⁻¹' {stoppedProposalHistory a w}
        a w < kill w → μ H ≠ 0 → c*Real.exp (-(α*Real.log (b^2:ℕ))) ≤
          (ProbabilityTheory.cond μ H).real (successfulAttempt T s lab L₀ a kill)) →
      ∀ U : Finset (Cell d), (U.card:ℝ) ≤ C*(((b^2:ℕ):ℝ)+1)^d →
      (∀ v : Fin (b^2) → Row, ∀ t ≤ b^2, pos T s.2.1 (List.ofFn v) t ∈ U) →
      (∀ u ∈ U, μ.real (freshCentreBad T s.2.1 K (b^2) u) ≤ (freshB (b^2):ℝ)^(-P)) →
      let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
      let read := proposalSuffix (A := Row) (τ w₀) (b^2) fit
      (iid ν N).real (S ∩ (recordedStartFail T i x b cap τ ∩ read ⁻¹' contWindows T i x b cap B p)) ≤
        (b:ℝ)^(-200:ℝ) * (iid ν N).real S := by
  filter_upwards [recorded_atom_probability_uniform_law T B K J C P c α L₀ lab hK hJ hStep hC hP hc hα] with b hb
  exact hb ν

end AtomCopy

section Main
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

/-! ## 1. The entrance-weighted sum over starts

`comparison_C_of_observed_starts` bounds the union of the start failures by
`j^(-400) + m j^(-200)`. Here every term carries the entrance event `Enter`: the window
exception is charged once, as a fraction `j^(-400)` of `Enter`, and every observed-history
atom of a start contributes `j^(-200)` times its own mass inside `Enter`. -/

theorem entrance_weighted_comparison {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (j m : ℕ) (Fail : ℕ → Set Ω) (Good Enter : Set Ω)
    (ι : ℕ → Type*) [∀ k, Countable (ι k)] (A : ∀ k, ι k → Set Ω)
    (hm : ∀ k < m, ∀ i, MeasurableSet (A k i))
    (hd : ∀ k < m, Pairwise (Function.onFun Disjoint (A k)))
    (hB : ∀ k < m, MeasurableSet (Fail k ∩ Good))
    (hcover : ∀ k < m, Fail k ∩ Good ⊆ ⋃ i, A k i)
    (hEnter : MeasurableSet Enter) (hsub : ∀ k < m, Fail k ⊆ Enter)
    (hGood : μ.real (Goodᶜ ∩ Enter) ≤ (j : ℝ) ^ (-400 : ℝ) * μ.real Enter)
    (hatom : ∀ k < m, ∀ i, μ.real (A k i ∩ (Fail k ∩ Good)) ≤
      (j : ℝ) ^ (-200 : ℝ) * μ.real (A k i ∩ Enter)) :
    μ.real (⋃ k ∈ Finset.range m, Fail k) ≤
      ((j : ℝ) ^ (-400 : ℝ) + (m : ℝ) * (j : ℝ) ^ (-200 : ℝ)) * μ.real Enter := by
  have hε : (0:ℝ) ≤ (j:ℝ)^(-200:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have start : ∀ k < m, μ.real (Fail k ∩ Good) ≤ (j:ℝ)^(-200:ℝ) * μ.real Enter := by
    intro k hk
    have hdisj : Pairwise (Function.onFun Disjoint fun i => A k i ∩ Enter) := fun i i' hii =>
      Set.disjoint_left.2 fun y hy hy' => Set.disjoint_left.1 (hd k hk hii) hy.1 hy'.1
    have h1 : ∀ i, μ ((A k i ∩ Enter) ∩ (Fail k ∩ Good)) ≤
        ENNReal.ofReal ((j:ℝ)^(-200:ℝ)) * μ (A k i ∩ Enter) := by
      intro i
      have e : (A k i ∩ Enter) ∩ (Fail k ∩ Good) = A k i ∩ (Fail k ∩ Good) := by
        ext y
        constructor
        · rintro ⟨⟨hy1, _⟩, hy2⟩
          exact ⟨hy1, hy2⟩
        · rintro ⟨hy1, hy2⟩
          exact ⟨⟨hy1, hsub k hk hy2.1⟩, hy2⟩
      rw [e]
      have h := hatom k hk i
      calc μ (A k i ∩ (Fail k ∩ Good))
          = ENNReal.ofReal (μ.real (A k i ∩ (Fail k ∩ Good))) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal ((j:ℝ)^(-200:ℝ) * μ.real (A k i ∩ Enter)) :=
            ENNReal.ofReal_le_ofReal h
        _ = ENNReal.ofReal ((j:ℝ)^(-200:ℝ)) * μ (A k i ∩ Enter) := by
            rw [ENNReal.ofReal_mul hε, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have h2 := ORRW.RecordedScaleComparison.average_over_atoms μ (fun i => A k i ∩ Enter)
      (fun i => (hm k hk i).inter hEnter) hdisj (Fail k ∩ Good) (hB k hk)
      (ENNReal.ofReal ((j:ℝ)^(-200:ℝ))) h1
    have h3 : μ (Fail k ∩ Good) ≤ ENNReal.ofReal ((j:ℝ)^(-200:ℝ)) * μ Enter := by
      refine le_trans (measure_mono ?_) (h2.trans ?_)
      · intro y hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover k hk hy)
        exact ⟨Set.mem_iUnion.2 ⟨i, hi, hsub k hk hy.1⟩, hy⟩
      · exact mul_le_mul_left' (measure_mono (Set.iUnion_subset fun i => Set.inter_subset_right)) _
    have h4 : (μ (Fail k ∩ Good)).toReal ≤ (ENNReal.ofReal ((j:ℝ)^(-200:ℝ)) * μ Enter).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε] at h4
    exact h4
  have hsubset : (⋃ k ∈ Finset.range m, Fail k) ⊆
      (Goodᶜ ∩ Enter) ∪ ⋃ k ∈ Finset.range m, (Fail k ∩ Good) := by
    intro y hy
    obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.1 hy
    by_cases hg : y ∈ Good
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨k, hk, hyk, hg⟩)
    · exact Or.inl ⟨hg, hsub k (Finset.mem_range.1 hk) hyk⟩
  have h1 := (ORRW.RecordedScaleComparison.real_mono''' μ hsubset).trans
    (ORRW.RecordedScaleComparison.real_union_le''' μ _ _)
  have h2 := ORRW.RecordedScaleComparison.real_biUnion_le' μ m (fun k => Fail k ∩ Good)
    ((j:ℝ)^(-200:ℝ) * μ.real Enter) start
  have e : ((j:ℝ)^(-400:ℝ) + (m:ℝ) * (j:ℝ)^(-200:ℝ)) * μ.real Enter =
      (j:ℝ)^(-400:ℝ) * μ.real Enter + (m:ℝ) * ((j:ℝ)^(-200:ℝ) * μ.real Enter) := by ring
  rw [e]
  linarith

/-! ## 2. The entrance event and its stopping behaviour -/

/-- The walk enters the closed `r`-ball about `x` strictly before the clock `σ`. -/
def enterSet (T : Table (Cell d) I L) (i : I) (x : Cell d) {N : ℕ}
    (σ : (Fin N → Row) → ℕ) (r : ℝ) : Set (Fin N → Row) :=
  {w | ∃ t < σ w, ‖pos T i (List.ofFn w) t - x‖ ≤ r}

theorem mem_enterSet (T : Table (Cell d) I L) (i : I) (x : Cell d) {N : ℕ}
    (σ : (Fin N → Row) → ℕ) (r : ℝ) (w : Fin N → Row) :
    w ∈ enterSet T i x σ r ↔ ∃ t < σ w, ‖pos T i (List.ofFn w) t - x‖ ≤ r := Iff.rfl

theorem stop_le_iff {A : Type*} {N : ℕ} {τ : (Fin N → A) → ℕ} (stop : ProposalStoppingRule τ)
    {w v : Fin N → A} {t : ℕ} (same : ∀ j : Fin N, j.val < t → w j = v j) :
    τ w ≤ t ↔ τ v ≤ t := by
  constructor
  · intro h
    have e := stop w v (fun j hj => same j (lt_of_lt_of_le hj h))
    omega
  · intro h
    have e := stop v w (fun j hj => (same j (lt_of_lt_of_le hj h)).symm)
    omega

/-- Two words in the same observed-history atom agree on the rows read before the cut. -/
theorem atom_rows {A : Type*} {N : ℕ} (τ : (Fin N → A) → ℕ) (stop : ProposalStoppingRule τ)
    (w₀ w : Fin N → A) (hk : τ w₀ ≤ N)
    (hw : stoppedProposalHistory τ w = stoppedProposalHistory τ w₀) :
    τ w = τ w₀ ∧ ∀ j : Fin N, j.val < τ w₀ → w j = w₀ j := by
  have e := stoppedHistoryAtom τ stop w₀ hk
  have hmem : w ∈ stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀} := hw
  rw [e] at hmem
  have rows : proposalPrefix (τ w₀) hk w = proposalPrefix (τ w₀) hk w₀ := hmem
  exact ⟨congrArg Prod.fst hw, fun j hj => congrFun rows ⟨j.val, hj⟩⟩

theorem pos_norm_observed {M : ℕ} (T : Table (Cell d) I L) (i : I) (x : Cell d) (t : ℕ)
    (w v : Fin M → Row) (h : ∀ j : Fin M, j.val < t → w j = v j) :
    ‖pos T i (List.ofFn w) t - x‖ = ‖pos T i (List.ofFn v) t - x‖ := by
  unfold pos
  rw [proposalReadPrefix_eq t w v h]

theorem suffix_at_eqE {A : Type*} {N m s t : ℕ} (w : Fin N → A)
    (hs : s+m ≤ N) (ht : t+m ≤ N) (e : s=t) :
    proposalSuffix s m hs w = proposalSuffix t m ht w := by
  subst t
  rfl

theorem proposalSigma_le {M : ℕ} (T : Table (Cell d) I L) (i : I) (x : Cell d) (n : ℕ)
    (act : Finset ℕ) (cap : ℕ → ℕ) (fail : ℕ → List Row → Prop) (w : Fin M → Row) :
    proposalSigma T i x n act cap fail w ≤ n+1 := by
  unfold proposalSigma radialControllerStop
  exact (firstRecordTick_spec _ _).1

/-- **Entrance is decided by the rows read before the cut.** If `w₁` is live at its cut `τ` (it is
inside the ball at `τ`) and enters before `σ`, then every word `w` that agrees with `w₁` before
`τ` also enters before `σ`: either `σ` has already stopped `w₁` (and `w`) before `τ`, and the same
entrance tick works, or neither is stopped by `τ` and the cut itself is an entrance tick. -/
theorem enter_transfer {M : ℕ} {A : Type*} (σ : (Fin M → A) → ℕ) (hσ : ProposalStoppingRule σ)
    (R : (Fin M → A) → ℕ → ℝ)
    (obs : ∀ t w v, (∀ j : Fin M, j.val < t → w j = v j) → R w t = R v t)
    (r : ℝ) (τ : ℕ) (w₁ w : Fin M → A)
    (same : ∀ j : Fin M, j.val < τ → w j = w₁ j) (visit : R w₁ τ ≤ r)
    (en : ∃ t < σ w₁, R w₁ t ≤ r) : ∃ t < σ w, R w t ≤ r := by
  by_cases hs : σ w₁ ≤ τ
  · obtain ⟨t, ht, hr⟩ := en
    have hsw : σ w = σ w₁ := hσ w₁ w (fun j hj => (same j (lt_of_lt_of_le hj hs)).symm)
    refine ⟨t, by omega, ?_⟩
    rw [obs t w w₁ (fun j hj => same j (by omega))]
    exact hr
  · have hsw : ¬ σ w ≤ τ := fun h => hs ((stop_le_iff hσ same).1 h)
    refine ⟨τ, not_le.mp hsw, ?_⟩
    rw [obs τ w w₁ same]
    exact visit

/-! ## 4. The entrance-weighted recorded comparison -/

set_option maxHeartbeats 800000 in
/-- **Entrance-weighted recorded comparison (padded word, any clock `σ`).**
`σ` is a stopping rule with `σ ≤ n+1`; `Enter` is "the walk is in the closed `4b`-ball about `x`
strictly before `σ`". The window exception is hypothesised only inside `Enter`, as a fraction
`b^(-400)` of `Enter`; the retry estimates are the checked local inputs at each observed start. -/
theorem recorded_comparison_weighted_uniform [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (B K J C P c α : ℝ) (L₀ : ℕ) (lab : I → L)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (step : ∀ r z, ‖(tick T r z).1 - z.1‖ ≤ J)
    (hC : 0 ≤ C) (hP : 2*(1000+(d:ℝ)) < P) (hc : 0 < c) (hα : α ≤ 0.0005) :
    ∀ᶠ b : ℕ in atTop, ∀ (ν : Measure Row) [IsProbabilityMeasure ν] (i : I) (x : Cell d) (cap : ℕ → ℕ) (n N : ℕ) (pad : n+1+b^2 ≤ N)
      (σ : (Fin N → Row) → ℕ), ProposalStoppingRule σ → (∀ w, σ w ≤ n+1) →
      (∀ k < cap b, ∀ w : Fin N → Row, let t := recordedStart T i x b n k w
        t ≤ n → RecordedLocalInputs T i ν x B K C P c α L₀ lab (cap b) b ((List.ofFn w).take t)) →
      (iid ν N).real ((recordedWindows T i x B (cap b) b n N pad)ᶜ ∩
          enterSet T i x σ (4*(b:ℝ))) ≤
        (b:ℝ)^(-400:ℝ) * (iid ν N).real (enterSet T i x σ (4*(b:ℝ))) →
      (iid ν N).real {w | ∃ t < σ w, recordedFailure T i x cap b ((List.ofFn w).take t)} ≤
        ((b:ℝ)^(-400:ℝ) + (cap b:ℝ)*(b:ℝ)^(-200:ℝ)) *
          (iid ν N).real (enterSet T i x σ (4*(b:ℝ))) := by
  filter_upwards [recorded_atom_probability_uniform_law T B K J C P c α L₀ lab hK hJ step hC hP hc hα]
    with b atom
  intro ν _ i x cap n N pad σ hσ hσle inputs goodCost
  specialize atom ν
  have hnN : n ≤ N := by omega
  let τ := fun k => recordedStart T i x b n k (N := N)
  let hist := fun k => stoppedProposalHistory (τ k)
  let A := fun k (u : Set.range (hist k)) => hist k ⁻¹' {u.val}
  let F := fun k => {w | τ k w ≤ n} ∩ recordedStartFail T i x b (cap b) (τ k)
  let G := recordedWindows T i x B (cap b) b n N pad
  let En := enterSet T i x σ (4*(b:ℝ))
  let Fl := fun k => F k ∩ En
  have inEn : ∀ w : Fin N → Row,
      (∃ t < σ w, recordedFailure T i x cap b ((List.ofFn w).take t)) → w ∈ En := by
    rintro w ⟨t, hts, k, hk⟩
    have ht : t ≤ n := by have := hσle w; omega
    let p := List.ofFn w
    have len : (p.take t).length = t := by simp [p, min_eq_left (ht.trans hnN)]
    have cut : k ≤ t := hk.1.trans len.le
    have flag : recordedAt T i x (cap b) b k (p.take (k+(t-k))) := by
      have e : k+(t-k) = t := by omega
      rw [e]
      exact hk
    have args := (recordedAt_iff T i x p (cap b) b k (t-k)
      (by show k+(t-k) ≤ (List.ofFn w).length; rw [List.length_ofFn]; omega)).1 flag
    have h1 : ‖(recordedState T i p k).1 - x‖ ≤ (b:ℝ)/4 := args.2.1
    have h2 : pos T i p k = (recordedState T i p k).1 := rfl
    refine (mem_enterSet T i x σ (4*(b:ℝ)) w).2 ⟨k, by omega, ?_⟩
    change ‖pos T i p k - x‖ ≤ 4*(b:ℝ)
    rw [h2]
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have cover : {w : Fin N → Row | ∃ t < σ w, recordedFailure T i x cap b ((List.ofFn w).take t)} ⊆
      ⋃ k ∈ Finset.range (cap b), Fl k := by
    intro w hw
    obtain ⟨t, hts, hfail⟩ := hw
    have ht : t ≤ n := by have := hσle w; omega
    have hmem : w ∈ failureBy T i x cap b n := ⟨t, ht, hfail⟩
    have hc' := failureBy_cover T i x cap b n N hnN hmem
    obtain ⟨k, hk, hkw⟩ := Set.mem_iUnion₂.1 hc'
    exact Set.mem_iUnion₂.2 ⟨k, hk, hkw, inEn w ⟨t, hts, hfail⟩⟩
  refine (measureReal_mono (μ := iid ν N) cover).trans
    (entrance_weighted_comparison (iid ν N) b (cap b) Fl G En _ A
      (fun _ _ _ => (Set.to_countable _).measurableSet) ?_
      (fun _ _ => (Set.to_countable _).measurableSet) ?_
      (Set.to_countable _).measurableSet (fun k _ w hw => hw.2) goodCost ?_)
  · intro k hk u v ne
    exact Set.disjoint_left.mpr fun w hu hv =>
      ne (Subtype.ext ((show hist k w = u.val from hu).symm.trans hv))
  · intro k hk w _
    exact Set.mem_iUnion.mpr ⟨⟨hist k w, ⟨w, rfl⟩⟩, rfl⟩
  · rintro k hk ⟨_, w₀, rfl⟩
    let S := hist k ⁻¹' {hist k w₀}
    change (iid ν N).real (S ∩ (Fl k ∩ G)) ≤ (b:ℝ)^(-200:ℝ) * (iid ν N).real (S ∩ En)
    by_cases emp : S ∩ (Fl k ∩ G) = ∅
    · rw [emp, measureReal_empty]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) measureReal_nonneg
    · obtain ⟨w₁, hw₁S, ⟨⟨hw₁live, hw₁fail⟩, hw₁En⟩, hw₁G⟩ := Set.nonempty_iff_ne_empty.2 emp
      have stopτ : ProposalStoppingRule (τ k) := visitTime_stop _ _ _ _
      have e1 : τ k w₁ = τ k w₀ := congrArg Prod.fst (show hist k w₁ = hist k w₀ from hw₁S)
      have live : τ k w₀ ≤ n := by
        have h' : τ k w₁ ≤ n := hw₁live
        omega
      have fit : τ k w₀ + b^2 ≤ N := by omega
      have hk0 : τ k w₀ ≤ N := by omega
      have rows₁ := (atom_rows (τ k) stopτ w₀ w₁ hk0 (show hist k w₁ = hist k w₀ from hw₁S)).2
      have hlt : recordedStart T i x b n k w₁ < n + 1 := by
        have h' : τ k w₁ ≤ n := hw₁live
        change τ k w₁ < n + 1
        omega
      have hit := ORRW.ParentWindowVisitBound.visitTime_hits (recordedHit T i x b) (n+1) k
        (List.ofFn w₁) hlt
      have hcut : ‖pos T i (List.ofFn w₁) (τ k w₁) - x‖ ≤ (b:ℝ)/4 := hit
      have hSEn : S ⊆ En := by
        intro w hw
        have rowsw := (atom_rows (τ k) stopτ w₀ w hk0 (show hist k w = hist k w₀ from hw)).2
        have same : ∀ j : Fin N, j.val < τ k w₀ → w j = w₁ j :=
          fun j hj => (rowsw j hj).trans (rows₁ j hj).symm
        have visit : ‖pos T i (List.ofFn w₁) (τ k w₀) - x‖ ≤ 4*(b:ℝ) := by
          rw [← e1]
          linarith [Nat.cast_nonneg (α := ℝ) b]
        exact (mem_enterSet T i x σ (4*(b:ℝ)) w).2
          (enter_transfer σ hσ (fun v t => ‖pos T i (List.ofFn v) t - x‖)
            (fun t u v h => pos_norm_observed T i x t u v h) (4*(b:ℝ)) (τ k w₀) w₁ w same visit
            ((mem_enterSet T i x σ (4*(b:ℝ)) w₁).1 hw₁En))
      have eq : S ∩ En = S := Set.inter_eq_left.2 hSEn
      rw [eq]
      obtain ⟨chance, U, card, sites, bad⟩ := inputs k hk w₀ live
      have bound := atom i x (cap b) N (τ k) stopτ w₀ fit chance U card sites bad
      refine le_trans ?_ bound
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro w ⟨hw, ⟨⟨hwLive, hwFail⟩, -⟩, hwGood⟩
      refine ⟨hw, hwFail, ?_⟩
      have gw := hwGood k hk hwLive
      have tim : τ k w = τ k w₀ := congrArg Prod.fst (show hist k w = hist k w₀ from hw)
      have eq' := congrArg Prod.snd (show hist k w = hist k w₀ from hw)
      change (List.ofFn w).take (τ k w) = (List.ofFn w₀).take (τ k w₀) at eq'
      change proposalSuffix (τ k w) _ _ w ∈
        contWindows T i x b (cap b) B ((List.ofFn w).take (τ k w)) at gw
      rw [eq'] at gw
      have idRead := suffix_at_eqE w (Nat.le_trans (Nat.add_le_add_right (visitTime_le _ _ _ _) _)
        pad : τ k w + b^2 ≤ N) fit tim
      change proposalSuffix (τ k w₀) (b^2) fit w ∈
        contWindows T i x b (cap b) B ((List.ofFn w₀).take (τ k w₀))
      exact Set.mem_of_eq_of_mem idRead.symm gw


theorem recorded_comparison_weighted [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (ν : Measure Row)
    [IsProbabilityMeasure ν] (B K J C P c α : ℝ) (L₀ : ℕ) (lab : I → L)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (step : ∀ r z, ‖(tick T r z).1 - z.1‖ ≤ J)
    (hC : 0 ≤ C) (hP : 2*(1000+(d:ℝ)) < P) (hc : 0 < c) (hα : α ≤ 0.0005) :
    ∀ᶠ b : ℕ in atTop, ∀ (i : I) (x : Cell d) (cap : ℕ → ℕ) (n N : ℕ) (pad : n+1+b^2 ≤ N)
      (σ : (Fin N → Row) → ℕ), ProposalStoppingRule σ → (∀ w, σ w ≤ n+1) →
      (∀ k < cap b, ∀ w : Fin N → Row, let t := recordedStart T i x b n k w
        t ≤ n → RecordedLocalInputs T i ν x B K C P c α L₀ lab (cap b) b ((List.ofFn w).take t)) →
      (iid ν N).real ((recordedWindows T i x B (cap b) b n N pad)ᶜ ∩
          enterSet T i x σ (4*(b:ℝ))) ≤
        (b:ℝ)^(-400:ℝ) * (iid ν N).real (enterSet T i x σ (4*(b:ℝ))) →
      (iid ν N).real {w | ∃ t < σ w, recordedFailure T i x cap b ((List.ofFn w).take t)} ≤
        ((b:ℝ)^(-400:ℝ) + (cap b:ℝ)*(b:ℝ)^(-200:ℝ)) *
          (iid ν N).real (enterSet T i x σ (4*(b:ℝ))) := by
  filter_upwards [recorded_comparison_weighted_uniform T B K J C P c α L₀ lab hK hJ step hC hP hc hα] with b hb
  exact hb ν

/-! ## 5. The additional estimate, and the padding bridge -/

section Controller
variable [MeasurableSpace L]

/-- **The one additional estimate (entrance-weighted controller bound).**
The failure of the controller `D(b)` on the restricted record at centre `x`, *restricted to the
event that the walk enters the closed `4b`-ball before the clock `σ`*, has mass at most `b^(-Pc)`
times the mass of that entrance event.  `ChildEstimateAt` gives the same bound with the factor
`μ(Enter)` replaced by `1`; the weighted form follows from it by the stream decomposition of
`FreshChildPolicyLaw` (the entrance event is measurable in the exterior stream, and the policy form
of `ChildEstimateAt` covers every exterior history together with its marks), but that transport
is not proved here. -/
def EntranceWeightedController (T : Table (Cell d) I L) (i : I) (ν : Measure Row) (x : Cell d)
    (b N : ℕ) (Cw : Conc (Cell d)) (Pc : ℝ) (σ : (Fin N → Row) → ℕ) : Prop :=
  (iid ν N).real ({w | BeforeCapFail (flConc Cw (I := I)) (cpConc Cw (I := I))
      (childTrace (Metric.closedBall x (4*(b:ℝ))) (freshRecord T i N w))} ∩
        enterSet T i x σ (4*(b:ℝ))) ≤
    (b:ℝ)^(-Pc) * (iid ν N).real (enterSet T i x σ (4*(b:ℝ)))

/-- The window exception, charged inside the entrance event. -/
theorem window_weighted (ν : Measure Row) [IsProbabilityMeasure ν] (T : Table (Cell d) I L)
    (i : I) (x : Cell d) (B : ℝ) (b cap n N : ℕ) (pad : n+1+b^2 ≤ N) (Cw : Conc (Cell d))
    (hu : Cw.S.u = x) (hR : Cw.S.R = (b:ℝ)) (hρ : Cw.rho = 1/100) (hp : (3/4:ℝ) ≤ Cw.S.p)
    (hM : cap ≤ Cw.M) (hb : 1 ≤ b) (hh : Cw.S.h = freshh b)
    (htile : 15 * freshh b ≤ freshH (b^2))
    (hB : Cw.K * Real.log (b:ℝ) + (cap:ℝ) / ((b:ℝ)/200)^2 ≤ B * Real.log ((b^2:ℕ):ℝ))
    (Pc : ℝ) (hPc : 400 ≤ Pc) (σ : (Fin N → Row) → ℕ)
    (hctrl : EntranceWeightedController T i ν x b N Cw Pc σ) :
    (iid ν N).real ((recordedWindows T i x B cap b n N pad)ᶜ ∩ enterSet T i x σ (4*(b:ℝ))) ≤
      (b:ℝ)^(-400:ℝ) * (iid ν N).real (enterSet T i x σ (4*(b:ℝ))) := by
  unfold EntranceWeightedController at hctrl
  have sub := recordedWindows_compl_subset T i x B b cap n N pad Cw hu hR hρ hp hM hb hh htile hB
  have inc : (recordedWindows T i x B cap b n N pad)ᶜ ∩ enterSet T i x σ (4*(b:ℝ)) ⊆
      {w | BeforeCapFail (flConc Cw (I := I)) (cpConc Cw (I := I))
        (childTrace (Metric.closedBall x (4*(b:ℝ))) (freshRecord T i N w))} ∩
        enterSet T i x σ (4*(b:ℝ)) := Set.inter_subset_inter_left _ sub
  have rp : (b:ℝ)^(-Pc) ≤ (b:ℝ)^(-400:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb) (by linarith)
  exact (measureReal_mono inc).trans (hctrl.trans (mul_le_mul_of_nonneg_right rp measureReal_nonneg))

end Controller

theorem prefix_take_eq {M N : ℕ} (fit : M ≤ N) (w : Fin N → Row) {t : ℕ} (ht : t ≤ M) :
    (List.ofFn (proposalPrefix M fit w)).take t = (List.ofFn w).take t := by
  rw [prefixList, List.take_take, min_eq_left ht]

/-- Events read before `σ ≤ n+1` live on the first `M ≥ n+1` rows. -/
theorem preimage_event {M N : ℕ} (T : Table (Cell d) I L) (i : I) (x : Cell d) (n : ℕ)
    (act : Finset ℕ) (cap : ℕ → ℕ) (fail : ℕ → List Row → Prop) (fit : M ≤ N) (hn : n+1 ≤ M)
    (P : ℕ → List Row → Prop) :
    {w : Fin N → Row | ∃ t < proposalSigma T i x n act cap fail w, P t ((List.ofFn w).take t)} =
      proposalPrefix M fit ⁻¹'
        {v : Fin M → Row | ∃ t < proposalSigma T i x n act cap fail v,
          P t ((List.ofFn v).take t)} := by
  ext w
  have hs := sigma_prefix T i x n act cap fail fit (by omega : n ≤ M) w
  have hle := proposalSigma_le T i x n act cap fail w
  change (∃ t < proposalSigma T i x n act cap fail w, P t ((List.ofFn w).take t)) ↔
    ∃ t < proposalSigma T i x n act cap fail (proposalPrefix M fit w),
      P t ((List.ofFn (proposalPrefix M fit w)).take t)
  rw [hs]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [prefix_take_eq fit w (by omega : t ≤ M)]
    exact h
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [prefix_take_eq fit w (by omega : t ≤ M)] at h
    exact h

theorem enterSet_preimage {M N : ℕ} (T : Table (Cell d) I L) (i : I) (x : Cell d) (n : ℕ)
    (act : Finset ℕ) (cap : ℕ → ℕ) (fail : ℕ → List Row → Prop) (fit : M ≤ N) (hn : n+1 ≤ M)
    (r : ℝ) :
    enterSet T i x (fun w : Fin N → Row => proposalSigma T i x n act cap fail w) r =
      proposalPrefix M fit ⁻¹'
        enterSet T i x (fun v : Fin M → Row => proposalSigma T i x n act cap fail v) r :=
  preimage_event T i x n act cap fail fit hn (fun _ p => ‖(run T (0,i,∅) p).1 - x‖ ≤ r)

section Transfer
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

theorem real_of_preimage_eq (ν : Measure Row) [IsProbabilityMeasure ν] {M N : ℕ} (fit : M ≤ N)
    {SN : Set (Fin N → Row)} {SM : Set (Fin M → Row)} (h : SN = proposalPrefix M fit ⁻¹' SM) :
    (iid ν N).real SN = (iid ν M).real SM := by
  subst h
  have mp : MeasurePreserving (proposalPrefix (A := Rows I L) M fit) (iid ν N) (iid ν M) :=
    selectRows ν ⟨Fin.castLE fit, Fin.castLE_injective fit⟩
  unfold Measure.real
  rw [mp.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]

end Transfer

/-! ## 6. The rate and the cap comparison -/

theorem greenCap_le_visitCap {A Cv : ℝ} (h : A ≤ Cv) {b : ℕ} (hb : 1 ≤ b) : greenCap A b ≤ visitCap Cv b := by
  unfold greenCap visitCap
  apply Nat.ceil_mono
  have h0 : 0 ≤ (b:ℝ)^2 * Real.log b := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hb))
  calc A * (b:ℝ)^2 * Real.log b = A * ((b:ℝ)^2 * Real.log b) := by ring
    _ ≤ Cv * ((b:ℝ)^2 * Real.log b) := mul_le_mul_of_nonneg_right h h0
    _ = Cv * (b:ℝ)^2 * Real.log b := by ring

/-- `b^(-400) + greenCap A b * b^(-200) ≤ b^(-100)` for large `b`: this makes `Cf = 1`. -/
theorem eventually_entrance_rate (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ b : ℕ in atTop,
      (b:ℝ)^(-400:ℝ) + (greenCap A b : ℝ) * (b:ℝ)^(-200:ℝ) ≤ (b:ℝ)^(-100:ℝ) := by
  filter_upwards [eventually_ge_atTop (⌈A⌉₊ + 2)] with b hb
  have hbA : A + 2 ≤ (b:ℝ) := by
    have h1 : (⌈A⌉₊ : ℝ) + 2 ≤ b := by exact_mod_cast hb
    linarith [Nat.le_ceil A]
  have b1 : (1:ℝ) ≤ b := by linarith
  have bpos : (0:ℝ) < b := by linarith
  have hlog0 : 0 ≤ Real.log (b:ℝ) := Real.log_nonneg b1
  have hlogb : Real.log (b:ℝ) ≤ b := by
    have := Real.log_le_sub_one_of_pos bpos
    linarith
  have capR : (greenCap A b : ℝ) ≤ A * (b:ℝ)^2 * Real.log b + 1 := by
    unfold greenCap
    exact (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg hA (by positivity)) hlog0)).le
  have b3 : (1:ℝ) ≤ (b:ℝ)^3 := one_le_pow₀ b1
  have step1 : A * (b:ℝ)^2 * Real.log b ≤ A * (b:ℝ)^3 := by
    have h1 : (b:ℝ)^2 * Real.log b ≤ (b:ℝ)^3 := by
      have h2 := mul_le_mul_of_nonneg_left hlogb (by positivity : (0:ℝ) ≤ (b:ℝ)^2)
      have e : (b:ℝ)^2 * b = (b:ℝ)^3 := by ring
      linarith
    calc A * (b:ℝ)^2 * Real.log b = A * ((b:ℝ)^2 * Real.log b) := by ring
      _ ≤ A * (b:ℝ)^3 := mul_le_mul_of_nonneg_left h1 hA
  have step2 : (A + 2) * (b:ℝ)^3 ≤ (b:ℝ) * (b:ℝ)^3 :=
    mul_le_mul_of_nonneg_right hbA (by positivity)
  have step3 : (b:ℝ) * (b:ℝ)^3 ≤ (b:ℝ)^100 := by
    have e : (b:ℝ) * (b:ℝ)^3 = (b:ℝ)^4 := by ring
    rw [e]
    exact pow_le_pow_right₀ b1 (by norm_num)
  have poly : (greenCap A b : ℝ) + 1 ≤ (b:ℝ)^100 := by nlinarith
  have hq : (b:ℝ)^(-100:ℝ) = (b:ℝ)^(100:ℝ) * (b:ℝ)^(-200:ℝ) := by
    rw [← Real.rpow_add bpos]
    norm_num
  have h100 : (b:ℝ)^(100:ℝ) = (b:ℝ)^(100:ℕ) := by
    rw [show (100:ℝ) = ((100:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have r2 : (b:ℝ)^(-400:ℝ) ≤ (b:ℝ)^(-200:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le b1 (by norm_num)
  have rpos : 0 ≤ (b:ℝ)^(-200:ℝ) := Real.rpow_nonneg bpos.le _
  rw [hq, h100]
  nlinarith [mul_le_mul_of_nonneg_right poly rpos]

/-! ## 7. `EntranceFailure` with the failure predicate indexed by the start type and the centre -/

section Fam
variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- `EntranceFailure` with the failure predicate allowed to depend on the start type `i` and the
centre `x`.  With a constant family it is literally `EntranceFailure` (`entranceFailureFam_const`). -/
def EntranceFailureFam (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1) (A Cf : ℝ)
    (failure : I → Cell d → ℕ → List (Rows I L) → Prop) (n k : ℕ) : Prop :=
  ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M → ∀ act : Finset ℕ, (∀ q ∈ act, k < q) →
    let μ := words (tickLaw I L a ha) M
    let σ := fun w : Fin M → Rows I L => proposalSigma T i x n act (greenCap A) (failure i x) w
    let R := fun (w : Fin M → Rows I L) t => ‖pos T i (List.ofFn w) t - x‖
    μ.real {w | ∃ t < σ w, failure i x k ((List.ofFn w).take t)} ≤
      Cf * (k:ℝ)^(-100:ℝ) * μ.real {w | ∃ t < σ w, R w t ≤ 4*(k:ℝ)}

theorem entranceFailureFam_const (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1) (A Cf : ℝ)
    (failure : ℕ → List (Rows I L) → Prop) (n k : ℕ) :
    EntranceFailureFam T a ha A Cf (fun _ _ => failure) n k ↔ EntranceFailure T a ha A Cf failure n k :=
  Iff.rfl

end Fam

/-! ## 8. The scale-`b` entrance failure bound

All of the hypotheses of `recorded_comparison_closed` are kept (and `i`, `x` moved after the
eventual threshold); the absolute window hypothesis `ChildEstimateAt` is replaced by the weighted
controller input `EntranceWeightedController`. -/

section Final
variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

set_option maxHeartbeats 800000 in
theorem entrance_failure_scale_uniform {F : Type*} {T : Table (Cell d) I L} (G : Geometry F T)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (J : ℝ) (J0 : 0 ≤ J)
    (step : ∀ row z, ‖(tick T row z).1 - z.1‖ ≤ J)
    (Cv Pc P : ℝ) (hCv : 0 < Cv) (hP : P + 2*(d:ℝ) + 1 ≤ Pc) (hP1 : 2*(1000+(d:ℝ)) < P)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (h : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (B K α Kc A : ℝ) (hK : 0 ≤ K) (hα : α ≤ 0.0005)
    (hBc : Kc + 40000*Cv + 1 ≤ 2*B) (hA0 : 0 ≤ A) (hAC : A ≤ Cv) :
    ∀ᶠ b : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ Cg : ℝ, 0 ≤ Cg →
      2*(1-a.toReal)*Cg*(3*(1+J)^2)^h*(B+K+3) ≤ α → GreenBound T a ha Cg (b^2-1) →
      ∀ Cf : Cell d → Conc (Cell d), (∀ u, (Cf u).S.u = u) →
      (∀ u, (Cf u).S.R = (freshB (b^2) : ℝ)) → (∀ u, (Cf u).S.h = freshh (freshB (b^2))) →
      (∀ u, (Cf u).rho = 1/100) → (∀ u, (Cf u).K + 1 ≤ K) → (∀ u, (3/4:ℝ) ≤ (Cf u).S.p) →
      (∀ u, (Cf u).M = visitCap Cv (freshB (b^2))) →
      (∀ j : I, ∀ u ∈ reachableCentres T j (b^2),
        FreshChildEstimate T j (tickLaw I L a ha) (b^2) u (Cf u) Pc) →
      ∀ Cw : Cell d → Conc (Cell d), (∀ u, (Cw u).S.u = u) → (∀ u, (Cw u).S.R = (b:ℝ)) →
      (∀ u, (Cw u).S.h = freshh b) → (∀ u, (Cw u).rho = 1/100) → (∀ u, (Cw u).K ≤ Kc) →
      (∀ u, (3/4:ℝ) ≤ (Cw u).S.p) → (∀ u, (Cw u).M = visitCap Cv b) →
      ∀ n : ℕ,
      (∀ (i : I) (x : Cell d) (M : ℕ) (act : Finset ℕ), n+1 ≤ M →
        EntranceWeightedController T i (tickLaw I L a ha) x b (M + b^2) (Cw x) Pc
          (fun w : Fin (M + b^2) → Rows I L =>
            proposalSigma T i x n act (greenCap A) (recordedFailure T i x (greenCap A)) w)) →
      EntranceFailureFam T a ha A 1 (fun i x => recordedFailure T i x (greenCap A)) n b := by
  have nonneg : 0 ≤ latticeCoverConstant e J := by
    unfold latticeCoverConstant
    positivity
  filter_upwards [recorded_comparison_weighted_uniform T B K J
      (latticeCoverConstant e J) P
      ((((Fintype.card L : ℝ≥0∞)⁻¹ * (2:ℝ≥0∞)⁻¹) ^ Fintype.card I) ^ h).toReal α h G.label
      hK J0 step nonneg hP1 (explicit_c_pos h) hα,
    recorded_inputs_of_child_policies G e lat J J0 step Cv Pc P hCv hP noLoop holdHalf h height,
    window_log_budget Kc Cv B hCv.le hBc, eventually_tile_scale, eventually_one_le_log_sq,
    eventually_ge_atTop 2, eventually_entrance_rate A hA0]
    with b wt inputs logb tile log1 b2 rate
  intro a ha weak Cg hCg small green Cf cu cR ch cρ cK cp cM fresh Cw wu wR wh wρ wK wp wM n hctrl
  have pc400 : (400:ℝ) ≤ Pc := by
    have : (0:ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hb1 : 1 ≤ b := by omega
  have hcap : greenCap A b ≤ visitCap Cv b := greenCap_le_visitCap hAC hb1
  have hlog0 : (0:ℝ) ≤ Real.log (b:ℝ) := Real.log_nonneg (by exact_mod_cast hb1)
  unfold EntranceFailureFam
  intro i x M hM act _ μ σ R
  have pad : n+1+b^2 ≤ M + b^2 := by omega
  have fit : M ≤ M + b^2 := Nat.le_add_right _ _
  have hcapM : greenCap A b ≤ (Cw x).M := by rw [wM x]; exact hcap
  have hB : (Cw x).K * Real.log (b:ℝ) + (greenCap A b : ℝ) / ((b:ℝ)/200)^2 ≤
      B * Real.log ((b^2 : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (wK x) hlog0
    have h2 := logb (greenCap A b) hcap
    linarith
  have hwin := window_weighted (tickLaw I L a ha) T i x B b (greenCap A b) n (M + b^2) pad (Cw x)
    (wu x) (wR x) (wρ x) (wp x) hcapM hb1 (wh x) tile hB Pc pc400 _ (hctrl i x M act hM)
  have key := wt (tickLaw I L a ha) i x (greenCap A) n (M + b^2) pad
    (fun w : Fin (M + b^2) → Rows I L =>
      proposalSigma T i x n act (greenCap A) (recordedFailure T i x (greenCap A)) w)
    (proposalSigma_stop T i x n act (greenCap A) (recordedFailure T i x (greenCap A)) (M + b^2))
    (fun w => proposalSigma_le T i x n act (greenCap A) (recordedFailure T i x (greenCap A)) w)
    (by
      intro k _ w t ht
      exact inputs a ha weak i x (greenCap A b) B K Cg α ((List.ofFn w).take t) hCg green log1
        small Cf cu cR ch cρ cK cp cM (fun u hu => fresh _ u hu))
    hwin
  have key' := key.trans (mul_le_mul_of_nonneg_right rate measureReal_nonneg)
  have e1 := preimage_event T i x n act (greenCap A) (recordedFailure T i x (greenCap A)) fit hM
    (fun _ p => recordedFailure T i x (greenCap A) b p)
  have e2 := enterSet_preimage T i x n act (greenCap A) (recordedFailure T i x (greenCap A)) fit
    hM (4*(b:ℝ))
  have t1 := real_of_preimage_eq (tickLaw I L a ha) fit e1
  have t2 := real_of_preimage_eq (tickLaw I L a ha) fit e2
  refine le_of_eq_of_le t1.symm ?_
  exact key'.trans_eq (by
    rw [one_mul]
    exact congrArg (fun z => (b:ℝ)^(-100:ℝ) * z) t2)

theorem entrance_failure_scale {F : Type*} {T : Table (Cell d) I L} (G : Geometry F T)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (J : ℝ) (J0 : 0 ≤ J)
    (step : ∀ row z, ‖(tick T row z).1 - z.1‖ ≤ J)
    (Cv Pc P : ℝ) (hCv : 0 < Cv) (hP : P + 2*(d:ℝ) + 1 ≤ Pc) (hP1 : 2*(1000+(d:ℝ)) < P)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (h : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (B K Cg α Kc A : ℝ) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) (hα : α ≤ 0.0005)
    (small : 2*(1-a.toReal)*Cg*(3*(1+J)^2)^h*(B+K+3) ≤ α)
    (hBc : Kc + 40000*Cv + 1 ≤ 2*B) (hA0 : 0 ≤ A) (hAC : A ≤ Cv) :
    ∀ᶠ b : ℕ in atTop, GreenBound T a ha Cg (b^2-1) →
      ∀ Cf : Cell d → Conc (Cell d), (∀ u, (Cf u).S.u = u) →
      (∀ u, (Cf u).S.R = (freshB (b^2) : ℝ)) → (∀ u, (Cf u).S.h = freshh (freshB (b^2))) →
      (∀ u, (Cf u).rho = 1/100) → (∀ u, (Cf u).K + 1 ≤ K) → (∀ u, (3/4:ℝ) ≤ (Cf u).S.p) →
      (∀ u, (Cf u).M = visitCap Cv (freshB (b^2))) →
      (∀ j : I, ∀ u ∈ reachableCentres T j (b^2),
        FreshChildEstimate T j (tickLaw I L a ha) (b^2) u (Cf u) Pc) →
      ∀ Cw : Cell d → Conc (Cell d), (∀ u, (Cw u).S.u = u) → (∀ u, (Cw u).S.R = (b:ℝ)) →
      (∀ u, (Cw u).S.h = freshh b) → (∀ u, (Cw u).rho = 1/100) → (∀ u, (Cw u).K ≤ Kc) →
      (∀ u, (3/4:ℝ) ≤ (Cw u).S.p) → (∀ u, (Cw u).M = visitCap Cv b) →
      ∀ n : ℕ,
      (∀ (i : I) (x : Cell d) (M : ℕ) (act : Finset ℕ), n+1 ≤ M →
        EntranceWeightedController T i (tickLaw I L a ha) x b (M + b^2) (Cw x) Pc
          (fun w : Fin (M + b^2) → Rows I L =>
            proposalSigma T i x n act (greenCap A) (recordedFailure T i x (greenCap A)) w)) →
      EntranceFailureFam T a ha A 1 (fun i x => recordedFailure T i x (greenCap A)) n b := by
  filter_upwards [entrance_failure_scale_uniform G e lat J J0 step Cv Pc P hCv hP hP1 noLoop holdHalf h
    height B K α Kc A hK hα hBc hA0 hAC] with b hb
  exact hb a ha weak Cg hCg small

end Final

#print axioms entrance_weighted_comparison
#print axioms enter_transfer
#print axioms recorded_atom_probability_unif
#print axioms recorded_comparison_weighted
#print axioms window_weighted
#print axioms preimage_event
#print axioms eventually_entrance_rate
#print axioms entranceFailureFam_const
#print axioms entrance_failure_scale


end Main

end ORRW.Theorem11.Coupling
