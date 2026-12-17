import RetryLongWindows
import PolicyMarkedReadyWindows

/-! # Discrepancy through the first long search window without a jointly ready tick

The interrupted regional clock includes the last tick of that window. Excess strictly
after this clock is a separate event up to the original regional killing tick.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization ORRW.PolicyRecord ORRW.ChildRestriction
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

universe u v
variable {d : ℕ} {I : Type u} {L : Type v} {F : Type*}
local notation "Row" => Rows I L

/-- `S = ⌈m^0.04⌉`. -/
noncomputable def longH (m : ℕ) : ℕ := ⌈(m : ℝ) ^ (0.04 : ℝ)⌉₊

theorem freshH_le_longH {m : ℕ} (hm : 1 ≤ m) : freshH m ≤ longH m := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le m1 (by norm_num))

theorem one_le_longH {m : ℕ} (hm : 1 ≤ m) : 1 ≤ longH m := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos mp _)

/-- Some `S`-window before the kill has no ready tick. -/
def policyLongBadEvent (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) : Set (Fin m → Row) :=
  {w | ∃ j, j + longH m ≤ kill w ∧
    ∀ t, j ≤ t → t < j + longH m → ¬ policyJointReady T i R N c C P p K w t}

/-- Good `S`-windows together with excess. -/
def policyLongWindowOffsetAbove (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) (threshold : ℝ) : Set (Fin m → Row) :=
  {w | ∀ j, j + longH m ≤ kill w → ∃ t, j ≤ t ∧ t < j + longH m ∧
      policyJointReady T i R N c C P p K w t} ∩
  {w | ∃ t ≤ kill w, threshold <
      ‖recordedOffset T (policyAt P p).1 (List.ofFn w) t‖}

def policyLongWindowOffsetEvent (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) : Set (Fin m → Row) :=
  policyLongWindowOffsetAbove T i R N c C P p K kill ((m : ℝ) ^ (0.05 : ℝ))

theorem longBad_subset_bad (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (hm : 1 ≤ m) (kill : (Fin m → Row) → ℕ) :
    policyLongBadEvent T i R N c C P p K kill ⊆ policyBadWindowEvent T i R N c C P p K kill := by
  rintro w ⟨j, hj, hno⟩
  have le := freshH_le_longH hm
  exact ⟨j, by omega, fun t h1 h2 => hno t h1 (by omega)⟩

theorem excess_subset_long_union_bad (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) :
    {w | ∃ t ≤ kill w, (m : ℝ) ^ (0.05 : ℝ) <
        ‖recordedOffset T (policyAt P p).1 (List.ofFn w) t‖} ⊆
      policyLongWindowOffsetEvent T i R N c C P p K kill ∪
        policyLongBadEvent T i R N c C P p K kill := by
  intro w hw
  by_cases hbad : w ∈ policyLongBadEvent T i R N c C P p K kill
  · exact Or.inr hbad
  · refine Or.inl ⟨fun j hj => ?_, hw⟩
    by_contra hnone
    push_neg at hnone
    exact hbad ⟨j, hj, fun t h1 h2 => hnone t h1 h2⟩

/-! ## 1. The checked estimate with `S`-windows -/

theorem policy_offset_on_long_windows_half [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal → GreenBound T a ha Cg (m-1) →
    ∀ (i : I) (R N M : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C) (τ : (Fin M → Row) → ℕ), ProposalStoppingRule τ →
    ∀ (w₀ : Fin M → Row) (fit : τ w₀ + m ≤ M),
    let p := (List.ofFn w₀).take (τ w₀)
    let s := (policyAt P p).1
    let ν := tickLaw I L a ha
    let A := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
    ∀ (D : Set (Cell d)) (terminal : (Fin m → Row) → ℕ),
    2 ≤ R → rScale d (R:ℝ)^2 ≤ m → D ⊆ Metric.ball c R →
    ProposalStoppingRule terminal → (∀ w, terminal w ≤ m) → iid ν M A ≠ 0 →
    (cond (iid ν M) A).real (proposalSuffix (τ w₀) m fit ⁻¹'
      policyLongWindowOffsetAbove T i R N c C P p K (policyRegionKill T s D terminal) ((m:ℝ)^(0.05:ℝ)/2)) ≤
      (m:ℝ)^(-450:ℝ) := by
  obtain ⟨a₁,half,lt,trials⟩ := policy_observed_retry_trial hd G noLoop holdHalf G.step G.step_nonneg
    step G.height G.reaches Cv Kc K Cg hCv hKc hK hCg
  refine ⟨a₁,half,lt,?_⟩
  filter_upwards [trials,retry_uniform_long_threshold.{max u v} G.step G.step_nonneg G.height,
    retryErrorBudgetLongHalf G.step G.step_nonneg G.height] with m trial retry budget
  intro a ha hn Gr i R N M c count lat C P τ stop w₀ fit p s ν A D terminal hR fine sub ts tb pos
  let kill := policyRegionKill T s D terminal
  let ready := policyJointReady T i R N c C P p K (m := m)
  let fail := recordedAttempt T s G.label G.height (m := m)
  have ks : ProposalStoppingRule kill := by
    apply firstRecordTick_stop _ _ ts
    intro t w z past
    rw [proposalReadPrefix_eq t w z past]
  have kb (w) : kill w ≤ m := (firstRecordTick_spec _ _).1.trans (tb w)
  have stay (w) (t) (ht : t < kill w) : (run T s ((List.ofFn w).take t)).1 ∈ Metric.ball c R :=
    sub (not_not.mp ((firstRecordTick_spec _ _).2.1 t ht))
  have known : ∀ t (w z : Fin m → Row), (∀ j : Fin m, j.val<t → w j=z j) → (ready w t ↔ ready z t) := by
    intro t w z past
    simp only [ready,policyJointReady,proposalReadPrefix_eq t w z past]
  let event := policyLongWindowOffsetAbove T i R N c C P p K kill ((m:ℝ)^(0.05:ℝ)/2)
  have unread := fresh_event_conditional ν τ stop w₀ fit pos event (Set.toFinite event).measurableSet
  change ((cond (iid ν M) A) (_ ⁻¹' event)).toReal ≤ _
  rw [unread]
  apply retry d Row m (words ν m) (fun w t => recordedOffset T s (List.ofFn w) t) ready fail kill ks kb
    known (recordedAttempt_known T s G.label G.height m) _ (fun _ => by simp [recordedOffset,PathMaximum.pos,run])
    (fun w t ht => recordedOffset_step T s G.step step w t (ht.trans_le (kb w)))
    (fun _ _ _ late ne => Or.inr ⟨late,Or.inl ne⟩) (longH m) _ budget (fun _ good => good)
  intro k _ w
  exact trial a ha hn Gr i R N c count lat P p kill hR fine ks kb stay k w

theorem policy_offset_on_long_windows [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal → GreenBound T a ha Cg (m-1) →
    ∀ (i : I) (R N M : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C) (τ : (Fin M → Row) → ℕ), ProposalStoppingRule τ →
    ∀ (w₀ : Fin M → Row) (fit : τ w₀ + m ≤ M),
    let p := (List.ofFn w₀).take (τ w₀)
    let s := (policyAt P p).1
    let ν := tickLaw I L a ha
    let A := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
    ∀ (D : Set (Cell d)) (terminal : (Fin m → Row) → ℕ),
    2 ≤ R → rScale d (R:ℝ)^2 ≤ m → D ⊆ Metric.ball c R →
    ProposalStoppingRule terminal → (∀ w, terminal w ≤ m) → iid ν M A ≠ 0 →
    (cond (iid ν M) A).real (proposalSuffix (τ w₀) m fit ⁻¹'
      policyLongWindowOffsetEvent T i R N c C P p K (policyRegionKill T s D terminal)) ≤
      (m:ℝ)^(-450:ℝ) := by
  obtain ⟨a₁, half, lt, ev⟩ := policy_offset_on_long_windows_half hd G noLoop holdHalf step Cv Kc K Cg hCv hKc hK hCg
  refine ⟨a₁, half, lt, ?_⟩
  filter_upwards [ev] with m bound
  intro a ha hn gr i R N M c count lat C P τ stop w₀ fit p s ν A D terminal hR fine sub ts tb pos
  haveI : IsProbabilityMeasure (cond (iid ν M) A) := cond_isProbabilityMeasure pos
  apply le_trans _ (bound a ha hn gr i R N M c count lat P τ stop w₀ fit D terminal hR fine sub ts tb pos)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro w ⟨good, t, ht, hx⟩
  exact ⟨good, t, ht, lt_of_le_of_lt (half_le_self (Real.rpow_nonneg (Nat.cast_nonneg m) _)) hx⟩

/-! ## 2. The interruption stopping rule -/

/-- The window of `S` ticks ending at tick `t` (inclusive) has no ready tick. -/
def longBadWindowEndingAt (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (w : Fin m → Row) (t : ℕ) : Prop :=
  longH m ≤ t + 1 ∧ ∀ u, t + 1 - longH m ≤ u → u < t + 1 →
    ¬ policyJointReady T i R N c C P p K w u

/-- Stop at the last tick of the first `S`-window without a ready tick, or at `terminal`. -/
noncomputable def policyLongInterruptTick (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (terminal : (Fin m → Row) → ℕ) (w : Fin m → Row) : ℕ :=
  firstRecordTick (fun t => longBadWindowEndingAt T i R N c C P p K w t) (terminal w)

theorem policyLongInterrupt_stop (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (terminal : (Fin m → Row) → ℕ) (ts : ProposalStoppingRule terminal) :
    ProposalStoppingRule (policyLongInterruptTick T i R N c C P p K terminal) := by
  have known : ∀ t (w z : Fin m → Row), (∀ j : Fin m, j.val < t → w j = z j) →
      (longBadWindowEndingAt T i R N c C P p K w t ↔ longBadWindowEndingAt T i R N c C P p K z t) := by
    intro t w z past
    have key : ∀ u, u < t + 1 → (policyJointReady T i R N c C P p K w u ↔
        policyJointReady T i R N c C P p K z u) := by
      intro u hu
      have past' : ∀ j : Fin m, j.val < u → w j = z j := fun j hj => past j (by omega)
      simp only [policyJointReady, proposalReadPrefix_eq u w z past']
    unfold longBadWindowEndingAt
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun u hu1 hu2 hz => h2 u hu1 hu2 ((key u hu2).mpr hz)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun u hu1 hu2 hw => h2 u hu1 hu2 ((key u hu2).mp hw)⟩
  exact firstRecordTick_stop (fun w t => longBadWindowEndingAt T i R N c C P p K w t) terminal ts known

theorem policyLongInterrupt_le (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (terminal : (Fin m → Row) → ℕ) (w : Fin m → Row) :
    policyLongInterruptTick T i R N c C P p K terminal w ≤ terminal w :=
  (firstRecordTick_spec _ _).1

/-- A first hit strictly before the earlier deadline is the first hit for any later deadline. -/
theorem kill_eq_of_lt {X : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (h : firstRecordTick X a < a) :
    firstRecordTick X b = firstRecordTick X a := by
  have ⟨le1, no1, yes1⟩ := firstRecordTick_spec X a
  have ⟨le2, no2, yes2⟩ := firstRecordTick_spec X b
  have hx : X (firstRecordTick X a) := yes1 h
  apply le_antisymm
  · by_contra hlt
    exact no2 _ (not_le.mp hlt) hx
  · by_contra hlt
    have hlt' := not_le.mp hlt
    exact no1 _ hlt' (yes2 (by omega))

/-- Every `S`-window completed before `kill'` is good. -/
theorem long_windows_good_before_interrupt (T : Table (Cell d) I L) (i : I) (R N : ℕ)
    (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (hm : 1 ≤ m) (D : Set (Cell d)) (s : St (Cell d) I)
    (terminal : (Fin m → Row) → ℕ) (w : Fin m → Row) :
    ∀ j, j + longH m ≤
        policyRegionKill T s D (policyLongInterruptTick T i R N c C P p K terminal) w →
      ∃ t, j ≤ t ∧ t < j + longH m ∧ policyJointReady T i R N c C P p K w t := by
  intro j hj
  by_contra hnone
  push_neg at hnone
  have h1 := one_le_longH hm
  have kle : policyRegionKill T s D (policyLongInterruptTick T i R N c C P p K terminal) w ≤
      policyLongInterruptTick T i R N c C P p K terminal w := (firstRecordTick_spec _ _).1
  have e_lt : j + longH m - 1 < policyLongInterruptTick T i R N c C P p K terminal w := by omega
  have q : longBadWindowEndingAt T i R N c C P p K w (j + longH m - 1) := by
    refine ⟨by omega, fun u hu1 hu2 => hnone u ?_ ?_⟩ <;> omega
  exact (firstRecordTick_spec (fun t => longBadWindowEndingAt T i R N c C P p K w t) (terminal w)).2.1
    _ e_lt q

/-- **Interruption rule.**  Excess through the killing tick of the interrupted clock costs `m^(-450)`. -/
theorem policy_excess_half_through_interruption [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal → GreenBound T a ha Cg (m-1) →
    ∀ (i : I) (R N M : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C) (τ : (Fin M → Row) → ℕ), ProposalStoppingRule τ →
    ∀ (w₀ : Fin M → Row) (fit : τ w₀ + m ≤ M),
    let p := (List.ofFn w₀).take (τ w₀)
    let s := (policyAt P p).1
    let ν := tickLaw I L a ha
    let A := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
    ∀ (D : Set (Cell d)) (terminal : (Fin m → Row) → ℕ),
    2 ≤ R → rScale d (R:ℝ)^2 ≤ m → D ⊆ Metric.ball c R →
    ProposalStoppingRule terminal → (∀ w, terminal w ≤ m) → iid ν M A ≠ 0 →
    (cond (iid ν M) A).real (proposalSuffix (τ w₀) m fit ⁻¹'
      {w | ∃ t ≤ policyRegionKill T s D
            (policyLongInterruptTick T i R N c C P p K terminal) w,
        (m:ℝ)^(0.05:ℝ)/2 < ‖recordedOffset T s (List.ofFn w) t‖}) ≤ (m:ℝ)^(-450:ℝ) := by
  obtain ⟨a₁,half,lt,ev⟩ := policy_offset_on_long_windows_half hd G noLoop holdHalf step Cv Kc K Cg
    hCv hKc hK hCg
  refine ⟨a₁,half,lt,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with m hmain hm
  intro a ha hn Gr i R N M c count lat C P τ stop w₀ fit p s ν A D terminal hR fine sub ts tb pos
  have main := hmain a ha hn Gr i R N M c count lat P τ stop w₀ fit D
    (policyLongInterruptTick T i R N c C P p K terminal) hR fine sub
    (policyLongInterrupt_stop T i R N c C P p K terminal ts)
    (fun w => (policyLongInterrupt_le T i R N c C P p K terminal w).trans (tb w)) pos
  haveI : IsProbabilityMeasure (cond (iid ν M) A) := cond_isProbabilityMeasure pos
  have sub' : {w | ∃ t ≤ policyRegionKill T s D
            (policyLongInterruptTick T i R N c C P p K terminal) w,
        (m:ℝ)^(0.05:ℝ)/2 < ‖recordedOffset T s (List.ofFn w) t‖} ⊆
      policyLongWindowOffsetAbove T i R N c C P p K (policyRegionKill T s D
        (policyLongInterruptTick T i R N c C P p K terminal)) ((m:ℝ)^(0.05:ℝ)/2) :=
    fun w hw => ⟨long_windows_good_before_interrupt T i R N c C P p K hm D s terminal w, hw⟩
  exact le_trans (measureReal_mono (Set.preimage_mono sub')) main

theorem policy_excess_through_interruption [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal → GreenBound T a ha Cg (m-1) →
    ∀ (i : I) (R N M : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C) (τ : (Fin M → Row) → ℕ), ProposalStoppingRule τ →
    ∀ (w₀ : Fin M → Row) (fit : τ w₀ + m ≤ M),
    let p := (List.ofFn w₀).take (τ w₀)
    let s := (policyAt P p).1
    let ν := tickLaw I L a ha
    let A := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
    ∀ (D : Set (Cell d)) (terminal : (Fin m → Row) → ℕ),
    2 ≤ R → rScale d (R:ℝ)^2 ≤ m → D ⊆ Metric.ball c R →
    ProposalStoppingRule terminal → (∀ w, terminal w ≤ m) → iid ν M A ≠ 0 →
    (cond (iid ν M) A).real (proposalSuffix (τ w₀) m fit ⁻¹'
      {w | ∃ t ≤ policyRegionKill T s D
            (policyLongInterruptTick T i R N c C P p K terminal) w,
        (m:ℝ)^(0.05:ℝ) < ‖recordedOffset T s (List.ofFn w) t‖}) ≤ (m:ℝ)^(-450:ℝ) := by
  obtain ⟨a₁, half, lt, ev⟩ := policy_excess_half_through_interruption hd G noLoop holdHalf step Cv Kc K Cg hCv hKc hK hCg
  refine ⟨a₁, half, lt, ?_⟩
  filter_upwards [ev] with m bound
  intro a ha hn gr i R N M c count lat C P τ stop w₀ fit p s ν A D terminal hR fine sub ts tb pos
  haveI : IsProbabilityMeasure (cond (iid ν M) A) := cond_isProbabilityMeasure pos
  apply le_trans _ (bound a ha hn gr i R N M c count lat P τ stop w₀ fit D terminal hR fine sub ts tb pos)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro w ⟨t, ht, hx⟩
  exact ⟨t, ht, lt_of_le_of_lt (half_le_self (Real.rpow_nonneg (Nat.cast_nonneg m) _)) hx⟩

/-! ## 3. Decomposition after the interruption -/

/-- Excess strictly after the interrupted clock, up to the original killing tick. -/
def policyPostInterruptExcess (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    (s : St (Cell d) I) (D : Set (Cell d)) {m : ℕ} (terminal : (Fin m → Row) → ℕ) :
    Set (Fin m → Row) :=
  {w | ∃ t, policyRegionKill T s D (policyLongInterruptTick T i R N c C P p K terminal) w < t ∧
      t ≤ policyRegionKill T s D terminal w ∧
      (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖}

theorem excess_subset_interrupt_union_post (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    (s : St (Cell d) I) (D : Set (Cell d)) {m : ℕ} (terminal : (Fin m → Row) → ℕ) :
    {w | ∃ t ≤ policyRegionKill T s D terminal w,
        (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖} ⊆
      {w | ∃ t ≤ policyRegionKill T s D
            (policyLongInterruptTick T i R N c C P p K terminal) w,
          (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖} ∪
        policyPostInterruptExcess T i R N c C P p K s D terminal := by
  rintro w ⟨t, ht, hx⟩
  by_cases h : t ≤ policyRegionKill T s D
      (policyLongInterruptTick T i R N c C P p K terminal) w
  · exact Or.inl ⟨t, h, hx⟩
  · exact Or.inr ⟨t, not_le.mp h, ht, hx⟩

/-- Excess after an interruption forces an `S`-window without a ready tick before the killing tick. -/
theorem post_subset_longBad (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    (s : St (Cell d) I) (D : Set (Cell d)) {m : ℕ} (terminal : (Fin m → Row) → ℕ) :
    policyPostInterruptExcess T i R N c C P p K s D terminal ⊆
      policyLongBadEvent T i R N c C P p K (policyRegionKill T s D terminal) := by
  rintro w ⟨t, h1, h2, -⟩
  have hI : policyLongInterruptTick T i R N c C P p K terminal w ≤ terminal w :=
    policyLongInterrupt_le T i R N c C P p K terminal w
  have klt : policyRegionKill T s D (policyLongInterruptTick T i R N c C P p K terminal) w <
      policyRegionKill T s D terminal w := h1.trans_le h2
  have kle : policyRegionKill T s D (policyLongInterruptTick T i R N c C P p K terminal) w ≤
      policyLongInterruptTick T i R N c C P p K terminal w := (firstRecordTick_spec _ _).1
  have keq : policyRegionKill T s D (policyLongInterruptTick T i R N c C P p K terminal) w =
      policyLongInterruptTick T i R N c C P p K terminal w := by
    by_contra hne
    have hlt : firstRecordTick (fun t => (run T s ((List.ofFn w).take t)).1 ∉ D)
        (policyLongInterruptTick T i R N c C P p K terminal w) <
        policyLongInterruptTick T i R N c C P p K terminal w := lt_of_le_of_ne kle hne
    have same := kill_eq_of_lt hI hlt
    exact (ne_of_lt klt) same.symm
  have lt_term : policyLongInterruptTick T i R N c C P p K terminal w < terminal w := by
    have kt : policyRegionKill T s D terminal w ≤ terminal w := (firstRecordTick_spec _ _).1
    omega
  have hq : longBadWindowEndingAt T i R N c C P p K w
      (policyLongInterruptTick T i R N c C P p K terminal w) :=
    (firstRecordTick_spec (fun t => longBadWindowEndingAt T i R N c C P p K w t)
      (terminal w)).2.2 lt_term
  obtain ⟨hS, hno⟩ := hq
  refine ⟨policyLongInterruptTick T i R N c C P p K terminal w + 1 - longH m, by omega, ?_⟩
  intro u hu1 hu2
  exact hno u hu1 (by omega)

/-- Pull back both pieces under the same suffix map. One interruption bound pays for
the entire pre-interruption contribution. -/
theorem policy_excess_preimage_of_post {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (suffix : Ω → (Fin m → Row)) (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    (s : St (Cell d) I) (D : Set (Cell d)) (terminal : (Fin m → Row) → ℕ) (ε : ℝ)
    (hint : μ.real (suffix ⁻¹' {w | ∃ t ≤ policyRegionKill T s D
            (policyLongInterruptTick T i R N c C P p K terminal) w,
          (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖}) ≤ (m : ℝ) ^ (-450 : ℝ))
    (hpost : μ.real (suffix ⁻¹' policyPostInterruptExcess T i R N c C P p K s D terminal) ≤ ε) :
    μ.real (suffix ⁻¹' {w | ∃ t ≤ policyRegionKill T s D terminal w,
        (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖}) ≤
      (m : ℝ) ^ (-450 : ℝ) + ε := by
  have sub := Set.preimage_mono (f := suffix)
    (excess_subset_interrupt_union_post T i R N c C P p K s D terminal)
  rw [Set.preimage_union] at sub
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add hint hpost))

/-- Starting from the half-threshold margin at tick e, a crossing on the same
two paths requires elapsed time k with 4 J k > m^0.05. -/
theorem recordedOffset_crossing_delay (T : Table (Cell d) I L) (s : St (Cell d) I)
    (J : ℝ) (step : ∀ row z, ‖(tick T row z).1 - z.1‖ ≤ J)
    {m : ℕ} (w : Fin m → Row) (e k : ℕ) (fit : e + k ≤ m)
    (margin : ‖recordedOffset T s (List.ofFn w) e‖ ≤ (m : ℝ) ^ (0.05 : ℝ) / 2)
    (cross : (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) (e + k)‖) :
    (m : ℝ) ^ (0.05 : ℝ) < 4 * J * k := by
  let X := fun t => recordedOffset T s (List.ofFn w) t
  have growth (j : ℕ) (hj : e + j ≤ m) : ‖X (e + j)‖ ≤ ‖X e‖ + 2 * J * j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have delta := recordedOffset_step T s J step w (e + j) (by omega)
      change ‖X (e + j + 1) - X (e + j)‖ ≤ 2 * J at delta
      have tri : ‖X (e + j + 1)‖ ≤ ‖X (e + j + 1) - X (e + j)‖ + ‖X (e + j)‖ := by
        simpa using norm_add_le (X (e + j + 1) - X (e + j)) (X (e + j))
      rw [Nat.add_succ, Nat.cast_succ, mul_add, mul_one]
      linarith only [tri, delta, ih (by omega)]
  change ‖X e‖ ≤ _ at margin
  change _ < ‖X (e + k)‖ at cross
  linarith only [growth k fit, margin, cross]

/-- Residual on the original pair of paths. The crossing must be strictly after
the interrupted kill, and separated from it by more than the distance budget. -/
def policyLateInterruptExcess (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K J : ℝ)
    (s : St (Cell d) I) (D : Set (Cell d)) {m : ℕ} (terminal : (Fin m → Row) → ℕ) :
    Set (Fin m → Row) :=
  {w | let e := policyRegionKill T s D (policyLongInterruptTick T i R N c C P p K terminal) w
       ∃ t, e < t ∧ t ≤ policyRegionKill T s D terminal w ∧
         (m : ℝ) ^ (0.05 : ℝ) < 4 * J * ((t - e : ℕ) : ℝ) ∧
         (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖}

/-- An atom-level bound on the late crossing is sufficient for the original
full-horizon discrepancy bound, with a single interruption contribution. -/
theorem policy_excess_of_late_crossing [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal → GreenBound T a ha Cg (m-1) →
    ∀ (i : I) (R N M : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C) (τ : (Fin M → Row) → ℕ), ProposalStoppingRule τ →
    ∀ (w₀ : Fin M → Row) (fit : τ w₀ + m ≤ M),
    let p := (List.ofFn w₀).take (τ w₀)
    let s := (policyAt P p).1
    let ν := tickLaw I L a ha
    let A := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
    ∀ (D : Set (Cell d)) (terminal : (Fin m → Row) → ℕ),
    2 ≤ R → rScale d (R:ℝ)^2 ≤ m → D ⊆ Metric.ball c R →
    ProposalStoppingRule terminal → (∀ w, terminal w ≤ m) → iid ν M A ≠ 0 →
    (cond (iid ν M) A).real (proposalSuffix (τ w₀) m fit ⁻¹'
      policyLateInterruptExcess T i R N c C P p K G.step s D terminal) ≤
        (m:ℝ)^(-100:ℝ) - (m:ℝ)^(-450:ℝ) →
    (cond (iid ν M) A).real (proposalSuffix (τ w₀) m fit ⁻¹'
      {w | ∃ t ≤ policyRegionKill T s D terminal w,
        (m:ℝ)^(0.05:ℝ) < ‖recordedOffset T s (List.ofFn w) t‖}) ≤ (m:ℝ)^(-100:ℝ) := by
  obtain ⟨a₁, half, lt, ev⟩ := policy_excess_half_through_interruption hd G noLoop holdHalf step
    Cv Kc K Cg hCv hKc hK hCg
  refine ⟨a₁, half, lt, ?_⟩
  filter_upwards [ev] with m bound
  intro a ha hn gr i R N M c count lat C P τ stop w₀ fit p s ν A D terminal hR fine sub ts tb pos late
  haveI : IsProbabilityMeasure (cond (iid ν M) A) := cond_isProbabilityMeasure pos
  let e := policyRegionKill T s D (policyLongInterruptTick T i R N c C P p K terminal)
  let b := (m:ℝ)^(0.05:ℝ)
  let early := {w | ∃ u ≤ e w, b / 2 < ‖recordedOffset T s (List.ofFn w) u‖}
  have hearly := bound a ha hn gr i R N M c count lat P τ stop w₀ fit D terminal hR fine sub ts tb pos
  have cover : {w | ∃ t ≤ policyRegionKill T s D terminal w, b < ‖recordedOffset T s (List.ofFn w) t‖} ⊆
      early ∪ policyLateInterruptExcess T i R N c C P p K G.step s D terminal := by
    rintro w ⟨t, ht, hx⟩
    by_cases h : w ∈ early
    · exact Or.inl h
    · have no (u : ℕ) (hu : u ≤ e w) : ‖recordedOffset T s (List.ofFn w) u‖ ≤ b / 2 :=
        le_of_not_gt (fun high => h ⟨u, hu, high⟩)
      have order : e w < t := by
        by_contra! hle
        exact (not_lt_of_ge ((no t hle).trans (half_le_self (Real.rpow_nonneg (Nat.cast_nonneg m) _)))) hx
      have time : e w + (t - e w) = t := by omega
      have tfit := ht.trans ((firstRecordTick_spec _ _).1.trans (tb w))
      have delay := recordedOffset_crossing_delay T s G.step step w (e w) (t - e w)
        (by rw [time]; exact tfit) (no _ le_rfl) (by rw [time]; exact hx)
      exact Or.inr ⟨t, order, ht, delay, hx⟩
  have pulled := Set.preimage_mono (f := proposalSuffix (τ w₀) m fit) cover
  rw [Set.preimage_union] at pulled
  exact (measureReal_mono pulled).trans (((measureReal_union_le _ _).trans (add_le_add hearly late)).trans (by linarith))

/-- The final assembly with the single remaining hypothesis. -/
theorem policy_joint_of_post {m : ℕ} [MeasurableSpace (Fin m → Row)] {μ : Measure (Fin m → Row)}
    [IsProbabilityMeasure μ] (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    (s : St (Cell d) I) (D : Set (Cell d)) (terminal : (Fin m → Row) → ℕ) (ε : ℝ)
    (hint : μ.real {w | ∃ t ≤ policyRegionKill T s D
            (policyLongInterruptTick T i R N c C P p K terminal) w,
          (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖} ≤ (m : ℝ) ^ (-450 : ℝ))
    (hpost : μ.real (policyPostInterruptExcess T i R N c C P p K s D terminal) ≤ ε) :
    μ.real ({w | ∃ t ≤ policyRegionKill T s D terminal w,
        (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖} ∩
      policyLongBadEvent T i R N c C P p K (policyRegionKill T s D terminal)) ≤
      (m : ℝ) ^ (-450 : ℝ) + ε := by
  have sub := excess_subset_interrupt_union_post T i R N c C P p K s D terminal
  calc μ.real _ ≤ μ.real ({w | ∃ t ≤ policyRegionKill T s D
            (policyLongInterruptTick T i R N c C P p K terminal) w,
          (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖} ∪
        policyPostInterruptExcess T i R N c C P p K s D terminal) :=
        measureReal_mono (fun w hw => sub hw.1)
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add hint hpost)

/-- Total excess through the killing tick: `m^(-450)` (good `S`-windows) plus the joint bound plus the
single remaining hypothesis `hpost`.  With `hpost : ε ≤ m^(-100) - 2 m^(-450)` the right side is at most
`m^(-100)`. -/
theorem policy_excess_of_post {m : ℕ} [MeasurableSpace (Fin m → Row)] {μ : Measure (Fin m → Row)}
    [IsProbabilityMeasure μ] (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    (s : St (Cell d) I) (hs : s = (policyAt P p).1) (D : Set (Cell d))
    (terminal : (Fin m → Row) → ℕ) (ε : ℝ)
    (hgood : μ.real (policyLongWindowOffsetEvent T i R N c C P p K
      (policyRegionKill T s D terminal)) ≤ (m : ℝ) ^ (-450 : ℝ))
    (hint : μ.real {w | ∃ t ≤ policyRegionKill T s D
            (policyLongInterruptTick T i R N c C P p K terminal) w,
          (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖} ≤ (m : ℝ) ^ (-450 : ℝ))
    (hpost : μ.real (policyPostInterruptExcess T i R N c C P p K s D terminal) ≤ ε) :
    μ.real {w | ∃ t ≤ policyRegionKill T s D terminal w,
        (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖} ≤
      (m : ℝ) ^ (-450 : ℝ) + ((m : ℝ) ^ (-450 : ℝ) + ε) := by
  subst hs
  have joint := policy_joint_of_post (μ := μ) T i R N c C P p K (policyAt P p).1 D terminal ε hint hpost
  have sub : {w | ∃ t ≤ policyRegionKill T (policyAt P p).1 D terminal w,
        (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T (policyAt P p).1 (List.ofFn w) t‖} ⊆
      policyLongWindowOffsetEvent T i R N c C P p K (policyRegionKill T (policyAt P p).1 D terminal) ∪
        ({w | ∃ t ≤ policyRegionKill T (policyAt P p).1 D terminal w,
          (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T (policyAt P p).1 (List.ofFn w) t‖} ∩
        policyLongBadEvent T i R N c C P p K (policyRegionKill T (policyAt P p).1 D terminal)) := by
    intro w hw
    rcases excess_subset_long_union_bad T i R N c C P p K (policyRegionKill T (policyAt P p).1 D terminal) hw with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hw, h⟩
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add hgood joint))

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms policy_offset_on_long_windows
#print axioms policy_excess_through_interruption
#print axioms excess_subset_interrupt_union_post
#print axioms post_subset_longBad
#print axioms policy_joint_of_post
#print axioms policy_excess_of_post
end ORRW.Theorem11.Coupling
