import PolicyLongWindowInterruption

/-! # An early stopping region for the late-crossing estimate

The half-threshold estimate applies on an early region inside the parent ball. The
target crossing can occur anywhere through the killing tick of a second region.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

universe u v
variable {d : ℕ} {I : Type u} {L : Type v} {F : Type*}
local notation "Row" => Rows I L

/-- A crossing after the first interruption or exit from the early region, by
the original regional deadline and after sufficient elapsed time. -/
def policyLateCrossingFrom (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K J : ℝ)
    (s : St (Cell d) I) (earlyDomain D : Set (Cell d)) {m : ℕ} (terminal : (Fin m → Row) → ℕ) :
    Set (Fin m → Row) :=
  {w | let e := policyRegionKill T s earlyDomain (policyLongInterruptTick T i R N c C P p K terminal) w
       ∃ t, e < t ∧ t ≤ policyRegionKill T s D terminal w ∧
         (m : ℝ) ^ (0.05 : ℝ) < 4 * J * ((t - e : ℕ) : ℝ) ∧
         (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖}

/-- Recover the original residual when both regional clocks have the same domain. -/
theorem policyLateCrossingFrom_self (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K J : ℝ)
    (s : St (Cell d) I) (D : Set (Cell d)) {m : ℕ} (terminal : (Fin m → Row) → ℕ) :
    policyLateCrossingFrom T i R N c C P p K J s D D terminal =
      policyLateInterruptExcess T i R N c C P p K J s D terminal := rfl

/-- An entrance outside the early domain leaves the entire excess event to
the residual estimate. This includes starts on the boundary of an open ball. -/
theorem policyLateCrossingFrom_of_start_outside (T : Table (Cell d) I L) (i : I)
    (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (p : List Row) (K J : ℝ) (s : St (Cell d) I) (earlyDomain D : Set (Cell d))
    {m : ℕ} (terminal : (Fin m → Row) → ℕ) (outside : s.1 ∉ earlyDomain)
    (tb : ∀ w, terminal w ≤ m) (step : ∀ row z, ‖(tick T row z).1 - z.1‖ ≤ J) :
    policyLateCrossingFrom T i R N c C P p K J s earlyDomain D terminal =
      {w | ∃ t ≤ policyRegionKill T s D terminal w,
        (m : ℝ) ^ (0.05 : ℝ) < ‖recordedOffset T s (List.ofFn w) t‖} := by
  ext w
  let interrupt := policyLongInterruptTick T i R N c C P p K terminal
  have initial : policyRegionKill T s earlyDomain interrupt w = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro live
    have no := (firstRecordTick_spec (fun t => (run T s ((List.ofFn w).take t)).1 ∉ earlyDomain)
      (interrupt w)).2.1 0 live
    exact no (by simpa only [List.take_zero, run, List.foldl_nil] using outside)
  change (∃ t, policyRegionKill T s earlyDomain interrupt w < t ∧ _ ∧ _ ∧ _) ↔ _
  rw [initial]
  constructor
  · rintro ⟨t, _, ht, _, hx⟩
    exact ⟨t, ht, hx⟩
  · rintro ⟨t, ht, hx⟩
    have nonneg : 0 ≤ (m : ℝ) ^ (0.05 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
    have zero : recordedOffset T s (List.ofFn w) 0 = 0 := by simp [recordedOffset, pos, run]
    have tpos : 0 < t := by
      by_contra! h
      have eq : t = 0 := by omega
      rw [eq, zero, norm_zero] at hx
      exact (not_lt_of_ge nonneg) hx
    have fit := ht.trans ((firstRecordTick_spec _ _).1.trans (tb w))
    have delay := recordedOffset_crossing_delay T s J step w 0 t (by simpa using fit)
      (by rw [zero, norm_zero]; positivity) (by simpa using hx)
    exact ⟨t, tpos, ht, by simpa using delay, hx⟩

/-- An atom-level bound on the late crossing is sufficient for the original
full-horizon discrepancy bound, with a single interruption contribution. -/
theorem policy_excess_of_late_crossing_from [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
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
    ∀ (earlyDomain D : Set (Cell d)) (terminal : (Fin m → Row) → ℕ),
    2 ≤ R → rScale d (R:ℝ)^2 ≤ m → earlyDomain ⊆ Metric.ball c R →
    ProposalStoppingRule terminal → (∀ w, terminal w ≤ m) → iid ν M A ≠ 0 →
    (cond (iid ν M) A).real (proposalSuffix (τ w₀) m fit ⁻¹'
      policyLateCrossingFrom T i R N c C P p K G.step s earlyDomain D terminal) ≤
        (m:ℝ)^(-100:ℝ) - (m:ℝ)^(-450:ℝ) →
    (cond (iid ν M) A).real (proposalSuffix (τ w₀) m fit ⁻¹'
      {w | ∃ t ≤ policyRegionKill T s D terminal w,
        (m:ℝ)^(0.05:ℝ) < ‖recordedOffset T s (List.ofFn w) t‖}) ≤ (m:ℝ)^(-100:ℝ) := by
  obtain ⟨a₁, half, lt, ev⟩ := policy_excess_half_through_interruption hd G noLoop holdHalf step
    Cv Kc K Cg hCv hKc hK hCg
  refine ⟨a₁, half, lt, ?_⟩
  filter_upwards [ev] with m bound
  intro a ha hn gr i R N M c count lat C P τ stop w₀ fit p s ν A earlyDomain D terminal hR fine sub ts tb pos late
  haveI : IsProbabilityMeasure (cond (iid ν M) A) := cond_isProbabilityMeasure pos
  let e := policyRegionKill T s earlyDomain (policyLongInterruptTick T i R N c C P p K terminal)
  let b := (m:ℝ)^(0.05:ℝ)
  let early := {w | ∃ u ≤ e w, b / 2 < ‖recordedOffset T s (List.ofFn w) u‖}
  have hearly := bound a ha hn gr i R N M c count lat P τ stop w₀ fit earlyDomain terminal hR fine sub ts tb pos
  have cover : {w | ∃ t ≤ policyRegionKill T s D terminal w, b < ‖recordedOffset T s (List.ofFn w) t‖} ⊆
      early ∪ policyLateCrossingFrom T i R N c C P p K G.step s earlyDomain D terminal := by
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

end ORRW.Theorem11.Coupling
