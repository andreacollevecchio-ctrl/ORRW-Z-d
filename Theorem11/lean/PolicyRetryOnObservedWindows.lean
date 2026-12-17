import PolicyObservedRetryTrial

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization ORRW.PolicyRecord ORRW.ChildRestriction
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

universe u v
variable {d : ℕ} {I : Type u} {L : Type v} {F : Type*}
local notation "Row" => Rows I L

/-- Stop at the first departure from the comparison region or the prescribed terminal clock. -/
noncomputable def policyRegionKill (T : Table (Cell d) I L) (s : St (Cell d) I)
    (D : Set (Cell d)) {m : ℕ} (terminal : (Fin m → Row) → ℕ) (w : Fin m → Row) : ℕ :=
  firstRecordTick (fun t => (run T s ((List.ofFn w).take t)).1 ∉ D) (terminal w)

/-- Joint event on the unread rows. The error includes the first exit or terminal tick. -/
def policyWindowOffsetEvent (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) : Set (Fin m → Row) :=
  {w | ∀ j, j+freshH m ≤ kill w → ∃ t, j ≤ t ∧ t < j+freshH m ∧ policyJointReady T i R N c C P p K w t} ∩
  {w | ∃ t ≤ kill w, (m:ℝ)^(0.05:ℝ) < ‖recordedOffset T (policyAt P p).1 (List.ofFn w) t‖}

/-- Read the suffix at a positive-mass observed cut. Its actual initial marks come from the retained
policy. Subject to the earlier Green estimate the joint error costs m^(-450) on that atom. -/
theorem policy_offset_on_observed_windows [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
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
      policyWindowOffsetEvent T i R N c C P p K (policyRegionKill T s D terminal)) ≤
      (m:ℝ)^(-450:ℝ) := by
  obtain ⟨a₁,half,lt,trials⟩ := policy_observed_retry_trial hd G noLoop holdHalf G.step G.step_nonneg
    step G.height G.reaches Cv Kc K Cg hCv hKc hK hCg
  refine ⟨a₁,half,lt,?_⟩
  filter_upwards [trials,retry_uniform.{max u v} G.step G.step_nonneg G.height] with m trial retry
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
  let event := policyWindowOffsetEvent T i R N c C P p K kill
  have unread := fresh_event_conditional ν τ stop w₀ fit pos event (Set.toFinite event).measurableSet
  change ((cond (iid ν M) A) (_ ⁻¹' event)).toReal ≤ _
  rw [unread]
  apply retry d Row m (words ν m) (fun w t => recordedOffset T s (List.ofFn w) t) ready fail kill ks kb
    known (recordedAttempt_known T s G.label G.height m) _ (fun _ => by simp [recordedOffset,PathMaximum.pos,run])
    (fun w t ht => recordedOffset_step T s G.step step w t (ht.trans_le (kb w)))
    (fun _ _ _ late ne => Or.inr ⟨late,Or.inl ne⟩) (fun _ good => good)
  intro k _ w
  exact trial a ha hn Gr i R N c count lat P p kill hR fine ks kb stay k w

end ORRW.Theorem11.Coupling
