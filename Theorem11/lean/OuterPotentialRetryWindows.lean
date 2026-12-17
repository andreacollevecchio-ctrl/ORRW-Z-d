import OuterPotentialRetryTrial

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
universe u v
variable {d : ℕ} {I : Type u} {L : Type v} {F : Type*}
local notation "Row" => Rows I L

/-- A test of the actual marked record at the currently observed tick. -/
def outerMarkedPotential (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row)
    (D : Set (Cell d)) (Bp : ℝ) {m : ℕ} (w : Fin m → Row) (t : ℕ) : Prop :=
  let x := policyAt P (p ++ (List.ofFn w).take t)
  potentialAt ((policyCells x).filter (· ∈ D)) x.1.1 ≤ Bp * Real.log m

/-- A certificate may depend on the future of the observed tick. Only its implication
for the prefix predicate is needed; the actual rule never tests the certificate. -/
theorem outer_common_tick (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row)
    (D : Set (Cell d)) (Bp K : ℝ) {m : ℕ} (w : Fin m → Row) (j : ℕ)
    (cert : ℕ → Prop) (fit : j + freshH m ≤ m) (pos : 0 < freshH m)
    (count : (13:ℝ)/20 * freshH m ≤ rc cert j (freshH m))
    (potential : ∀ t, j ≤ t → t < j + freshH m → cert t →
      outerMarkedPotential T i R N c C P p D Bp w t)
    (fresh : policyFreshDense T i R N c C P p K w) :
    ∃ t, j ≤ t ∧ t < j + freshH m ∧ outerPotentialReady T i R N c C P p D Bp K w t := by
  have marked : (13:ℝ)/20 * freshH m ≤
      rc (outerMarkedPotential T i R N c C P p D Bp w) j (freshH m) :=
    count.trans (by exact_mod_cast rc_mono_pred _ _ j (freshH m) potential)
  have freshCount := fresh j (by simpa only [List.length_ofFn] using fit)
  obtain ⟨t, lo, hi, pot, fr⟩ := common_ready_exists
    (outerMarkedPotential T i R N c C P p D Bp w)
    (fun t => spliceReady T (policyAt P p).1.2.1 m K ((List.ofFn w).take t))
    j (freshH m) pos marked freshCount
  exact ⟨t, lo, hi, pot, fr⟩

/-- Retry on the whole regional clock, on the very same fresh path from the entrance.
The only marked input is a certificate count and its pointwise implication for potential. -/
theorem outer_potential_retry_suffix [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Bp K Cg : ℝ) (hBp : 0 ≤ Bp) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal → GreenBound T a ha Cg (m-1) →
    ∀ (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
      (P : CoverPolicy T i R N c C) (p : List Row) (D : Set (Cell d))
      (terminal : (Fin m → Row) → ℕ),
    let s := (policyAt P p).1
    let kill := policyRegionKill T s D terminal
    let μ := words (tickLaw I L a ha) m
    D ⊆ Metric.closedBall c (4*(R:ℝ)) →
    ProposalStoppingRule terminal → (∀ w, terminal w ≤ m) →
    (∀ w j, j+freshH m ≤ kill w →
      ∃ cert : ℕ → Prop, (13:ℝ)/20 * freshH m ≤ rc cert j (freshH m) ∧
        ∀ t, j ≤ t → t < j+freshH m → cert t →
          outerMarkedPotential T i R N c C P p D Bp w t) →
    μ.real {w | ¬ policyFreshDense T i R N c C P p K w} ≤ (m:ℝ)^(-1000:ℝ) →
    μ.real {w | ∃ t ≤ kill w, (m:ℝ)^(0.49:ℝ) <
      ‖recordedOffset T s (List.ofFn w) t‖} ≤ (m:ℝ)^(-7:ℝ) := by
  obtain ⟨a₁,half,lt,trials⟩ := outer_potential_observed_trial G noLoop holdHalf G.step
    G.step_nonneg step G.height G.reaches Bp K Cg hBp hK hCg
  refine ⟨a₁,half,lt,?_⟩
  filter_upwards [trials,retry_uniform.{max u v} G.step G.step_nonneg G.height,
    eventually_ge_atTop 3] with m trial retry hm
  intro a ha hn Gr i R N c C P p D terminal s kill μ sub ts tb certs freshBad
  let ready := outerPotentialReady T i R N c C P p D Bp K (m := m)
  let fail := recordedAttempt T s G.label G.height (m := m)
  have ks : ProposalStoppingRule kill := by
    apply firstRecordTick_stop _ _ ts
    intro t w z past
    rw [proposalReadPrefix_eq t w z past]
  have kb (w) : kill w ≤ m := (firstRecordTick_spec _ _).1.trans (tb w)
  have stay (w) (t) (ht : t < kill w) : (run T s ((List.ofFn w).take t)).1 ∈ D :=
    not_not.mp ((firstRecordTick_spec _ _).2.1 t ht)
  have known : ∀ t (w z : Fin m → Row), (∀ j : Fin m, j.val<t → w j=z j) → (ready w t ↔ ready z t) := by
    intro t w z past
    simp only [ready,outerPotentialReady,proposalReadPrefix_eq t w z past]
  have pos : 0 < freshH m := by
    unfold freshH
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < m)) _)
  let good : Set (Fin m → Row) := {w | policyFreshDense T i R N c C P p K w}
  have joint : μ.real (good ∩ {w | ∃ t ≤ kill w, (m:ℝ)^(0.05:ℝ) <
      ‖recordedOffset T s (List.ofFn w) t‖}) ≤ (m:ℝ)^(-450:ℝ) := by
    apply retry d Row m μ (fun w t => recordedOffset T s (List.ofFn w) t) ready fail kill ks kb
      known (recordedAttempt_known T s G.label G.height m) good
      (fun _ => by simp [recordedOffset,PathMaximum.pos,run])
      (fun w t ht => recordedOffset_step T s G.step step w t (ht.trans_le (kb w)))
      (fun _ _ _ late ne => Or.inr ⟨late,Or.inl ne⟩)
    · intro w hw j hj
      obtain ⟨cert, count, pot⟩ := certs w j hj
      exact outer_common_tick T i R N c C P p D Bp K w j cert (hj.trans (kb w)) pos count pot hw
    · intro k _ w
      exact trial a ha hn Gr i R N c C P p D kill sub ks kb stay k w
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have errorSub : {w | ∃ t ≤ kill w, (m:ℝ)^(0.49:ℝ) <
      ‖recordedOffset T s (List.ofFn w) t‖} ⊆
      (good ∩ {w | ∃ t ≤ kill w, (m:ℝ)^(0.05:ℝ) <
      ‖recordedOffset T s (List.ofFn w) t‖}) ∪ {w | ¬ policyFreshDense T i R N c C P p K w} := by
    rintro w ⟨t, ht, err⟩
    by_cases hw : w ∈ good
    · exact Or.inl ⟨hw,t,ht,(Real.rpow_le_rpow_of_exponent_le m1 (by norm_num)).trans_lt err⟩
    · exact Or.inr hw
  calc
    _ ≤ μ.real (_ ∪ _) := measureReal_mono errorSub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ (m:ℝ)^(-450:ℝ) + (m:ℝ)^(-1000:ℝ) := add_le_add joint freshBad
    _ ≤ (m:ℝ)^(-100:ℝ) := by
      have b := budget_arith m hm
      have z := Real.rpow_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) (-101:ℝ)
      linarith
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le m1 (by norm_num)

end ORRW.Theorem11.Coupling
