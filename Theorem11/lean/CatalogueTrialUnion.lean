import ControllerTriggers

open MeasureTheory Finset ORRW.DeterministicTrialLists
open scoped Classical
namespace ORRW.ControllerTriggers
variable {A X J Pt Ann : Type*} [PseudoMetricSpace X] {N Jstar Jp M F₀ : ℕ}

/-- The single charge for a trigger outside the two previously budgeted events.
The occupation exception is removed pointwise, before applying the list union bound. -/
theorem trigger_mem_list
    (centre : J → X) (point : J → Pt → X) (test : Option Ann → Test (Fin N → A) J)
    (escape : Option Ann → Finset J → J → X → ℝ → Prop) (cEscape : Option Ann → ℝ)
    (extra : Code (Option Ann) J Pt Jstar Jp M → (Fin N → A) → ℕ → Prop)
    (tag : Option Ann) (u : Fin N → A)
    (pos : 0 < (test tag).ell) (denom : 2 * Jp + 2 ≤ M)
    (large : 2 * ((F₀ : ℝ) + 1) ≤ cEscape tag * Real.sqrt (test tag).threshold)
    (noFail : ¬FailureTuple centre (test tag).ell F₀ ((test tag).record u) ((test tag).stop centre u))
    (geometry : ∀ S ⊆ (test tag).finalFlags centre u,
      separated centre ((test tag).ell / 10) S → S.card ≤ Jstar)
    (witness : Nonempty (EscapeWitness centre point ((test tag).finalFlags centre u) (test tag).ell
        (cEscape tag) (test tag).threshold Jp (escape tag ((test tag).finalFlags centre u))))
    (noExtra : ∀ l : Code (Option Ann) J Pt Jstar Jp M, l.1 = tag →
      (∀ i h, l.2.1 i = some h → h ∈ (test tag).finalFlags centre u) →
      FlagClear centre point l (test tag).ell ((test tag).finalFlags centre u) →
      ∀ t < (test tag).stop centre u, ¬ extra l u t) :
    u ∈ ⋃ l, badList centre point test escape cEscape extra l := by
  let D := test tag
  let t := D.stop centre u
  obtain ⟨geo⟩ := witness
  obtain ⟨l,htag,model,netIn,clean,visits,notFailed,weights,total⟩ :=
    construct_trigger_code centre point tag (D.record u) D.tracked D.spend t F₀ D.threshold
      D.ell (cEscape tag) pos denom large noFail geometry geo
  have hD : test l.1 = D := congrArg test htag
  have safe : FlagClear centre point l (test l.1).ell ((test l.1).finalFlags centre u) := by
    simpa only [hD] using clean
  have hstop : listStop centre point (test l.1) l (extra l u) u = t := by
    rw [listStop_eq_of_clear centre point (test l.1) l (extra l u) u safe
      (by simpa only [hD] using notFailed) (by rw [hD]; exact noExtra l htag netIn clean),hD]
  have finalIn : D.finalFlags centre u ⊆ D.tracked := filter_subset _ _
  refine Set.mem_iUnion.mpr ⟨l, ⟨weights, ?_, ?_⟩, ?_⟩
  · simpa only [htag] using total
  · refine ⟨D.finalFlags centre u, ?_, netIn, ?_, ?_⟩
    · rw [hD]; exact finalIn
    · rw [hD]; exact clean
    · rw [hD,htag]; exact model
  · unfold listSpent
    rw [hstop,hD]
    exact visits

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype J] [Fintype Pt] [Fintype Ann]

theorem trial_union_cost
    (μ : Measure (Fin N → A)) [IsProbabilityMeasure μ]
    (centre : J → X) (point : J → Pt → X) (test : Option Ann → Test (Fin N → A) J)
    (escape : Option Ann → Finset J → J → X → ℝ → Prop) (cEscape : Option Ann → ℝ)
    (extra : Code (Option Ann) J Pt Jstar Jp M → (Fin N → A) → ℕ → Prop)
    (B : Budget (Option Ann) test cEscape) (d : ℕ) (P : ℝ)
    (packing : CataloguePacking Ann J Pt B.R d Jstar Jp M)
    (slack : (d * Jstar + 4 * d * Jp + 2 : ℕ) + P + 5 ≤ B.C₀)
    (trials : ∀ l : Code (Option Ann) J Pt Jstar Jp M, Ready centre point test escape cEscape l →
      ListTrials μ centre point (test l.1) l (extra l) B.cap B.H
        (B.c₀ * B.R ^ 2 / 2) B.C B.c (B.factor l.1)) :
    μ.real (⋃ l, badList centre point test escape cEscape extra l) ≤ B.R ^ (-P-5) := by
  let bad := badList centre point test escape cEscape extra
  have listBound (l : Code (Option Ann) J Pt Jstar Jp M) : μ.real (bad l) ≤ B.R ^ (-B.C₀) :=
    badList_bound μ centre point test escape cEscape extra B l (trials l)
  have size := catalogue_card_le (S := Option Ann) (Cell := J) (Pt := Pt)
    d Jstar Jp M B.R B.R1.le packing.CS packing.CC packing.CP
    packing.CS0 packing.CC0 packing.tags packing.centres packing.points packing.constant
  calc
    _ ≤ ∑ l, μ.real (bad l) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _l : Code (Option Ann) J Pt Jstar Jp M, B.R ^ (-B.C₀) := sum_le_sum fun l _ => listBound l
    _ = (Fintype.card (Code (Option Ann) J Pt Jstar Jp M) : ℝ) * B.R ^ (-B.C₀) := by simp
    _ ≤ B.R ^ (d * Jstar + 4 * d * Jp + 2) * B.R ^ (-B.C₀) :=
      mul_le_mul_of_nonneg_right size (Real.rpow_nonneg (zero_lt_one.trans B.R1).le _)
    _ ≤ _ := catalogue_rate B.R B.C₀ P _ B.R1 slack
end ORRW.ControllerTriggers
