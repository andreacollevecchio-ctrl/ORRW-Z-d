import RecordedReadySupport
import RecordedComparisonBudget

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

/-- Supply the one-attempt clause of the concrete retry budget from the earlier Green
horizon, the finite-table geometry, and the quantitative weak-reinforcement condition. -/
theorem recorded_inputs_of_previous_green {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i)) (a : ℝ≥0∞) (ha : a≤1) (weak : 2⁻¹≤a)
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (h : ℕ) (height : ∀ i, G.parent^[h] i=G.root)
    (J : ℝ) (J0 : 0≤J) (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ J)
    (i : I) (x : Cell d) (b cap : ℕ) (B K C α coverC P : ℝ) (C0 : 0≤C)
    (p : List Row) (Gr : GreenBound T a ha C (b^2-1)) (big : 1≤Real.log (b^2:ℕ))
    (small : 2*(1-a.toReal)*C*(3*(1+J)^2)^h*(B+K+3) ≤ α) :
    let m := b^2
    let s := recordedState T i p p.length
    let ν := tickLaw I L a ha
    let μ := iid ν m
    let c := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    (∃ U : Finset (Cell d), (U.card:ℝ) ≤ coverC*((m:ℝ)+1)^d ∧
      (∀ v : Fin m → Row, ∀ t≤m, pos T s.2.1 (List.ofFn v) t ∈ U) ∧
      (∀ u ∈ U, μ.real (freshCentreBad T s.2.1 K m u) ≤ (freshB m:ℝ)^(-P))) →
    RecordedLocalInputs T i ν x B K coverC P c α h G.label cap b p := by
  intro m s ν μ c fresh
  refine ⟨?_,fresh⟩
  intro k _ w start H live mass
  let D := {y | ‖y-s.1‖ ≤ (b:ℝ)/2}
  let ready := jointUsable T i b B K p
  let fail := recordedAttempt T s G.label h (m := m)
  let kill := recordedKill T i x cap b p (m := m)
  have readyNow : ready w (start w) := by
    cases k with
    | zero => exact (firstRecordTick_spec (ready w) (kill w)).2.2 live
    | succ k => exact ((firstRecordTick_spec _ (kill w)).2.2 live).2
  have stop : ProposalStoppingRule start := (retryClockRules ready fail kill
    (recordedKill_stop T i x cap b p m)
    (by intro t u v known; simp only [ready,jointUsable,proposalReadPrefix_eq t u v known])
    (recordedAttempt_known T s G.label h m) k).1
  have bound (v) : start v ≤ m :=
    (retryStart_bounded (ready v) (fail v) (kill v) k).trans (recordedKill_le T i x cap b p v)
  let V := (3*(1+J)^2)^h*(2+(B+K+1)*Real.log m)
  have supports := ready_block_support T J J0 step i x b cap B K p w (start w) live readyNow h
  choose A mark1 mark2 pot using supports
  have ha1 : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have da : 0 ≤ 1-a.toReal := sub_nonneg.mpr ha1
  have weight : 0 ≤ 2*(1-a.toReal)*C*(3*(1+J)^2)^h := by positivity
  have vb : 2*(1-a.toReal)*C*V ≤ α*Real.log m := by
    have large : 2+(B+K+1)*Real.log m ≤ (B+K+3)*Real.log m := by dsimp [m]; linarith
    calc
      _ = (2*(1-a.toReal)*C*(3*(1+J)^2)^h)*(2+(B+K+1)*Real.log m) := by dsimp [V]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left large weight
      _ ≤ α*Real.log m := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right small (by dsimp [m]; linarith)
  have result := attempt_clause_of_previous_green G noLoop a ha weak holdHalf (internalState D s)
    h m (m+(h+m)) le_rfl height start kill stop bound (recordedKill_le T i x cap b p) w
    A C V α C0 Gr (fun z _ => ⟨mark1 z,mark2 z,pot z⟩) vb mass
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond μ H) := cond_isProbabilityMeasure mass
  exact result.2.trans (measureReal_mono (μ := ProbabilityTheory.cond μ H)
    (recorded_internal_success T i x cap b p G.label h start))

#print axioms recorded_inputs_of_previous_green
end ORRW.Theorem11.Coupling
