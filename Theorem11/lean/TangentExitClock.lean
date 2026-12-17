import RadialRecord
import StoppedOccupation

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling.TangentExit
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- First radius test at an integer tick, capped at m. A hit exactly at
the deadline and absence of a hit both give the value m. -/
noncomputable def clock (B : OccupationBrownian d Ξ) (x : Cell d) (R : ℝ)
    (m : ℕ) (w : Ξ) : ℕ :=
  firstRecordTick (fun j => R ≤ ‖x+B.path j w‖) m

variable (B : OccupationBrownian d Ξ) (x : Cell d) (R : ℝ) (m : ℕ)

theorem clock_spec (w : Ξ) :
    0 ≤ clock B x R m w ∧ clock B x R m w ≤ m ∧
    (∀ i < clock B x R m w, ‖x+B.path i w‖ < R) ∧
    (clock B x R m w < m → R ≤ ‖x+B.path (clock B x R m w) w‖) := by
  have h := firstRecordTick_spec (fun j => R ≤ ‖x+B.path j w‖) m
  exact ⟨Nat.zero_le _,h.1,fun i hi => lt_of_not_ge (h.2.1 i hi),h.2.2⟩

/-- The event that pays for step j+1 is determined by ticks 0 through j. -/
theorem clock_live (w : Ξ) (j : ℕ) :
    j < clock B x R m w ↔ j < m ∧ ∀ i ≤ j, ‖x+B.path i w‖ < R := by
  obtain ⟨_,cap,pre,post⟩ := clock_spec B x R m w
  refine ⟨fun h => ⟨h.trans_le cap,fun i hi => pre i (hi.trans_lt h)⟩,?_⟩
  rintro ⟨lt,inside⟩
  exact lt_of_not_ge (fun le => (not_lt.mpr (post (le.trans_lt lt))) (inside _ le))

theorem measurable_clock : Measurable (clock B x R m) := by
  apply measurable_of_Ioi
  intro j
  have eq : clock B x R m ⁻¹' Ioi j =
      {w | j < m ∧ ∀ i ≤ j, ‖x+B.path i w‖ < R} := Set.ext fun w => clock_live B x R m w j
  rw [eq]
  simp only [setOf_and,setOf_forall]
  exact MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => measurableSet_lt
      (measurable_const.add (B.measurablePath i)).norm measurable_const)

theorem integrable_clock :
    Integrable (fun w => (clock B x R m w : ℝ)) B.law := by
  haveI := B.probability
  refine (integrable_const (μ:=B.law) (m:ℝ)).mono'
    ((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp
      (measurable_clock B x R m)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (clock_spec B x R m w).2.1

theorem integrable_normalized (r : ℝ) :
    Integrable (fun w => (clock B x R m w:ℝ)/r^2) B.law :=
  (integrable_clock B x R m).div_const _

/-- Strict outer test on all ticks before the deadline, with the error
added to the position norm. -/
def timeout (O e : ℝ) : Set Ξ := {w | ∀ i < m, ‖x+B.path i w‖ + e < O}

theorem measurable_timeout (O e : ℝ) : MeasurableSet (timeout B x m O e) := by
  unfold timeout
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((measurable_const.add (B.measurablePath i)).norm.add
      measurable_const) measurable_const

theorem timeout_subset (O : ℝ) {e : ℝ} (he : 0 ≤ e) :
    timeout B x m O e ⊆ {w | clock B x (O+e) m w = m} := by
  intro w hw
  obtain ⟨_,cap,_,post⟩ := clock_spec B x (O+e) m w
  refine le_antisymm cap (le_of_not_gt fun early => ?_)
  linarith only [hw _ early,post early,he]

theorem timeout_payment (O : ℝ) {e : ℝ} (he : 0 ≤ e) :
    B.law.real (timeout B x m O e) * (m:ℝ) ≤
      ∫ w, (clock B x (O+e) m w:ℝ) ∂B.law := by
  haveI := B.probability
  have ms := measurable_timeout B x m O e
  rw [← smul_eq_mul,← integral_indicator_const (m:ℝ) ms]
  refine integral_mono ((integrable_const _).indicator ms)
    (integrable_clock B x (O+e) m) fun w => ?_
  by_cases h : w ∈ timeout B x m O e
  · have eq : clock B x (O+e) m w = m := timeout_subset B x m O he h
    rw [indicator_of_mem h,eq]
  · rw [indicator_of_not_mem h]
    exact Nat.cast_nonneg _

end ORRW.Theorem11.Coupling.TangentExit
