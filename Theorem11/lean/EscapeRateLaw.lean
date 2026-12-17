import BrownianIntegerReversal
import EscapeUniformity
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {Ξ Ψ : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ψ]
  {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (C : OccupationBrownian d Ψ)

/-- Measurable tests on a finite sequence of positions have the same probability
under every realization of one fixed rate. -/
theorem integer_event_of_rate_eq (h : B.rate = C.rate) (n : ℕ)
    (D : Set (Fin (n+1) → Cell d)) (hD : MeasurableSet D) :
    B.law.real {b | (fun i => B.path (i.val:ℝ) b) ∈ D} =
      C.law.real {b | (fun i => C.path (i.val:ℝ) b) ∈ D} := by
  have mb : Measurable (fun z (i : Fin (n+1)) => B.path (i.val:ℝ) z) :=
    measurable_pi_lambda _ fun _ => B.measurablePath _
  have mc : Measurable (fun z (i : Fin (n+1)) => C.path (i.val:ℝ) z) :=
    measurable_pi_lambda _ fun _ => C.measurablePath _
  exact congrArg ENNReal.toReal ((Measure.map_apply mb hD).symm.trans
    ((congrArg (fun μ => μ D) (integer_path_law_of_rate_eq B C h n)).trans (Measure.map_apply mc hD)))

theorem coarse_probability_of_rate_eq (h : B.rate = C.rate) (c : Cell d) (R : ℕ)
    (F : Finset U) (ell : ℝ) (t : ℕ) (y : Cell d) :
    B.law.real {b | coarseEscapeEvent B c R F ell t y b} =
      C.law.real {b | coarseEscapeEvent C c R F ell t y b} := by
  let D : Set (Fin (t+1) → Cell d) := {p |
    (∀ j : ℕ, ∀ hj : j ≤ t, ‖y + p ⟨j, Nat.lt_succ_of_le hj⟩ - c‖ ≤ 1.85 * R ∧
      ∀ u ∈ F, 8 * ell < dist (y + p ⟨j, Nat.lt_succ_of_le hj⟩) u.val) ∧
    ∀ j : ℕ, ∀ hj : j ≤ t, (t:ℝ) ≤ j + (R:ℝ)^2/25 →
       ‖y + p ⟨j, Nat.lt_succ_of_le hj⟩ - c‖ ≤ 0.8 * R}
  have m : MeasurableSet D := by
    unfold D
    simp only [Set.setOf_and,Set.setOf_forall]
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => MeasurableSet.inter
        (measurableSet_le (((measurable_const.add (measurable_pi_apply _)).sub
          measurable_const).norm) measurable_const) ?_
      exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
        measurableSet_lt measurable_const ((measurable_const.add (measurable_pi_apply _)).dist measurable_const)
    · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_le
          ((measurable_const.add (measurable_pi_apply _)).sub measurable_const).norm measurable_const
  exact integer_event_of_rate_eq B C h t D m

theorem fine_probability_of_rate_eq (h : B.rate = C.rate) (F : Finset U) (ell : ℝ)
    (z : Cell d) (D₁ M₁ : ℝ) (t : ℕ) (y : Cell d) :
    B.law.real {b | fineEscapeEvent B F ell z D₁ M₁ t y b} =
      C.law.real {b | fineEscapeEvent C F ell z D₁ M₁ t y b} := by
  let D : Set (Fin (t+1) → Cell d) := {p |
    (∀ j : ℕ, ∀ hj : j ≤ t, dist (y + p ⟨j,Nat.lt_succ_of_le hj⟩) z ≤ M₁ * ell ∧
      ∀ u ∈ F, 8 * ell < dist (y + p ⟨j,Nat.lt_succ_of_le hj⟩) u.val) ∧
    ∀ u ∈ F, 2 * D₁ * ell ≤ dist (y + p (Fin.last t)) u.val}
  have m : MeasurableSet D := by
    unfold D
    simp only [Set.setOf_and,Set.setOf_forall]
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => MeasurableSet.inter
        (measurableSet_le ((measurable_const.add (measurable_pi_apply _)).dist
          measurable_const) measurable_const) ?_
      exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
        measurableSet_lt measurable_const ((measurable_const.add (measurable_pi_apply _)).dist measurable_const)
    · exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const ((measurable_const.add (measurable_pi_apply _)).dist measurable_const)
  exact integer_event_of_rate_eq B C h t D m

/-- Construct the coarse support using the escape estimate for one motion. -/
theorem coarseSupportAt_of_one {c : Cell d} {R : ℕ} {F : Finset U} {ell : ℝ}
    {u z : Cell d} {w : ℝ} (hw : 0 ≤ w) (hu : dist u c ≤ 1.8 * R)
    (t : ℕ) (lo : (R:ℝ)^2/25 ≤ t) (hi : (t:ℝ) ≤ 3*(R:ℝ)^2)
    (mass : ∀ y ∈ Metric.closedBall z (3 * ell),
      w ≤ B.law.real {b | coarseEscapeEvent B c R F ell t y b}) :
    CoarseSupportAt B.rate c R F ell u z w := by
  refine ⟨hw,hu,fun _ _ C h => ⟨t,lo,hi,?_⟩⟩
  intro y hy
  rw [coarse_probability_of_rate_eq C B h]
  exact mass y hy

theorem fineSupportAt_of_one {par : FineEscapeParams} {F : Finset U} {ellN : ℕ}
    {z : Cell d} {w : ℝ} (hw : 0 ≤ w)
    (mass : ∀ y ∈ Metric.closedBall z (3 * (ellN:ℝ)),
      w ≤ B.law.real {b | fineEscapeEvent B F ellN z par.D₁ par.M₁ (par.T₁ * ellN^2) y b}) :
    FineSupportAt B.rate par F ellN z w := by
  refine ⟨hw,fun _ _ C h => ?_⟩
  intro y hy
  rw [fine_probability_of_rate_eq C B h]
  exact mass y hy
end ORRW.Theorem11.Coupling
