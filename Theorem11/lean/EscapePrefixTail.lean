import EscapePrefixLaw
import EscapeObservedTail
import BrownianIntegerReversal
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Metric
variable {Ξ : Type} [MeasurableSpace Ξ]

/-- Exact continuation formula, with an arbitrary measurable path test. -/
theorem tangent_prefix_tail (B : OccupationBrownian d Ξ) (z y : Cell d)
    (l n : ℕ) {H : Set (Fin (n+1) → Cell d)} (mH : MeasurableSet H) :
    B.law (stayInside B y (closedBall z (6*l)) (l^2) ∩ (gridFrom B y (l^2) n ⁻¹' H)) =
      ∫⁻ x, B.law (gridFrom B x 0 n ⁻¹' H) ∂(confinedPrefixLaw B y z l) := by
  haveI := B.probability
  let k := l^2
  let Z := fun b (j : Fin (k+1)) => B.path (j.val:ℝ) b
  let W := fun b (j : Fin (n+1)) => B.path ((k+j.val:ℕ):ℝ) b - B.path (k:ℝ) b
  let X := fun x : Fin (k+1) → Cell d => y + x (Fin.last k)
  let G := {x : Fin (k+1) → Cell d | ∀ j, y + x j ∈ closedBall z (6*l)}
  let add := fun p : Cell d × (Fin (n+1) → Cell d) => fun j => p.1 + p.2 j
  have mz : Measurable Z := measurable_pi_lambda _ fun _ => B.measurablePath _
  have mw : Measurable W := measurable_pi_lambda _ fun _ =>
    (B.measurablePath _).sub (B.measurablePath _)
  have mx : Measurable X := measurable_const.add (measurable_pi_apply _)
  have mg : MeasurableSet G := by
    unfold G
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j =>
      (measurable_const.add (measurable_pi_apply _)) measurableSet_closedBall
  have ma : Measurable add := measurable_pi_lambda _ fun j =>
    measurable_fst.add ((measurable_pi_apply j).comp measurable_snd)
  have pre : Z ⁻¹' G = stayInside B y (closedBall z (6*l)) (l^2) := by
    ext b
    constructor
    · intro q j hj
      exact q ⟨j,Nat.lt_succ_of_le hj⟩
    · intro q j
      exact q j.val (Nat.le_of_lt_succ j.isLt)
  have post : ((fun b => (X (Z b),W b)) ⁻¹' (add ⁻¹' H)) = gridFrom B y (l^2) n ⁻¹' H := by
    have eq (b) : add (X (Z b),W b) = gridFrom B y (l^2) n b := by
      funext i
      simp only [X,Z,W,add,Fin.val_last,gridFrom,k]
      abel
    ext b
    exact iff_of_eq (congrArg (fun w => w ∈ H) (eq b))
  have h := observed_tail_formula B.law Z W X mz mw mx (indep_past_block B k n) mg (ma mH)
  rw [pre,post] at h
  refine h.trans ?_
  have law : B.law.map W = B.law.map (fun b (j : Fin (n+1)) => B.path (j.val:ℝ) b) := by
    have shift : W = fun b (j : Fin (n+1)) => (shiftBM B k).path (j.val:ℝ) b := by
      funext b j
      exact (shiftBM_path B k j.val b).symm
    rw [shift]
    exact integer_path_law_of_rate_eq (shiftBM B k) B rfl n
  apply lintegral_congr
  intro x
  rw [law,Measure.map_apply (measurable_pi_lambda _ fun _ => B.measurablePath _)
    (measurable_prodMk_left (ma mH))]
  unfold gridFrom
  simp only [Nat.zero_add,Set.preimage_preimage,Function.comp_def,add]
end ORRW.Theorem11.Coupling
