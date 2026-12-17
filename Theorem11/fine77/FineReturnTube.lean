import EscapeSupport
import FineSwitchScale
import TangentShadow
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

open ORRW.InnerHitContinuation Tangent
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- A quarter of the tube probability is the final multiplier on a
rounded fine weight. There is no dependence on the fine mesh. -/
noncomputable def returnFactor (d : ℕ) (δ : ℝ) := tubeP d 2 (2*δ) / 4

theorem returnFactor_range (d : ℕ) (δ : ℝ) : returnFactor d δ ∈ Ioc (0:ℝ) 1 := by
  unfold returnFactor
  exact ⟨by linarith [tubeP_pos d 2 (2*δ)],by linarith [tubeP_le_one d 2 (2*δ)]⟩

theorem return_shadow (B : OccupationBrownian d Ξ) {R : ℕ} {x : Cell d}
    {δ t err reward ell : ℝ} (hr : 1 ≤ R) (hd : 0 < δ) (hu : δ ≤ 0.001)
    (hx : ‖x‖ ≤ t*R) (he : err ≤ (2*δ)*R/8) (pay : reward ≤ (R:ℝ)^2)
    {w : Ξ} (ev : w ∈ excTube B ((2*δ)*R/8) R (2*R^2) x) :
    Shadow (Metric.closedBall 0 ((t+δ)*R)) ∅ ell R err reward
      (fun k => x+B.path k w) (2*R^2) := by
  have rp : (0:ℝ) < R := Nat.cast_pos.mpr hr
  have close (k : ℕ) (hk : k < 2*R^2) :
      ‖x+B.path k w‖ ≤ ‖x+lineTo R x k‖ + (2*δ)*R/8 := by
    have dist' : dist (x+B.path k w) (x+lineTo R x k) ≤ 2*δ*R/8 := by
      rw [dist_add_left,dist_eq_norm]; exact ev _ hk.le
    exact walk_norm_le dist' le_rfl
  constructor
  · intro k hk y near
    refine ⟨?_,by simp [avoidsAt]⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith only [walk_norm_le near le_rfl,close k hk,norm_add_lineTo_le R hr x k,
      hx,he,mul_pos hd rp]
  · have inc : Finset.Ico (R^2) (2*R^2) ⊆ (Finset.range (2*R^2)).filter
        (fun k => ‖x+B.path k w‖+err < (R:ℝ)) := by
      intro k hk
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
      have h := close k hi
      rw [add_lineTo_eq_zero R hr x lo,norm_zero] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,by
        linarith only [h,he,rp,mul_le_mul_of_nonneg_right hu rp.le]⟩
    apply pay.trans
    have sz : (Finset.Ico (R^2) (2*R^2)).card = R^2 := by rw [Nat.card_Ico]; omega
    exact_mod_cast sz.ge.trans (Finset.card_le_card inc)

theorem fineEvent_measurable {U : Finset (Cell d)} (B : OccupationBrownian d Ξ)
    (F : Finset U) (r : ℝ) (z : Cell d) (D M : ℝ) (n : ℕ) (y : Cell d) :
    MeasurableSet {w | fineEscapeEvent B F r z D M n y w} := by
  have distM (k : ℕ) (a : Cell d) : Measurable fun w => dist (y+B.path k w) a :=
    (measurable_const.add (B.measurablePath k)).dist measurable_const
  unfold fineEscapeEvent
  simp only [setOf_and,setOf_forall]
  exact MeasurableSet.inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.inter
      (measurableSet_le (distM _ _) measurable_const)
      (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
        measurableSet_lt measurable_const (distM _ _)))
    (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (distM _ _))

end ORRW.Theorem11.Coupling.OuterEntrance
