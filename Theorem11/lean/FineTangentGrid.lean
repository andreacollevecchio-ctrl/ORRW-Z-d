import FineArrivalContinue
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Metric

/-- The forward requirements are stated only on the observed grid.
Reversal puts the far point at the end, ready for the last continuation. -/
def fineTangentGrid (F : Finset U) (z : Cell d) (l a n : ℕ) (H J : ℝ) :
    Set (Fin (n+1) → Cell d) :=
  {x | dist (x (Fin.last n)) z ≤ 2*l ∧
    (∀ i, dist (x i) z ≤ (2*J+3)*(a*l:ℕ) ∧ ∀ j ∈ F, 8*(l:ℝ) < dist (x i) j.val) ∧
    ∀ j ∈ F, H*l ≤ dist (x 0) j.val}

theorem measurable_fineTangentGrid (F : Finset U) (z : Cell d) (l a n : ℕ) (H J : ℝ) :
    MeasurableSet (fineTangentGrid F z l a n H J) := by
  unfold fineTangentGrid
  simp only [Set.setOf_and,Set.setOf_forall]
  refine MeasurableSet.inter
    (measurableSet_le ((measurable_pi_apply _).dist measurable_const) measurable_const)
    (MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.inter
      (measurableSet_le ((measurable_pi_apply i).dist measurable_const) measurable_const) ?_) ?_)
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((measurable_pi_apply i).dist measurable_const)
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const ((measurable_pi_apply _).dist measurable_const)

theorem prepend_fine_arrival (B : OccupationBrownian d Ξ) {z y : Cell d}
    {F : Finset U} {l a n : ℕ} {H J : ℝ}
    (lp : 1 ≤ l) (ap : 1 ≤ a) (jp : 2 ≤ J)
    (clear : ∀ u ∈ F, 16*(l:ℝ) ≤ dist z u.val) :
    stayInside B y (closedBall z (6*l)) (l^2) ∩
      (gridFrom B y (l^2) n ⁻¹' backwardsTest n (fineTangentGrid F z l a n H J)) ⊆
      gridFrom B y 0 (l^2+n) ⁻¹' fineArrival F z l a (l^2+n) H J := by
  rintro b ⟨stay,tail⟩
  let X := fun j : Fin (n+1) => gridFrom B y (l^2) n b ⟨n-j.val,by omega⟩
  have good : X ∈ fineTangentGrid F z l a n H J := tail
  constructor
  · intro j
    simp only [gridFrom,Nat.zero_add]
    by_cases after : l^2 ≤ j.val
    · obtain ⟨i,_,eq⟩ := reversed_tail_at B y b (l^2) n j.val after (Nat.le_of_lt_succ j.isLt)
      change X i = _ at eq
      rw [← eq]
      exact good.2.1 i
    · have near := mem_closedBall.mp (stay j.val (le_of_not_ge after))
      have len : (l:ℝ) ≤ (↑(a*l:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left l ap
      exact ⟨near.trans (mul_le_mul (by linarith) len (by positivity) (by linarith)),
        prefix_flag_clearance lp clear near⟩
  · intro j hj
    have far := good.2.2 j hj
    simpa only [X,gridFrom,Nat.zero_add,Fin.val_last,Fin.val_zero,Nat.sub_zero] using far
end ORRW.Theorem11.Coupling
