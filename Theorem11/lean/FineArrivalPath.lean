import FineTailProbability
import CoarseEscapePath
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)}

/-- A qualifying path at the start of the final continuation. -/
def fineArrival (F : Finset U) (z : Cell d) (l a k : ℕ) (H J : ℝ) :
    Set (Fin (k+1) → Cell d) :=
  {x | (∀ i, dist (x i) z ≤ (2*J+3)*(a*l:ℕ) ∧
        ∀ j ∈ F, 8*(l:ℝ) < dist (x i) j.val) ∧
        ∀ j ∈ F, H*l ≤ dist (x (Fin.last k)) j.val}

theorem measurable_fineArrival (F : Finset U) (z : Cell d) (l a k : ℕ) (H J : ℝ) :
    MeasurableSet (fineArrival F z l a k H J) := by
  unfold fineArrival
  simp only [Set.setOf_and,Set.setOf_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.inter
    (measurableSet_le ((measurable_pi_apply i).dist measurable_const) measurable_const) ?_) ?_
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((measurable_pi_apply i).dist measurable_const)
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const ((measurable_pi_apply _).dist measurable_const)

theorem measurable_fineLastGood (F : Finset U) (l a k n : ℕ) (D J : ℝ) :
    MeasurableSet {p : (Fin (k+1) → Cell d) × (Fin (n+1) → Cell d) |
      fineLastGood F l a n D J (p.1 (Fin.last k)) p.2} := by
  have mx : Measurable (fun p : (Fin (k+1) → Cell d) × (Fin (n+1) → Cell d) =>
      p.1 (Fin.last k)) := (measurable_pi_apply _).comp measurable_fst
  have mw (i : Fin (n+1)) : Measurable (fun p : (Fin (k+1) → Cell d) × (Fin (n+1) → Cell d) =>
      p.2 i) := (measurable_pi_apply i).comp measurable_snd
  unfold fineLastGood
  simp only [Set.setOf_and,Set.setOf_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.inter
    (measurableSet_le (mw i).norm measurable_const) ?_) ?_
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((mx.add (mw i)).dist measurable_const)
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const ((mx.add (mw _)).dist measurable_const)

theorem fineArrival_path {Ξ : Type} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    {F : Finset U} {z y : Cell d} {l a k n : ℕ} {H D J : ℝ} (jp : 0 ≤ J)
    {b : Ξ} (h : gridFrom B y 0 k b ∈ fineArrival F z l a k H J)
    (tail : fineLastGood F l a n D J (gridFrom B y 0 k b (Fin.last k))
      (fun i => B.path ((k+i.val:ℕ):ℝ) b - B.path (k:ℝ) b)) :
    fineEscapeEvent B F l z D ((3*J+4)*a) (k+n) y b := by
  let X (i : ℕ) := y+B.path i b
  let Y (i : Fin (n+1)) := B.path ((k+i.val:ℕ):ℝ) b - B.path (k:ℝ) b
  have base : gridFrom B y 0 k b (Fin.last k) = X k := by simp [gridFrom,X]
  have eq (i : Fin (n+1)) : gridFrom B y 0 k b (Fin.last k) + Y i = X (k+i.val) := by
    rw [base]
    unfold Y X
    abel
  have rad := (h.1 (Fin.last k)).1
  rw [base] at rad
  have slack := mul_nonneg jp (Nat.cast_nonneg (α:=ℝ) (a*l))
  constructor
  · intro i hi
    by_cases early : i ≤ k
    · have pair := h.1 ⟨i,by omega⟩
      simp only [gridFrom,Nat.zero_add] at pair
      refine ⟨pair.1.trans ?_,pair.2⟩
      push_cast at slack ⊢
      linarith only [slack,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) l)]
    let q : Fin (n+1) := ⟨i-k,by omega⟩
    have matchI : k+q.val = i := by unfold q; simp; omega
    change dist (X i) z ≤ _ ∧ ∀ j ∈ F, _ < dist (X i) j.val
    rw [← matchI,← eq q]
    refine ⟨?_,(tail.1 q).2⟩
    apply (dist_triangle _ (X k) z).trans
    rw [base,dist_eq_norm,add_sub_cancel_left]
    have move : ‖Y q‖ ≤ J*(a*l:ℕ) := (tail.1 q).1
    push_cast at move rad
    linarith only [move,rad,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) l)]
  · intro j hj
    have last := eq (Fin.last n)
    rw [Fin.val_last] at last
    change _ ≤ dist (X (k+n)) j.val
    rw [← last]
    exact tail.2 j hj
end ORRW.Theorem11.Coupling
