import FineReturnTail
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {Ξ : Type} [MeasurableSpace Ξ] {U : Finset (Cell d)}
open Metric

def FineCoverAt (F : Finset U) (m l : ℕ) : Prop :=
  ∃ S : Finset (Cell d), S.card ≤ m ∧ ∀ j ∈ F, ∃ x ∈ S, dist j.val x ≤ 10*l

noncomputable def fineLateCut (d m : ℕ) (r : ℝ) : ℕ :=
  ⌈max 1 (max (5*(r+10)^2) (32*m*cHit d*(r+10)^2))⌉₊

theorem fineLateCut_spec (d m : ℕ) (r : ℝ) :
    1 ≤ fineLateCut d m r ∧ 5*(r+10)^2 ≤ (fineLateCut d m r:ℝ) ∧
      32*(m:ℝ)*cHit d*(r+10)^2 ≤ (fineLateCut d m r:ℝ) := by
  have s : max 1 (max (5*(r+10)^2) (32*m*cHit d*(r+10)^2)) ≤
      (fineLateCut d m r:ℝ) := Nat.le_ceil _
  obtain ⟨p,rest⟩ := max_le_iff.mp s
  exact ⟨by exact_mod_cast p,max_le_iff.mp rest⟩

def lateFlag (B : OccupationBrownian d Ξ) (F : Finset U) (x : Cell d)
    (h N l : ℕ) (r : ℝ) : Set Ξ :=
  {b | ∃ i : ℕ, h < i ∧ i ≤ N ∧ ∃ j ∈ F, dist (x+B.path i b) j.val ≤ r*l}

/-- The same covering estimate controls a late return and the endpoint error.
The lower cutoff does not depend on the final horizon. -/
theorem fine_cover_late (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l : ℕ} (cover : FineCoverAt F m l) (big : d ≤ l)
    (x : Cell d) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    B.law.real (lateFlag B F x (fineLateCut d m r*l^2) N l r) ≤ 1/16 := by
  haveI := B.probability
  obtain ⟨S,sz,cov⟩ := cover
  let C := fineLateCut d m r
  let h := C*l^2
  let b := (r+10)*l
  obtain ⟨cp,lo,hi⟩ := fineLateCut_spec d m r
  have lp : 1 ≤ l := by omega
  have hp : 1 ≤ h := Nat.mul_pos cp (by positivity)
  have bp : 3*(d:ℝ) ≤ b := by
    have ld : (d:ℝ) ≤ l := by exact_mod_cast big
    unfold b
    nlinarith
  have size : 5*b^2 ≤ (h:ℝ) := by
    unfold h C b
    push_cast
    linarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg (l:ℝ))]
  let A (u : Cell d) := {z | ∃ i : ℕ, h < i ∧ i ≤ N ∧ ‖B.path (i:ℝ) z - (u-x)‖ ≤ b}
  have sub : lateFlag B F x h N l r ⊆ ⋃ u ∈ S, A u := by
    rintro z ⟨i,low,up,j,hj,near⟩
    obtain ⟨u,hu,close⟩ := cov j hj
    refine Set.mem_iUnion₂.mpr ⟨u,hu,i,low,up,?_⟩
    rw [show B.path (i:ℝ) z - (u-x) = x+B.path i z - u by abel,← dist_eq_norm]
    exact (dist_triangle _ j.val _).trans (by unfold b; linarith)
  refine (measureReal_mono sub).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun u _ => late_ball_visit B hd hp bp size (u-x) N)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  have hpos : (0:ℝ) < h := by exact_mod_cast hp
  have c0 := cHit_nonneg d
  have count : (S.card:ℝ) ≤ (m:ℝ) := by exact_mod_cast sz
  refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hpos]
  unfold h C b
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (l:ℝ))]
end ORRW.Theorem11.Coupling
