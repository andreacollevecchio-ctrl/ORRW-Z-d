import BrownianFirstGrid
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- Recover the earliest absolute hit, strictly after the avoidance
window. A witness in the tail need not itself be the earliest one. -/
theorem coarseApproach_first (B : OccupationBrownian d Ξ) (y c : Cell d) (R l : ℕ)
    (F : Finset U) (ε : ℝ) {z : Ξ} (hz : z ∈ coarseApproach B y c R l F)
    (good : z ∉ largeGridJump B R (ε*l)) :
    ∃ n ≤ R^2, z ∈ coarseFirstReport B y c R l F ε n := by
  let h := coarseHold R
  let A := flagNeighbourhood F (16*l)
  let X := fun i : ℕ => y + B.path i z
  have init : gridFrom B y 0 h z ∈ coarsePrefix c R l F h := hz.1
  have tail : gridFrom B y h (R^2/2) z ∈
      visitGrid A (Metric.closedBall c (1.6*R)) (R^2/2) := hz.2
  have early (i : ℕ) (hi : i ≤ h) : dist (X i) c ≤ 0.7*R ∧ X i ∉ A := by
    have hh := init.2 ⟨i,by omega⟩
    simp only [gridFrom,Nat.zero_add] at hh
    refine ⟨hh.1,?_⟩
    rintro ⟨u,hu,small⟩
    exact (not_lt.mpr small) (hh.2 u hu)
  obtain ⟨j,hj,hit,stay⟩ := tail
  have endHit : X (h+j) ∈ A := hit
  have ex : ∃ i, X i ∈ A := ⟨h+j,endHit⟩
  let n := Nat.find ex
  have top : n ≤ h+j := Nat.find_min' ex endHit
  have lower : h < n := lt_of_not_ge (fun hn => (early n hn).2 (Nat.find_spec ex))
  have limit : h + R^2/2 ≤ R^2 := (coarseHold_bounds R).2.2
  have nr : n ≤ R^2 := by omega
  refine ⟨n,nr,?_⟩
  change gridFrom B y 0 n z ∈ coarseFirstGrid c R l F ε n
  have eq (i : Fin (n+1)) : gridFrom B y 0 n z i = X i.val := by
    simp only [X,gridFrom,Nat.zero_add]
  refine ⟨⟨lower,show n ≤ h+R^2/2 by omega⟩,?_,?_,?_,?_,?_⟩
  · simpa only [gridFrom,Fin.val_zero,Nat.zero_add] using init.1
  · intro i hi
    rw [eq]
    exact (early _ hi).1
  · intro i
    rw [eq]
    by_cases hi : i.val ≤ h
    · exact (early _ hi).1.trans (by linarith [Nat.cast_nonneg (α:=ℝ) R])
    · have hm : i.val-h ≤ j := by omega
      have dd : dist (X (h+(i.val-h))) c ≤ 1.6*R := Metric.mem_closedBall.mp (stay _ hm)
      rwa [Nat.add_sub_of_le (by omega : h ≤ i.val)] at dd
  · intro i
    rw [eq,eq]
    exact ⟨Nat.find_min ex i.isLt,short_grid_step B good (lt_of_lt_of_le i.isLt nr) y⟩
  · rw [eq,Fin.val_last]
    exact Nat.find_spec ex

theorem coarseApproach_start (B : OccupationBrownian d Ξ) (y c : Cell d) (R l : ℕ)
    (F : Finset U) {z : Ξ} (hz : z ∈ coarseApproach B y c R l F) :
    y ∈ Metric.closedBall c (R:ℝ) := by
  have init : gridFrom B y 0 (coarseHold R) z ∈ coarsePrefix c R l F (coarseHold R) := hz.1
  have h := init.1
  simp only [gridFrom,Fin.val_zero,Nat.zero_add,Nat.cast_zero,B.zero,add_zero] at h
  exact Metric.mem_closedBall.mpr (h.trans (by linarith [Nat.cast_nonneg (α:=ℝ) R]))

/-- The end of a report is within one allowed step of the closed
neighbourhood boundary in radial distance to its nearest flags. -/
theorem coarseFirstGrid_clearance {R l n : ℕ} {c : Cell d} {F : Finset U} {ε : ℝ}
    {x : Fin (n+1) → Cell d} (hx : x ∈ coarseFirstGrid c R l F ε n) :
    (∃ u ∈ F, dist (x (Fin.last n)) u.val ≤ 16*l) ∧
      ∀ u ∈ F, (16-ε)*l < dist (x (Fin.last n)) u.val := by
  refine ⟨hx.2.2.2.2.2,?_⟩
  intro u hu
  have pos : coarseHold R < n := hx.1.1
  let i : Fin n := ⟨n-1,by omega⟩
  have eq : i.succ = Fin.last n := Fin.ext (by simp only [i,Fin.val_succ,Fin.val_last]; omega)
  obtain ⟨out,step⟩ := hx.2.2.2.2.1 i
  have far : 16*(l:ℝ) < dist (x i.castSucc) u.val :=
    lt_of_not_ge (fun close => out ⟨u,hu,close⟩)
  rw [eq,dist_comm] at step
  linarith only [far, step, dist_triangle (x i.castSucc) (x (Fin.last n)) u.val]
end ORRW.Theorem11.Coupling
