import FineLandingSplit
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

/-- Buffered reports use all l² increments after the landing. -/
def buffered (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) : Set Ξ :=
  ⋃ j ∈ Finset.range ((a*l)^2),
    report B y F l a H J (j+1) ∩ Gk B (l^2) ((l:ℝ)/4) (j+1)

theorem measurable_buffered (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) : MeasurableSet (buffered B y F l a H J) :=
  Finset.measurableSet_biUnion _ fun _ _ =>
    (measurable_report ..).inter (measurableSet_Gk ..)

/-- Pathwise interface for the rounding and tangent-net argument. The
first hit may be at (a*l)². The last allowed continuation time is n+l². -/
theorem buffered_iff (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) (b : Ξ) :
    let X := fun i : ℕ => y+B.path i b
    b ∈ buffered B y F l a H J ↔
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ (a*l)^2 ∧
      (∀ u ∈ F, H*l ≤ dist y u.val) ∧
      (∀ i < n, ∀ u ∈ F, 16*(l:ℝ) < dist (X i) u.val) ∧
      (∃ u ∈ F, dist (X n) u.val ≤ 16*l) ∧
      (∀ i ≤ n, dist (X i) y ≤ J*(a*l:ℕ)) ∧
      dist (X (n-1)) (X n) ≤ (l:ℝ)/4 ∧
      (∀ i ≤ l^2, dist (X (n+i)) (X n) ≤ (l:ℝ)/4) := by
  intro X
  have move (i j : ℕ) : dist (X i) (X j) = ‖B.path i b - B.path j b‖ := by
    unfold X
    rw [dist_add_left,dist_eq_norm]
  constructor
  · intro hb
    obtain ⟨i,hi,rep,after⟩ := Set.mem_iUnion₂.mp hb
    obtain ⟨start,⟨miss,hit⟩,stay,step⟩ := (report_iff ..).mp rep
    refine ⟨i+1,by omega,Finset.mem_range.mp hi,start,?_,hit,
      fun j hj => mem_closedBall.mp (stay j hj),?_,?_⟩
    · intro j hj u hu
      exact lt_of_not_ge fun h => miss j hj ⟨u,hu,h⟩
    · rw [dist_comm]
      exact step
    · intro j hj
      rw [move]
      exact after j hj
  · rintro ⟨n,lo,hi,start,miss,hit,stay,step,after⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hi,(report_iff ..).mpr
      ⟨start,⟨?_,hit⟩,fun i h => mem_closedBall.mpr (stay i h),?_⟩,?_⟩
    · rintro i h ⟨u,hu,near⟩
      exact not_le_of_gt (miss i h u hu) near
    · rw [dist_comm] at step
      exact step
    · intro i h
      exact (move _ _).symm.trans_le (after i h)

theorem buffer_probability (B : OccupationBrownian d Ξ) (hd : 1 ≤ d) (y : Cell d)
    (F : Finset U) {l : ℕ} (big : tubeR0 d 0 2 ≤ l) (a : ℕ) (H J : ℝ) :
    ENNReal.ofReal (tubeP d 0 2) * B.law (landed B y F l a H J) ≤
      B.law (buffered B y F l a H J) := by
  let D := fun j => report B y F l a H J (j+1) ∩ Gk B (l^2) ((l:ℝ)/4) (j+1)
  have disj : (↑(Finset.range ((a*l)^2)) : Set ℕ).PairwiseDisjoint D := by
    intro i hi j hj ne
    exact (report_disjoint B y F l a H J hi hj ne).mono
      Set.inter_subset_left Set.inter_subset_left
  have mes (j) (_ : j ∈ Finset.range ((a*l)^2)) : MeasurableSet (D j) :=
    (measurable_report ..).inter (measurableSet_Gk ..)
  unfold landed buffered
  rw [measure_biUnion_finset disj mes,measure_biUnion_finset
    (report_disjoint B y F l a H J) (fun _ _ => measurable_report ..),Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => grid_report_buffer B hd y (j+1) l big _
    (measurable_reportGrid ..)

theorem buffer_volume (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    (F : Finset U) {l : ℕ} (big : tubeR0 d 0 2 ≤ l) (a : ℕ) (H J : ℝ) :
    ENNReal.ofReal (tubeP d 0 2) * (∫⁻ y, B.law (landed B y F l a H J) ∂volume) ≤
      ∫⁻ y, B.law (buffered B y F l a H J) ∂volume := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => buffer_probability B hd y F big a H J
end FineBridge
end ORRW.Theorem11.Coupling
