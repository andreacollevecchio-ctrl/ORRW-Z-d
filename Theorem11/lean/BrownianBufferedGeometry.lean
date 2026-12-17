import BrownianFirstBuffer
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- The geometric information needed for rounding holds simultaneously
at every allowed time in the block after the first hit. -/
theorem coarseBuffered_geometry {B : OccupationBrownian d Ξ} {y c : Cell d}
    {R l : ℕ} {F : Finset U} {z : Ξ} (lp : 1 ≤ l) (fit : 32*(l:ℝ) ≤ R)
    (hz : z ∈ coarseBuffered B y c R l F) :
    let X := fun i : ℕ => y + B.path (i:ℝ) z
    ∃ n : ℕ, coarseHold R < n ∧ n ≤ R^2 ∧
      (∀ i ≤ coarseHold R, dist (X i) c ≤ 0.7*R) ∧
      (∀ i ≤ n+l^2, dist (X i) c ≤ 1.7*R ∧ ∀ u ∈ F, 14*(l:ℝ) < dist (X i) u.val) ∧
      ∃ w : Cell d, dist w c ≤ 1.6*R ∧
        Metric.infDist w ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16*l ∧
        ∀ i : ℕ, n ≤ i → i ≤ n+l^2 → dist (X i) w ≤ (l:ℝ)/2 := by
  intro X
  obtain ⟨n,nh,past,next⟩ := Set.mem_iUnion₂.mp hz
  have grid : gridFrom B y 0 n z ∈ coarseFirstGrid c R l F (1/4) n := past
  have low := grid.1.1
  have eq (i : Fin (n+1)) : gridFrom B y 0 n z i = X i.val := by
    simp only [gridFrom,Nat.zero_add,X]
  have late (i) (hi : n ≤ i) (ht : i ≤ n+l^2) : dist (X i) (X n) ≤ (l:ℝ)/4 := by
    have b := next (i-n) (by omega)
    rw [Nat.add_sub_of_le hi] at b
    unfold X
    rw [dist_add_left,dist_eq_norm]
    exact b
  obtain ⟨w,loc,close,level,_,clear⟩ := coarseFirstGrid_tangent grid
  rw [eq,Fin.val_last] at close
  have on (i) (hi : n ≤ i) (ht : i ≤ n+l^2) : dist (X i) w ≤ (l:ℝ)/2 :=
    (dist_triangle _ (X n) w).trans (by linarith only [late i hi ht,close])
  refine ⟨n,low,Nat.le_of_lt_succ (Finset.mem_range.mp nh),?_,?_,w,loc,level,on⟩
  · intro i hi
    have hi' := grid.2.2.1 ⟨i,by omega⟩ hi
    rwa [eq] at hi'
  · intro i hi
    have pl : (1:ℝ) ≤ l := by exact_mod_cast lp
    rcases lt_or_ge i n with h|h
    · have bound := grid.2.2.2.1 ⟨i,by omega⟩
      have miss := (grid.2.2.2.2.1 ⟨i,h⟩).1
      rw [eq] at bound miss
      refine ⟨bound.trans (by linarith),?_⟩
      intro u hu
      have p : 16*(l:ℝ) < dist (X i) u.val := lt_of_not_ge (fun e => miss ⟨u,hu,e⟩)
      linarith only [pl,p]
    · have b := on i h hi
      refine ⟨(dist_triangle _ w _).trans (by linarith only [loc,b,fit,pl]),?_⟩
      intro u hu
      rw [dist_comm] at b
      linarith only [dist_triangle w (X i) u.val, b, clear u hu, pl]

/-- The least positive multiple is used. A hit on a grid tick remains
at that tick. The index upper bound is the integer ceiling of R²/ℓ². -/
theorem coarse_round_index {R n l : ℕ} (lp : 1 ≤ l) (np : 1 ≤ n) (top : n ≤ R^2) :
    ∃ q ∈ Finset.Icc 1 ((R^2-1)/l^2+1),
      n ≤ q*l^2 ∧ q*l^2 < n+l^2 ∧ (l^2 ∣ n → q*l^2 = n) := by
  let q := (n-1)/l^2+1
  have bp : 0 < l^2 := by positivity
  have first : n ≤ q*l^2 := by
    have := Nat.div_add_mod (n-1) (l^2)
    have := Nat.mod_lt (n-1) bp
    unfold q
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm ((n-1)/l^2)]
    omega
  have last : q*l^2 < n+l^2 := by
    have := Nat.div_mul_le_self (n-1) (l^2)
    unfold q
    rw [Nat.add_mul,Nat.one_mul]
    omega
  refine ⟨q,Finset.mem_Icc.mpr ⟨Nat.succ_pos _,
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right top 1)) _⟩,first,last,?_⟩
  intro dvd
  obtain ⟨j,hj⟩ := dvd
  have le : q ≤ j := by
    apply le_of_not_gt
    intro gt
    have h := Nat.mul_le_mul_right (l^2) (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul, Nat.mul_comm j, ← hj] at h
    exact not_le.mpr last h
  exact le_antisymm ((Nat.mul_le_mul_right (l^2) le).trans_eq
    ((Nat.mul_comm _ _).trans hj.symm)) first
end ORRW.Theorem11.Coupling
