import FineLandingTransfer
import BrownianBufferedGeometry
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric
/-- The ceiling convention uses exactly the positive indices through a².
It never advances a first hit which is already on the grid. -/
theorem round_index {l a n : ℕ} (lp : 1 ≤ l) (np : 1 ≤ n) (hi : n ≤ (a*l)^2) :
    ∃ q ∈ Finset.Icc 1 (a^2), n ≤ q*l^2 ∧ q*l^2 < n+l^2 ∧
      (l^2 ∣ n → q*l^2 = n) := by
  obtain ⟨q,hq,lo,up,eq⟩ := coarse_round_index lp np hi
  have small : q ≤ a^2 := by
    by_contra! h
    have top := Nat.mul_le_mul_right (l^2) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul,← mul_pow] at top
    omega
  exact ⟨q,Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1,small⟩,lo,up,eq⟩

theorem rounded_time_le {l a q : ℕ} (hq : q ∈ Finset.Icc 1 (a^2)) :
    q*l^2 ≤ (a*l)^2 := by
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hq).2

/-- The path through the rounded tick has clearance from every flag.
The boundary point is chosen on the landing segment inside the same
confinement ball. -/
theorem rounded_path {B : OccupationBrownian d Ξ} {y : Cell d} {F : Finset U}
    {l a : ℕ} {H J : ℝ} {b : Ξ} (lp : 1 ≤ l)
    (hb : b ∈ buffered B y F l a H J) :
    let X := fun i : ℕ => y+B.path i b
    ∃ q ∈ Finset.Icc 1 (a^2), ∃ w : Cell d,
      (∀ u ∈ F, H*l ≤ dist y u.val) ∧
      infDist w ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16*l ∧
      (∃ u ∈ F, dist w u.val = 16*l) ∧
      dist w y ≤ J*(a*l:ℕ) ∧ dist (X (q*l^2)) w ≤ (l:ℝ)/2 ∧
      ∀ i ≤ q*l^2, dist (X i) y ≤ J*(a*l:ℕ)+(l:ℝ)/4 ∧
        ∀ u ∈ F, 14*(l:ℝ) < dist (X i) u.val := by
  intro X
  obtain ⟨n,np,hi,start,miss,hit,stay,step,after⟩ := (buffered_iff ..).mp hb
  have outside : X (n-1) ∉ flagNeighbourhood F (16*l) := by
    rintro ⟨u,hu,near⟩
    exact not_le_of_gt (miss _ (by omega : n-1 < n) u hu) near
  have inside : X n ∈ flagNeighbourhood F (16*l) := hit
  rw [dist_comm] at step
  obtain ⟨w,loc,near,level,assign,clear⟩ := flag_crossing_tangent inside outside
    (stay n le_rfl) (stay (n-1) (by omega)) step
  obtain ⟨q,hq,lo,up,_⟩ := round_index lp np hi
  have close (i : ℕ) (ni : n ≤ i) (it : i ≤ q*l^2) : dist (X i) (X n) ≤ (l:ℝ)/4 := by
    have t := after (i-n) (by omega)
    rwa [Nat.add_sub_of_le ni] at t
  have post (i : ℕ) (ni : n ≤ i) (it : i ≤ q*l^2) : dist (X i) w ≤ (l:ℝ)/2 :=
    (dist_triangle _ (X n) w).trans (by linarith only [close i ni it,near])
  refine ⟨q,hq,w,start,level,assign,loc,post _ lo le_rfl,?_⟩
  intro i it
  have p : (0:ℝ) < l := by positivity
  rcases lt_or_ge i n with early|late
  · exact ⟨(stay _ early.le).trans (by linarith),fun u hu =>
      lt_trans (by linarith) (miss _ early u hu)⟩
  · refine ⟨(dist_triangle _ (X n) _).trans (add_comm _ _ |>.le.trans
      (add_le_add (stay _ le_rfl) (close i late it))),?_⟩
    intro u hu
    linarith only [p,clear u hu,post i late it,dist_triangle w (X i) u.val,dist_comm w (X i)]
end FineBridge
end ORRW.Theorem11.Coupling
