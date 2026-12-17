import FineLandingRound
import FineGridMass
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

/-- Closed balls around the whole finite flag set are bounded regardless
of where the centres lie. No parent radius is needed for the cover. -/
theorem level_net (F : Finset U) {l : ℕ} (lp : 1 ≤ l) :
    ∃ Z : Finset (Cell d),
      (∀ y ∈ Z, ∀ z ∈ Z, y ≠ z → (l:ℝ) ≤ dist y z) ∧
      (∀ z ∈ Z, infDist z ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16*l) ∧
      ∀ w : Cell d, infDist w ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16*l →
        (∃ u ∈ F, dist w u.val = 16*l) → ∃ z ∈ Z, dist w z < 5/4*l := by
  let r := 16*(l:ℝ) + ∑ v ∈ F, dist v.val 0
  obtain ⟨Z,sub,sep,net⟩ := exists_tangent_net (F.image Subtype.val) 0 r (16*l)
    (by positivity : (0:ℝ) < l)
  refine ⟨Z,sep,fun _ hz => (sub hz).2,?_⟩
  rintro w level ⟨u,hu,eq⟩
  apply net
  refine ⟨mem_closedBall.mpr ((dist_triangle _ u.val _).trans ?_),level⟩
  exact add_le_add eq.le (Finset.single_le_sum (f:=fun v : U => dist v.val 0)
    (fun _ _ => dist_nonneg) hu)

def finePiece (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) (z : Cell d) (q : ℕ) : Set Ξ :=
  {b | (fun j => y + B.path (j.val:ℝ) b) ∈ fineTangentGrid F z l a (q*l^2) H J}

/-- A buffered path belongs to one of a² time slices at a point of a
fixed finite net. A hit at the horizon stays on the last slice. -/
theorem rounded_cover (B : OccupationBrownian d Ξ) (F : Finset U) {l a : ℕ}
    (lp : 1 ≤ l) (ap : 1 ≤ a) (H J : ℝ) :
    ∃ Z : Finset (Cell d),
      (∀ y ∈ Z, ∀ z ∈ Z, y ≠ z → (l:ℝ) ≤ dist y z) ∧
      (∀ z ∈ Z, infDist z ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16*l) ∧
      ∀ y, buffered B y F l a H J ⊆
        ⋃ p ∈ Z ×ˢ Finset.Icc 1 (a^2), finePiece B y F l a H J p.1 p.2 := by
  obtain ⟨Z,sep,level,net⟩ := level_net F lp
  refine ⟨Z,sep,level,?_⟩
  intro y b hb
  obtain ⟨q,hq,w,start,lev,assign,loc,near,stay⟩ := rounded_path lp hb
  obtain ⟨z,hz,close⟩ := net w lev assign
  have pos : (0:ℝ) < l := by positivity
  have len : (l:ℝ) ≤ ((a*l:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left l ap
  let X := fun i : ℕ => y+B.path i b
  have ok : (fun i : Fin (q*l^2+1) => X i.val) ∈ fineTangentGrid F z l a (q*l^2) H J := by
    refine ⟨?_,?_,?_⟩
    · change dist (X (q*l^2)) z ≤ 2*l
      exact (dist_triangle _ w _).trans ((add_le_add near close.le).trans (by linarith only [pos]))
    · intro i
      have h := stay i.val (Nat.le_of_lt_succ i.isLt)
      have dy : dist y z ≤ J*(a*l:ℕ)+5/4*l :=
        (dist_triangle y w z).trans (add_le_add ((dist_comm _ _).trans_le loc) close.le)
      constructor
      · change dist (X i.val) z ≤ _
        apply (dist_triangle _ y _).trans
        exact (add_le_add h.1 dy).trans (by linarith only [len,pos])
      · intro u hu
        exact lt_trans (by linarith only [pos]) (h.2 u hu)
    · have initial : X 0 = y := by simp [X,B.zero]
      intro u hu
      change H*l ≤ dist (X 0) u.val
      rw [initial]
      exact start u hu
  exact Set.mem_iUnion₂.mpr ⟨(z,q),Finset.mem_product.mpr ⟨hz,hq⟩,ok⟩
end FineBridge
end ORRW.Theorem11.Coupling
