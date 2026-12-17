import FineCoverLate
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {Ξ : Type} [MeasurableSpace Ξ] {U : Finset (Cell d)}

noncomputable def fineFar (d m : ℕ) (D : ℝ) : ℝ :=
  21 + 2*D + 20*d*fineLateCut d m 8

/-- The increment test used after the end of the reversed path. -/
def fineLastGood (F : Finset U) (l a n : ℕ) (D J : ℝ)
    (x : Cell d) (w : Fin (n+1) → Cell d) : Prop :=
  (∀ i, ‖w i‖ ≤ J*(a*l:ℕ) ∧ ∀ j ∈ F, 8*(l:ℝ) < dist (x+w i) j.val) ∧
    ∀ j ∈ F, 2*D*l ≤ dist (x+w (Fin.last n)) j.val

/-- The early and late returns, terminal failure and excessive movement
each cost at most 1/16. The far distance is independent of a. -/
theorem fine_last_probability (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a n : ℕ} (cover : FineCoverAt F m l) (big : d ≤ l)
    {D J : ℝ} (hD : 1 ≤ D) (hJ : 20*(d:ℝ) ≤ J)
    (ha : fineLateCut d m (2*D) < a)
    (lo : (a*l)^2 ≤ n) (up : n ≤ 4*(a*l)^2)
    (x : Cell d) (far : ∀ j ∈ F, fineFar d m D * l ≤ dist x j.val) :
    3/4 ≤ B.law.real {b | fineLastGood F l a n D J x (fun i => B.path i.val b)} := by
  haveI := B.probability
  let C := fineLateCut d m 8
  let p := 20*(d:ℝ)*((C*l:ℕ):ℝ)
  let E := {b | ∀ i ≤ C*l^2, ‖B.path (i:ℝ) b‖ ≤ p}
  let G := {b | ∀ i ≤ n, ‖B.path (i:ℝ) b‖ ≤ J*((a*l:ℕ):ℝ)}
  let V := lateFlag B F x (C*l^2) n l 8
  let W := lateFlag B F x (fineLateCut d m (2*D)*l^2) n l (2*D)
  let S := {b | fineLastGood F l a n D J x (fun i => B.path i.val b)}
  have lp : 1 ≤ l := by omega
  have ap : 1 ≤ a := by omega
  have np : 1 ≤ n := (Nat.one_le_pow _ _ (Nat.mul_pos ap lp)).trans lo
  have cp : 1 ≤ C := (fineLateCut_spec ..).1
  have maxE : B.law.real Eᶜ ≤ 1/16 := by
    have ec : C*l^2 ≤ 4*(C*l)^2 := by
      rw [mul_pow]
      have h : C ≤ 4*C^2 := by nlinarith
      exact (Nat.mul_le_mul_right (l^2) h).trans_eq (mul_assoc ..)
    exact four_units_max B (by omega) (Nat.mul_pos cp (by positivity))
      (r:=((C*l:ℕ):ℝ)) (by positivity) (by exact_mod_cast ec) le_rfl
  have maxG : B.law.real Gᶜ ≤ 1/16 := four_units_max B (by omega) np
    (r:=((a*l:ℕ):ℝ)) (by positivity) (by exact_mod_cast up) hJ
  have v : B.law.real V ≤ 1/16 := fine_cover_late B hd cover big x n (by norm_num)
  have w : B.law.real W ≤ 1/16 := fine_cover_late B hd cover big x n (by linarith)
  have sub : Set.univ ⊆ S ∪ ((Eᶜ ∪ V) ∪ (Gᶜ ∪ W)) := by
    intro b _
    by_cases fail : b ∈ ((Eᶜ ∪ V) ∪ (Gᶜ ∪ W))
    · exact Or.inr fail
    simp only [Set.mem_union,Set.mem_compl_iff,not_or,not_not] at fail
    left
    constructor
    · intro i
      have hi := Nat.le_of_lt_succ i.isLt
      refine ⟨fail.2.1 i.val hi,?_⟩
      intro j hj
      by_cases early : i.val ≤ C*l^2
      · have moved : dist x (x+B.path i.val b) ≤ p := by
          rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
          exact fail.1.1 _ early
        have gap := far j hj
        have hr : (0:ℝ) < l := by positivity
        unfold fineFar at gap
        unfold p C at moved
        push_cast at moved
        linarith only [gap,moved,hr,mul_le_mul_of_nonneg_right hD hr.le,
          dist_triangle x (x+B.path i.val b) j.val]
      · exact lt_of_not_ge fun bad => fail.1.2 ⟨i.val,by omega,hi,j,hj,bad⟩
    · intro j hj
      have later : fineLateCut d m (2*D)*l^2 < n := by
        refine lt_of_lt_of_le ?_ lo
        rw [mul_pow]
        exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
      exact le_of_not_gt fun bad => fail.2.2 ⟨n,later,le_rfl,j,hj,bad.le⟩
  have coverAll := (measureReal_mono (μ:=B.law) sub).trans (measureReal_union_le _ _)
  rw [measureReal_univ_eq_one] at coverAll
  change 3/4 ≤ B.law.real S
  linarith only [coverAll,v,w,maxE,maxG,measureReal_union_le (μ:=B.law) Eᶜ V,
    measureReal_union_le (μ:=B.law) Gᶜ W,measureReal_union_le (μ:=B.law) (Eᶜ ∪ V) (Gᶜ ∪ W)]
end ORRW.Theorem11.Coupling
