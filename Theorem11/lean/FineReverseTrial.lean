import FineRoundedMass
import BrownianCoarseApproach
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

/-- A terminal visit reached from outside the enlarged flags, with
confinement measured from the original starting point. -/
def occGrid (F : Finset U) (S : Set (Cell d)) (l a : ℕ) (H J : ℝ) (n : ℕ) :
    Set (Fin (n+1) → Cell d) :=
  {x | (∀ u ∈ F, H*l ≤ dist (x 0) u.val) ∧ x (Fin.last n) ∈ S ∧
    ∀ i, dist (x i) (x 0) ≤ J*(a*l:ℕ)}

theorem occGrid_meas (F : Finset U) {S : Set (Cell d)} (ms : MeasurableSet S)
    (l a : ℕ) (H J : ℝ) (n : ℕ) :
    MeasurableSet (occGrid F S l a H J n) := by
  unfold occGrid
  simp only [Set.setOf_and,Set.setOf_forall]
  exact (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const ((measurable_pi_apply _).dist measurable_const)).inter
      (((measurable_pi_apply (Fin.last n)) ms).inter (MeasurableSet.iInter fun i =>
      measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply 0)) measurable_const))

def visit (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (S : Set (Cell d)) (l a : ℕ) (H J : ℝ) (n : ℕ) : Set Ξ :=
  {b | (fun j => y+B.path (j.val:ℝ) b) ∈ occGrid F S l a H J n}

theorem visit_meas (B : OccupationBrownian d Ξ) (F : Finset U) {S : Set (Cell d)}
    (ms : MeasurableSet S) (l a : ℕ) (H J : ℝ) (n : ℕ) :
    Measurable (fun y => B.law (visit B y F S l a H J n)) := by
  haveI := B.probability
  have mg : Measurable (fun b (j : Fin (n+1)) => B.path (j.val:ℝ) b) :=
    measurable_pi_lambda _ fun _ => B.measurablePath _
  exact measurable_measure_prodMk_left (ν:=B.law)
    (translated_grid_measurable _ mg (occGrid_meas F ms l a H J n))

theorem reverse_trial (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a n : ℕ} (cover : FineCoverAt F m l) (big : d ≤ l)
    {H J : ℝ} (hh : 0 ≤ H) (hj : 20*(d:ℝ) ≤ J)
    (late : fineLateCut d m H*l^2 < n) (time : n ≤ (a*l)^2)
    {S : Set (Cell d)} {x : Cell d} (hx : x ∈ S) :
    ENNReal.ofReal (7/8) ≤ B.law {b |
      (fun j => x+B.path ((n-j.val : ℕ):ℝ) b) ∈ occGrid F S l a H J n} := by
  haveI := B.probability
  let V := {b | (fun j => x+B.path ((n-j.val : ℕ):ℝ) b) ∈ occGrid F S l a H J n}
  let G := {b | ∀ i ≤ n, ‖B.path (i:ℝ) b‖ ≤ J*((a*l:ℕ)/2:ℝ)}
  let L := lateFlag B F x (fineLateCut d m H*l^2) n l H
  have lp : 0 < a*l := Nat.pos_of_ne_zero fun e => by simp [e] at time; omega
  have hG : B.law.real Gᶜ ≤ 1/16 := by
    apply four_units_max B (by omega) (by omega) (by positivity) _ hj
    rw [show 4*((a*l:ℕ)/2:ℝ)^2 = ((a*l:ℕ):ℝ)^2 by ring]
    exact_mod_cast time
  have hL : B.law.real L ≤ 1/16 := fine_cover_late B hd cover big x n hh
  have sub : Set.univ ⊆ V ∪ (Gᶜ ∪ L) := by
    intro b _
    by_cases h : b ∈ Gᶜ ∪ L
    · exact Or.inr h
    have g : b ∈ G := by by_contra e; exact h (Or.inl e)
    left
    refine ⟨?_,?_,?_⟩
    · intro u hu
      exact le_of_not_gt fun e => h (Or.inr ⟨n,late,le_rfl,u,hu,by simpa using e.le⟩)
    · simpa [B.zero] using hx
    · intro i
      simp only [Fin.val_zero,Nat.sub_zero,dist_add_left]
      refine (dist_triangle_right _ _ (0:Cell d)).trans ?_
      rw [dist_zero_right,dist_zero_right]
      linarith only [g (n-i.val) (Nat.sub_le _ _),g n le_rfl]
  have c := (measureReal_mono (μ:=B.law) sub).trans (measureReal_union_le _ _)
  rw [measureReal_univ_eq_one] at c
  have z : 7/8 ≤ B.law.real V := by
    linarith only [c,hG,hL,measureReal_union_le (μ:=B.law) Gᶜ L]
  exact (ENNReal.ofReal_le_ofReal z).trans ENNReal.ofReal_toReal_le
end FineBridge
end ORRW.Theorem11.Coupling
