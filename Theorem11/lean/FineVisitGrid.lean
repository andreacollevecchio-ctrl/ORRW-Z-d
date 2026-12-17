import FineApproach

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
open Metric
variable {d : ℕ} {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- Absolute positions. Test distance from the first position throughout,
and count occupation of S at the last position. -/
def fineVisitGrid (F : Finset U) (l a n : ℕ) (H J : ℝ) (S : Set (Cell d)) :
    Set (Fin (n+1) → Cell d) :=
  {p | (∀ u ∈ F, H*l ≤ dist (p 0) u.val) ∧ p (Fin.last n) ∈ S ∧
    ∀ i, dist (p i) (p 0) ≤ J*(a*l:ℕ)}

theorem measurable_fineVisitGrid (F : Finset U) (l a n : ℕ) (H J : ℝ)
    {S : Set (Cell d)} (ms : MeasurableSet S) :
    MeasurableSet (fineVisitGrid F l a n H J S) := by
  unfold fineVisitGrid
  simp only [setOf_and,setOf_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ((measurable_pi_apply _) ms) ?_)
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const ((measurable_pi_apply _).dist measurable_const)
  · exact MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_pi_apply _).dist (measurable_pi_apply _)) measurable_const

theorem measurable_fineVisit_mass (B : OccupationBrownian d Ξ) (F : Finset U)
    (l a n : ℕ) (H J : ℝ) {S : Set (Cell d)} (ms : MeasurableSet S) :
    Measurable (fun y : Cell d => B.law
      {b | (fun i => y+B.path (i.val:ℝ) b) ∈ fineVisitGrid F l a n H J S}) := by
  haveI := B.probability
  have mb : Measurable (fun b (i : Fin (n+1)) => B.path (i.val:ℝ) b) :=
    measurable_pi_lambda _ fun _ => B.measurablePath _
  exact measurable_measure_prodMk_left (ν:=B.law)
    (translated_grid_measurable _ mb (measurable_fineVisitGrid F l a n H J ms))

theorem fineVisitGrid_forward (B : OccupationBrownian d Ξ) (y : Cell d)
    (F : Finset U) (l a n : ℕ) (H J : ℝ) (S : Set (Cell d)) (b : Ξ) :
    (fun i => y+B.path (i.val:ℝ) b) ∈ fineVisitGrid F l a n H J S ↔
      (∀ u ∈ F, H*l ≤ dist y u.val) ∧ y+B.path n b ∈ S ∧
        b ∈ stayInside B y (closedBall y (J*(a*l:ℕ))) n := by
  simp only [fineVisitGrid,mem_setOf_eq,Fin.val_zero,Nat.cast_zero,B.zero,add_zero,
    Fin.val_last,stayInside,mem_closedBall]
  exact and_congr_right' (and_congr_right'
    ⟨fun h i hi => h ⟨i,Nat.lt_succ_of_le hi⟩,fun h i => h _ (Nat.le_of_lt_succ i.isLt)⟩)

/-- For an endpoint in S, the excluded reversed paths cost at most 1/16
for a near start and 1/16 for motion beyond JL/2. -/
theorem fine_reversed_visit (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a n : ℕ} {H J : ℝ} (cover : FineCoverAt F m l) (big : d ≤ l)
    (hH : 0 ≤ H) (hJ : 20*(d:ℝ) ≤ J) (late : fineLateCut d m H*l^2 < n)
    (up : n ≤ (a*l)^2) {S : Set (Cell d)} {x : Cell d} (hx : x ∈ S) :
    7/8 ≤ B.law.real
      {b | (fun i => x+B.path ((n-i.val:ℕ):ℝ) b) ∈ fineVisitGrid F l a n H J S} := by
  haveI := B.probability
  let L := ((a*l:ℕ):ℝ)
  let G := {b | ∀ i ≤ n, ‖B.path (i:ℝ) b‖ ≤ J*(L/2)}
  let V := lateFlag B F x (fineLateCut d m H*l^2) n l H
  let T := {b | (fun i => x+B.path ((n-i.val:ℕ):ℝ) b) ∈ fineVisitGrid F l a n H J S}
  have np : 1 ≤ n := by omega
  have nr : (n:ℝ) ≤ L^2 := by unfold L; exact_mod_cast up
  have lp : 0 < L := by
    have nz : 0 < a*l := Nat.pos_of_ne_zero (by intro h; rw [h] at up; simp at up; omega)
    exact Nat.cast_pos.mpr nz
  have g : B.law.real Gᶜ ≤ 1/16 := four_units_max B (by omega) np
    (r:=L/2) (by positivity) (by linarith only [nr]) hJ
  have v : B.law.real V ≤ 1/16 := fine_cover_late B hd cover big x n hH
  have all : (univ : Set Ξ) ⊆ T ∪ (Gᶜ ∪ V) := by
    intro b _
    by_cases bad : b ∈ Gᶜ ∪ V
    · exact Or.inr bad
    simp only [mem_union,mem_compl_iff,not_or,not_not] at bad
    left
    simp only [T,mem_setOf_eq,fineVisitGrid,Fin.val_zero,Fin.val_last,Nat.sub_zero,
      Nat.sub_self,Nat.cast_zero,B.zero,add_zero]
    refine ⟨?_,hx,?_⟩
    · intro u hu
      exact le_of_not_gt fun near => bad.2 ⟨n,late,le_rfl,u,hu,near.le⟩
    · intro i
      rw [dist_eq_norm,add_sub_add_left_eq_sub]
      refine (norm_sub_le _ _).trans ?_
      change _ ≤ J*L
      linarith only [bad.1 (n-i.val) (Nat.sub_le _ _),bad.1 n le_rfl]
  have total := (measureReal_mono (μ:=B.law) all).trans (measureReal_union_le _ _)
  rw [measureReal_univ_eq_one] at total
  change 7/8 ≤ B.law.real T
  linarith only [total,g,v,measureReal_union_le (μ:=B.law) Gᶜ V]

/-- Finite-grid reversal at n, with unrestricted initial Lebesgue measure.
The occupied set can be any measurable set, even of infinite volume. -/
theorem fine_integrated_visit (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a n : ℕ} {H J : ℝ} (cover : FineCoverAt F m l) (big : d ≤ l)
    (hH : 0 ≤ H) (hJ : 20*(d:ℝ) ≤ J) (late : fineLateCut d m H*l^2 < n)
    (up : n ≤ (a*l)^2) {S : Set (Cell d)} (ms : MeasurableSet S) :
    ENNReal.ofReal (7/8) * volume S ≤ ∫⁻ y : Cell d, B.law
      {b | (fun i => y+B.path (i.val:ℝ) b) ∈ fineVisitGrid F l a n H J S} ∂volume := by
  rw [reversal_duality B n (measurable_fineVisitGrid _ _ _ _ _ _ ms),
    ← lintegral_indicator_const ms]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact ENNReal.ofReal_le_of_le_toReal (fine_reversed_visit B hd cover big hH hJ late up hx)
  · rw [indicator_of_not_mem hx]
    exact zero_le _

end ORRW.Theorem11.Coupling
