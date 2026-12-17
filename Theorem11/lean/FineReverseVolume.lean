import FineReverseTrial
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

/-- Reverse from the terminal set. The two losses are at most 1/16 each,
independently of the volume or shape of the set. -/
theorem visit_volume (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a n : ℕ} (cover : FineCoverAt F m l) (big : d ≤ l)
    {H J : ℝ} (hh : 0 ≤ H) (hj : 20*(d:ℝ) ≤ J)
    (late : fineLateCut d m H*l^2 < n) (time : n ≤ (a*l)^2)
    {S : Set (Cell d)} (ms : MeasurableSet S) :
    ENNReal.ofReal (7/8)*volume S ≤ ∫⁻ y, B.law (visit B y F S l a H J n) ∂volume := by
  unfold visit
  rw [reversal_duality B n (occGrid_meas F ms l a H J n),← lintegral_indicator_const ms]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact reverse_trial B hd cover big hh hj late time hx
  · rw [Set.indicator_of_not_mem hx]
    exact zero_le _

def targets (E : Finset (Cell d)) (ρ : ℝ) := ⋃ x ∈ E, closedBall x ρ

theorem targets_meas (E : Finset (Cell d)) (ρ : ℝ) : MeasurableSet (targets E ρ) :=
  MeasurableSet.biUnion (Finset.countable_toSet E) fun _ _ => measurableSet_closedBall

theorem targets_volume (E : Finset (Cell d)) {ρ : ℝ} (rp : 0 ≤ ρ)
    (sep : ∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 2*ρ < dist x x') :
    volume (targets E ρ) = ENNReal.ofReal (E.card * (ρ^d*cellUnitVol d)) := by
  have disj : Set.PairwiseDisjoint (↑E : Set (Cell d)) (fun x => closedBall x ρ) := by
    intro x hx y hy ne
    refine Set.disjoint_left.mpr ?_
    intro z hz hw
    exact (not_le.mpr (sep x hx y hy ne)) ((dist_triangle_left x y z).trans (by
      linarith [mem_closedBall.mp hz,mem_closedBall.mp hw]))
  unfold targets
  rw [measure_biUnion_finset disj (fun _ _ => measurableSet_closedBall)]
  simp only [cell_closedBall_volume _ rp,Finset.sum_const,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg E.card), ENNReal.ofReal_natCast]

theorem visit_iff (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (E : Finset (Cell d)) (ρ : ℝ) (l a : ℕ) (H J : ℝ) (n : ℕ) (b : Ξ) :
    b ∈ visit B y F (targets E ρ) l a H J n ↔
      (∀ u ∈ F, H*l ≤ dist y u.val) ∧
      b ∈ nearSet B y E ρ n ∩ stayInside B y (closedBall y (J*(a*l:ℕ))) n := by
  simp only [visit,occGrid,mem_setOf_eq,Fin.val_zero,Nat.cast_zero,B.zero,add_zero,
    Fin.val_last,targets,Set.mem_iUnion,Metric.mem_closedBall,dist_eq_norm,
    Set.mem_inter_iff,nearSet,stayInside,exists_prop]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h j hj => h ⟨j,Nat.lt_succ_of_le hj⟩,fun h i => h i.val (Nat.le_of_lt_succ i.isLt)⟩
end FineBridge
end ORRW.Theorem11.Coupling
