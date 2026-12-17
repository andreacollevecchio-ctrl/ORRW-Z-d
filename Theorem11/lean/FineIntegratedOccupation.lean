import FineVisitGrid

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
open Metric
variable {d : ℕ} {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- Closed targets, with no boundary overlap under the strict separation below. -/
def fineTargets (E : Finset (Cell d)) (ρ : ℝ) : Set (Cell d) :=
  ⋃ x ∈ E, closedBall x ρ

theorem measurable_fineTargets (E : Finset (Cell d)) (ρ : ℝ) :
    MeasurableSet (fineTargets E ρ) :=
  E.measurableSet_biUnion fun _ _ => measurableSet_closedBall

theorem fineTargets_volume (E : Finset (Cell d)) {ρ : ℝ} (rp : 0 ≤ ρ)
    (sep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → 2*ρ < dist x y) :
    volume (fineTargets E ρ) = ENNReal.ofReal ((E.card:ℝ) * (ρ^d * cellUnitVol d)) := by
  have disjoint : Set.PairwiseDisjoint (E : Set (Cell d)) (fun x => closedBall x ρ) := by
    intro x hx y hy ne
    rw [Function.onFun,Set.disjoint_left]
    intro z zx zy
    linarith only [mem_closedBall.mp zx,mem_closedBall.mp zy,dist_triangle_left x y z,
      sep x hx y hy ne]
  unfold fineTargets
  rw [measure_biUnion_finset disjoint (fun _ _ => measurableSet_closedBall)]
  simp only [cell_closedBall_volume _ rp,Finset.sum_const,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg E.card),ENNReal.ofReal_natCast]

/-- All integers from ceil(N/2) through N, with N included. -/
def fineVisitTimes (N : ℕ) : Finset ℕ := Finset.Ico ((N+1)/2) (N+1)

theorem fineVisitTimes_bounds {C l a : ℕ} (lp : 1 ≤ l) (cut : 2*C < a^2) :
    ((a*l:ℕ):ℝ)^2 / 2 ≤ ((fineVisitTimes ((a*l)^2)).card:ℝ) ∧
      ∀ n ∈ fineVisitTimes ((a*l)^2), C*l^2 < n ∧ n ≤ (a*l)^2 := by
  have gap : 2*(C*l^2) < (a*l)^2 := by
    rw [mul_pow,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right cut (by positivity)
  constructor
  · apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast (show (a*l)^2 ≤ (fineVisitTimes ((a*l)^2)).card * 2 by
      rw [fineVisitTimes,Nat.card_Ico]
      omega)
  · intro n hn
    rw [fineVisitTimes,Finset.mem_Ico] at hn
    omega

/-- The full occupation sum dominates the contribution from the late half
of the clock. Integration and summation take place in the nonnegative extended reals. -/
theorem fine_integrated_occupation (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a : ℕ} {H J : ℝ} (cover : FineCoverAt F m l) (big : d ≤ l)
    (hH : 0 ≤ H) (hJ : 20*(d:ℝ) ≤ J) (cut : 2*fineLateCut d m H < a^2)
    {S : Set (Cell d)} (ms : MeasurableSet S) :
    ENNReal.ofReal (7/16 * ((a*l:ℕ):ℝ)^2) * volume S ≤
      ∫⁻ y : Cell d, ∑ n ∈ Finset.range ((a*l)^2+1), B.law
        {b | (fun i => y+B.path (i.val:ℝ) b) ∈ fineVisitGrid F l a n H J S} ∂volume := by
  let N := (a*l)^2
  let I := fineVisitTimes N
  let f := fun (n : ℕ) (y : Cell d) => B.law
    {b | (fun i => y+B.path (i.val:ℝ) b) ∈ fineVisitGrid F l a n H J S}
  obtain ⟨width,late⟩ := fineVisitTimes_bounds (l:=l) (by omega) cut
  have incl : I ⊆ Finset.range (N+1) :=
    fun _ hn => Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
  have meas (n) (_ : n ∈ Finset.range (N+1)) : Measurable (f n) :=
    measurable_fineVisit_mass B F l a n H J ms
  change _ ≤ ∫⁻ y, ∑ n ∈ Finset.range (N+1), f n y ∂volume
  rw [lintegral_finset_sum _ meas]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => zero_le _))
  have ticks : 7/16 * ((a*l:ℕ):ℝ)^2 ≤ (I.card:ℝ) * (7/8) := by
    change ((a*l:ℕ):ℝ)^2 / 2 ≤ (I.card:ℝ) at width
    linarith only [width]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal ticks) (le_refl (volume S))).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc,
    ← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun n hn =>
    fine_integrated_visit B hd cover big hH hJ (late n hn).1 (late n hn).2 ms

end ORRW.Theorem11.Coupling
