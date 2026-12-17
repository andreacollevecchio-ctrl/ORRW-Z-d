import BrownianFirstExtraction
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

def coarseFirstUnion (B : OccupationBrownian d Ξ) (y c : Cell d) (R l : ℕ)
    (F : Finset U) (ε : ℝ) : Set Ξ :=
  ⋃ n ∈ Finset.range (R^2+1), coarseFirstReport B y c R l F ε n

/-- Split by absolute first-hit times without losing or counting mass twice. -/
theorem coarseFirst_mass_eq (B : OccupationBrownian d Ξ) (c : Cell d)
    (R l : ℕ) (F : Finset U) (ε : ℝ) :
    (∫⁻ y, B.law (coarseFirstUnion B y c R l F ε) ∂volume) =
      ∑ n ∈ Finset.range (R^2+1), ∫⁻ y, B.law (coarseFirstReport B y c R l F ε n) ∂volume := by
  haveI := B.probability
  have ms (n : ℕ) (_ : n ∈ Finset.range (R^2+1)) :
      Measurable (fun y => B.law (coarseFirstReport B y c R l F ε n)) := by
    have mg : Measurable (fun z (i : Fin (n+1)) => B.path ((0+i.val:ℕ):ℝ) z) :=
      measurable_pi_lambda _ fun _ => B.measurablePath _
    exact measurable_measure_prodMk_left (ν:=B.law)
      (translated_grid_measurable _ mg (measurable_coarseFirstGrid c R l F ε n))
  rw [← lintegral_finset_sum _ ms]
  exact lintegral_congr fun y =>
    measure_biUnion_finset (coarseFirstReport_disjoint B y c R l F ε)
      (fun n _ => coarseFirstReport_measurable B y c R l F ε n)

/-- Removing large steps is charged against the finite starting volume.
The discarded set may inspect later increments. The retained reports do not. -/
theorem coarseFirst_volume_price (B : OccupationBrownian d Ξ) (c : Cell d) (R l : ℕ)
    (F : Finset U) (ε : ℝ) :
    (∫⁻ y, B.law (coarseApproach B y c R l F) ∂volume) ≤
      (∫⁻ y, B.law (coarseFirstUnion B y c R l F ε) ∂volume) +
        ENNReal.ofReal (B.law.real (largeGridJump B R (ε*l)) * ((R:ℝ)^d * cellUnitVol d)) := by
  haveI := B.probability
  let D := Metric.closedBall c (R:ℝ)
  let E := largeGridJump B R (ε*l)
  have md : MeasurableSet D := measurableSet_closedBall
  have me : Measurable (D.indicator (fun _ => B.law E)) := measurable_const.indicator md
  have eq : (∫⁻ y, D.indicator (fun _ => B.law E) y ∂volume) =
      ENNReal.ofReal (B.law.real E * ((R:ℝ)^d * cellUnitVol d)) := by
    rw [lintegral_indicator_const md, cell_closedBall_volume c (Nat.cast_nonneg R),
      ENNReal.ofReal_mul (measureReal_nonneg : 0 ≤ B.law.real E), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← eq,← lintegral_add_right _ me]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ D
  · rw [Set.indicator_of_mem hy]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro z hz
    by_cases bad : z ∈ E
    · exact Or.inr bad
    obtain ⟨n,hn,hz'⟩ := coarseApproach_first B y c R l F ε hz bad
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),hz'⟩)
  · have empty : coarseApproach B y c R l F = ∅ :=
      Set.Subset.antisymm (fun _ hz => (hy (coarseApproach_start B y c R l F hz)).elim) (Set.empty_subset _)
    rw [empty,measure_empty]
    exact zero_le _

theorem coarseFirst_mass_transfer (B : OccupationBrownian d Ξ) (c : Cell d)
    {R l k : ℕ} (F : Finset U) {a ε : ℝ} (hd : 4 ≤ d) (ap : 0 < a)
    (r1 : 1 ≤ R) (l1 : 1 ≤ l) (k1 : 1 ≤ k)
    (low : ENNReal.ofReal (a * (k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) * (R:ℝ)^2) ≤
      ∫⁻ y, B.law (coarseApproach B y c R l F) ∂volume)
    (cost : B.law.real (largeGridJump B R (ε*l)) * ((R:ℝ)^d * cellUnitVol d) ≤ a/2) :
    ENNReal.ofReal (a/2 * (k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) * (R:ℝ)^2) ≤
      ∫⁻ y, B.law (coarseFirstUnion B y c R l F ε) ∂volume := by
  let W := (k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) * (R:ℝ)^2
  have dp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have e : 0 ≤ 1-2/(d:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < d)]
    linarith
  have one : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast k1) e)
      (one_le_pow₀ (by exact_mod_cast l1))) (one_le_pow₀ (by exact_mod_cast r1))
  have pay := (low.trans (coarseFirst_volume_price B c R l F ε)).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal cost))
  apply ENNReal.le_of_add_le_add_right (a:=ENNReal.ofReal (a/2)) ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans pay
  have cmp := mul_le_mul_of_nonneg_left one ap.le
  unfold W at cmp
  linarith only [cmp]
end ORRW.Theorem11.Coupling
