import BrownianCoarseFirstMass
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- The same realization, independently continued from a measurable
report, remains within ℓ/4 for the next ℓ² ticks with fixed probability. -/
theorem grid_report_buffer (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    (y : Cell d) (n l : ℕ) (big : tubeR0 d 0 2 ≤ l)
    (H : Set (Fin (n+1) → Cell d)) (mh : MeasurableSet H) :
    ENNReal.ofReal (tubeP d 0 2) * B.law (gridFrom B y 0 n ⁻¹' H) ≤
      B.law ((gridFrom B y 0 n ⁻¹' H) ∩ Gk B (l^2) ((l:ℝ)/4) n) := by
  haveI := B.probability
  have p : tubeP d 0 2 ≤ B.law.real (Gk B (l^2) ((l:ℝ)/4) n) := by
    have p₀ := tubeMass_uniform hd (by norm_num) (shiftBM B n) big 0 (by simp)
    refine p₀.trans (measureReal_mono (μ:=B.law) ?_)
    intro z hz j hj
    have b := hz j (by omega)
    simp only [lineTo,smul_zero,neg_zero,sub_zero,shiftBM_path] at b
    exact b.trans (by linarith)
  have price := ENNReal.ofReal_le_ofReal p
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at price
  have mt : Measurable (fun x : Fin (n+1) → Cell d => fun i => y + x i) :=
    measurable_pi_lambda _ fun i => measurable_const.add (measurable_pi_apply _)
  have eq : gridFrom B y 0 n ⁻¹' H =
      (fun b (i : Fin (n+1)) => B.path (i.val:ℝ) b) ⁻¹'
        ((fun x : Fin (n+1) → Cell d => fun i => y + x i) ⁻¹' H) := by
    ext z
    unfold gridFrom
    simp only [Set.mem_preimage,Nat.zero_add]
  rw [eq,mul_comm]
  rw [Gk_eq] at price ⊢
  rw [(indep_past_block B n (l^2)).measure_inter_preimage_eq_mul _ _ (mt mh) (measurableSet_SG _ _)]
  exact mul_le_mul' le_rfl price

/-- The extra block contains every possible rounding interval. -/
def coarseBuffered (B : OccupationBrownian d Ξ) (y c : Cell d)
    (R l : ℕ) (F : Finset U) : Set Ξ :=
  ⋃ n ∈ Finset.range (R^2+1),
    coarseFirstReport B y c R l F (1/4) n ∩ Gk B (l^2) ((l:ℝ)/4) n

theorem coarse_buffer_probability (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    (y c : Cell d) (R l : ℕ) (F : Finset U) (big : tubeR0 d 0 2 ≤ l) :
    ENNReal.ofReal (tubeP d 0 2) * B.law (coarseFirstUnion B y c R l F (1/4)) ≤
      B.law (coarseBuffered B y c R l F) := by
  let D := fun n => coarseFirstReport B y c R l F (1/4) n ∩ Gk B (l^2) ((l:ℝ)/4) n
  have disj : (↑(Finset.range (R^2+1)) : Set ℕ).PairwiseDisjoint D := by
    intro i hi j hj ne
    exact (coarseFirstReport_disjoint B y c R l F (1/4) hi hj ne).mono
      Set.inter_subset_left Set.inter_subset_left
  have mes (n) (_ : n ∈ Finset.range (R^2+1)) : MeasurableSet (D n) :=
    (coarseFirstReport_measurable ..).inter (measurableSet_Gk ..)
  unfold coarseFirstUnion coarseBuffered
  rw [measure_biUnion_finset disj mes, measure_biUnion_finset
    (coarseFirstReport_disjoint B y c R l F (1/4)) (fun _ _ => coarseFirstReport_measurable ..),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => grid_report_buffer B hd y n l big _
    (measurable_coarseFirstGrid ..)

theorem coarse_buffer_volume (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    (c : Cell d) (R l : ℕ) (F : Finset U) (big : tubeR0 d 0 2 ≤ l) :
    ENNReal.ofReal (tubeP d 0 2) * (∫⁻ y, B.law (coarseFirstUnion B y c R l F (1/4)) ∂volume) ≤
      ∫⁻ y, B.law (coarseBuffered B y c R l F) ∂volume := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => coarse_buffer_probability B hd y c R l F big
end ORRW.Theorem11.Coupling
