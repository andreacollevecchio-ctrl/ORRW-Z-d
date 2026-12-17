import FineLandingVolume
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

/-- A bad step is charged only at its landing position. No preceding or
subsequent increments are constrained by this upper bound. -/
def rejected (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U) (l j : ℕ) : Set Ξ :=
  {b | b ∈ (Gk B 1 ((l:ℝ)/4) j)ᶜ ∧
    y+B.path ((j+1:ℕ):ℝ) b ∈ flagNeighbourhood F (16*l)}

theorem measurable_rejected_mass (B : OccupationBrownian d Ξ) (F : Finset U) (l j : ℕ) :
    Measurable (fun y => B.law (rejected B y F l j)) := by
  haveI := B.probability
  let E : Set (Cell d × Ξ) := {p | p.2 ∈ (Gk B 1 ((l:ℝ)/4) j)ᶜ ∧
    p.1 + B.path ((j+1:ℕ):ℝ) p.2 ∈ flagNeighbourhood F (16*l)}
  have m : MeasurableSet E := (measurable_snd (measurableSet_Gk ..).compl).inter
    ((measurable_fst.add ((B.measurablePath _).comp measurable_snd)) (measurable_flagNeighbourhood ..))
  exact measurable_measure_prodMk_left (ν:=B.law) m

noncomputable def unitCost (d m l : ℕ) : ℝ :=
  (2*(d:ℝ)*Real.exp (-(5/(11*d:ℝ)*((l:ℝ)/4)^2))) *
    ((m:ℝ)*((26*(l:ℝ))^d * cellUnitVol d))

theorem unitCost_nonneg (d m l : ℕ) : 0 ≤ unitCost d m l := by
  have := cellUnitVol_pos d
  unfold unitCost
  positivity

theorem rejected_volume (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    {F : Finset U} {m l : ℕ} (lp : 1 ≤ l) (cover : FineCoverAt F m l) (j : ℕ) :
    (∫⁻ y, B.law (rejected B y F l j) ∂volume) ≤ ENNReal.ofReal (unitCost d m l) := by
  haveI := B.probability
  unfold rejected unitCost
  rw [landing_volume B _ (measurable_flagNeighbourhood ..) (measurableSet_Gk ..).compl,
    ENNReal.ofReal_mul (by positivity)]
  have prob := block_max_good B hd j 1 (show 0 < (l:ℝ)/4 by positivity)
  simp only [Nat.cast_one,div_one] at prob
  have q := ENNReal.ofReal_le_ofReal prob
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at q
  exact mul_le_mul' q (fine_target_volume cover)

theorem rejected_sum (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    {F : Finset U} {m l : ℕ} (lp : 1 ≤ l) (cover : FineCoverAt F m l) (N : ℕ) :
    (∫⁻ y, ∑ j ∈ Finset.range N, B.law (rejected B y F l j) ∂volume) ≤
      ENNReal.ofReal (N * unitCost d m l) := by
  rw [lintegral_finset_sum _ (fun j _ => measurable_rejected_mass B F l j)]
  refine (Finset.sum_le_sum (fun j _ => rejected_volume B hd lp cover j)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
end FineBridge
end ORRW.Theorem11.Coupling
