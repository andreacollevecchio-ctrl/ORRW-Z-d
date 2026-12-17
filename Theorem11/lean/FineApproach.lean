import BrownianCoarseApproach
import FineCoverLate

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
open Metric
variable {d : ℕ} {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- Start at least Hℓ from every flag, and reach the closed 16ℓ neighbourhood
by (aℓ)² before leaving the closed ball of radius J(aℓ) about the start.
The confinement test includes the hitting tick and stops there. -/
def fineApproach (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) : Set Ξ :=
  {b | (∀ u ∈ F, H*l ≤ dist y u.val) ∧
    b ∈ hitInside B y (flagNeighbourhood F (16*l)) (closedBall y (J*(a*l:ℕ))) ((a*l)^2)}

theorem fineApproach_iff_first (B : OccupationBrownian d Ξ) (y : Cell d)
    (F : Finset U) (l a : ℕ) (H J : ℝ) (b : Ξ) :
    b ∈ fineApproach B y F l a H J ↔
      (∀ u ∈ F, H*l ≤ dist y u.val) ∧
      ∃ k ≤ (a*l)^2, b ∈ firstIn B y (flagNeighbourhood F (16*l)) k ∧
        (∀ i ≤ k, ‖B.path i b‖ ≤ J*(a*l:ℕ)) := by
  constructor
  · rintro ⟨far,t,ht,hit,live⟩
    have ex : ∃ k : ℕ, y+B.path k b ∈ flagNeighbourhood F (16*l) := ⟨t,hit⟩
    have kt := Nat.find_min' ex hit
    refine ⟨far,Nat.find ex,kt.trans ht,⟨fun i hi => Nat.find_min ex hi,Nat.find_spec ex⟩,?_⟩
    intro i hi
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left] using live i (hi.trans kt)
  · rintro ⟨far,k,hk,first,live⟩
    refine ⟨far,k,hk,first.2,?_⟩
    intro i hi
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact live i hi

theorem measurable_fineApproach_pair (B : OccupationBrownian d Ξ)
    (F : Finset U) (l a : ℕ) (H J : ℝ) :
    MeasurableSet {p : Cell d × Ξ | p.2 ∈ fineApproach B p.1 F l a H J} := by
  simp only [fineApproach,hitInside,stayInside,mem_setOf_eq,mem_closedBall]
  simp only [setOf_forall,setOf_exists,setOf_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.iUnion fun k =>
    MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter ?_ ?_))
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_fst.dist measurable_const)
  · exact (measurable_fst.add ((B.measurablePath _).comp measurable_snd))
      (measurable_flagNeighbourhood _ _)
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_fst.add ((B.measurablePath _).comp measurable_snd)).dist
        measurable_fst) measurable_const

theorem measurable_fineApproach (B : OccupationBrownian d Ξ) (y : Cell d)
    (F : Finset U) (l a : ℕ) (H J : ℝ) : MeasurableSet (fineApproach B y F l a H J) :=
  measurable_prodMk_left (x:=y) (measurable_fineApproach_pair B F l a H J)

theorem measurable_fineApproach_mass (B : OccupationBrownian d Ξ)
    (F : Finset U) (l a : ℕ) (H J : ℝ) :
    Measurable (fun y => B.law (fineApproach B y F l a H J)) := by
  haveI := B.probability
  exact measurable_measure_prodMk_left (ν:=B.law) (measurable_fineApproach_pair B F l a H J)

/-- A successful start is within J(aℓ)+26ℓ of a cover centre. -/
theorem fineApproach_start (B : OccupationBrownian d Ξ) {y : Cell d} {F : Finset U}
    {l a : ℕ} {H J : ℝ} {b : Ξ} {C : Finset (Cell d)}
    (cov : ∀ u ∈ F, ∃ x ∈ C, dist u.val x ≤ 10*l)
    (hb : b ∈ fineApproach B y F l a H J) :
    y ∈ ⋃ x ∈ C, closedBall x (J*(a*l:ℕ)+26*l) := by
  obtain ⟨_,t,_,⟨u,hu,near⟩,live⟩ := hb
  obtain ⟨x,hx,close⟩ := cov u hu
  refine mem_iUnion₂.mpr ⟨x,hx,mem_closedBall.mpr ?_⟩
  have move := mem_closedBall.mp (live t le_rfl)
  rw [dist_comm] at move
  linarith only [move,near,close,dist_triangle y (y+B.path t b) u.val,dist_triangle y u.val x]

theorem fineApproach_mass_finite (B : OccupationBrownian d Ξ)
    {F : Finset U} {m l : ℕ} (cov : FineCoverAt F m l) (a : ℕ) (H J : ℝ) :
    (∫⁻ y, B.law (fineApproach B y F l a H J) ∂volume) ≠ ∞ := by
  haveI := B.probability
  obtain ⟨C,_,cover⟩ := cov
  let D := ⋃ x ∈ C, closedBall x (J*(a*l:ℕ)+26*l)
  have md : MeasurableSet D := C.measurableSet_biUnion fun _ _ => measurableSet_closedBall
  have fin : volume D ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.mpr (fun _ _ => measure_closedBall_lt_top.ne))
    (measure_biUnion_finset_le C _)
  apply ne_top_of_le_ne_top fin
  have eq : (∫⁻ y, D.indicator (fun _ => (1:ℝ≥0∞)) y ∂volume) = volume D := by
    rw [lintegral_indicator_const md,one_mul]
  rw [← eq]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy]
    exact prob_le_one
  · have empty : fineApproach B y F l a H J = ∅ :=
      Set.Subset.antisymm (fun _ h => (hy (fineApproach_start B cover h)).elim) (empty_subset _)
    rw [empty,measure_empty]
    exact zero_le _

end ORRW.Theorem11.Coupling
