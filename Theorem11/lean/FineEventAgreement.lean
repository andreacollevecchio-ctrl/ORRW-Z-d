import FineBufferedTrigger
import FineTriggerHitMass
import ChosenTrialInduction
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Metric Filter

/-- The two descriptions of the event before testing the last step agree. -/
theorem fineApproach_eq_approach (B : OccupationBrownian d Ξ) (y : Cell d)
    (F : Finset U) (l a : ℕ) (H J : ℝ) :
    fineApproach B y F l a H J = FineBridge.approach B y F l a H J := rfl

/-- The occupation reports use the same confinement centre and the same endpoint. -/
theorem fineVisitGrid_eq_occGrid (F : Finset U) (l a n : ℕ) (H J : ℝ) (S : Set (Cell d)) :
    fineVisitGrid F l a n H J S = FineBridge.occGrid F S l a H J n := rfl

/-- Pathwise identity for the retained report, including a final-tick
hit, equality in the landing bound and the last tick of the buffer. -/
theorem fineBuffered_eq_buffered (B : OccupationBrownian d Ξ) (F : Finset U)
    (l a : ℕ) (H J : ℝ) (y : Cell d) :
    fineBuffered B F l a H J y = FineBridge.buffered B y F l a H J := by
  ext b
  refine Iff.trans ?_ (FineBridge.buffered_iff B y F l a H J b).symm
  constructor
  · rintro ⟨far,k,lo,hi,rest⟩
    exact ⟨k,lo,hi,far,rest⟩
  · rintro ⟨k,lo,hi,far,rest⟩
    exact ⟨far,k,lo,hi,rest⟩

theorem fineBuffered_subset_fineApproach (B : OccupationBrownian d Ξ)
    (F : Finset U) (l a : ℕ) (H J : ℝ) (y : Cell d) :
    fineBuffered B F l a H J y ⊆ fineApproach B y F l a H J := by
  rintro b ⟨far,k,_,hi,_,hit,conf,_,_⟩
  exact ⟨far,k,hi,hit,fun i h => mem_closedBall.mpr (conf i h)⟩

theorem measurable_fineBuffered_pair (B : OccupationBrownian d Ξ)
    (F : Finset U) (l a : ℕ) (H J : ℝ) :
    MeasurableSet {p : Cell d × Ξ | p.2 ∈ fineBuffered B F l a H J p.1} := by
  have pos (i : ℕ) : Measurable (fun p : Cell d × Ξ => p.1 + B.path i p.2) :=
    measurable_fst.add ((B.measurablePath _).comp measurable_snd)
  simp only [fineBuffered,mem_setOf_eq]
  simp only [setOf_forall,setOf_exists,setOf_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.iUnion fun k =>
    MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter (MeasurableSet.const _)
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
        (MeasurableSet.inter ?_ ?_))))))
  · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_fst.dist measurable_const)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_lt measurable_const ((pos i).dist measurable_const)
  · exact MeasurableSet.iUnion fun _ => MeasurableSet.inter (MeasurableSet.const _)
      (measurableSet_le ((pos k).dist measurable_const) measurable_const)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le ((pos i).dist measurable_fst) measurable_const
  · exact measurableSet_le ((pos (k-1)).dist (pos k)) measurable_const
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le ((pos (k+i)).dist (pos k)) measurable_const

theorem measurable_fineBuffered (B : OccupationBrownian d Ξ) (F : Finset U)
    (l a : ℕ) (H J : ℝ) (y : Cell d) :
    MeasurableSet (fineBuffered B F l a H J y) :=
  measurable_prodMk_left (x:=y) (measurable_fineBuffered_pair B F l a H J)

theorem measurable_fineBuffered_mass (B : OccupationBrownian d Ξ)
    (F : Finset U) (l a : ℕ) (H J : ℝ) :
    Measurable (fun y => B.law (fineBuffered B F l a H J y)) := by
  haveI := B.probability
  exact measurable_measure_prodMk_left (ν:=B.law) (measurable_fineBuffered_pair B F l a H J)

theorem fineBuffered_mass_finite (B : OccupationBrownian d Ξ)
    {F : Finset U} {m l : ℕ} (cover : FineCoverAt F m l) (a : ℕ) (H J : ℝ) :
    (∫⁻ y, B.law (fineBuffered B F l a H J y) ∂volume) ≠ ∞ :=
  ne_top_of_le_ne_top (fineApproach_mass_finite B cover a H J)
    (lintegral_mono fun y => measure_mono (fineBuffered_subset_fineApproach B F l a H J y))
end ORRW.Theorem11.Coupling
