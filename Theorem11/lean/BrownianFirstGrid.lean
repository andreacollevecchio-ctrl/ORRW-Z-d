import BrownianCoarseApproach
import BrownianGridOvershoot
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- A report on observations through n only. No condition is imposed
on any increment after the first hit, even in the step-size test. -/
def coarseFirstGrid (c : Cell d) (R l : ℕ) (F : Finset U) (ε : ℝ) (n : ℕ) :
    Set (Fin (n+1) → Cell d) :=
  {x | (coarseHold R < n ∧ n ≤ coarseHold R + R^2/2) ∧
    dist (x 0) c ≤ 0.4*R ∧
    (∀ i, i.val ≤ coarseHold R → dist (x i) c ≤ 0.7*R) ∧
    (∀ i, dist (x i) c ≤ 1.6*R) ∧
    (∀ i : Fin n, x i.castSucc ∈ (flagNeighbourhood F (16*l))ᶜ ∧
      dist (x i.succ) (x i.castSucc) ≤ ε*l) ∧
    x (Fin.last n) ∈ flagNeighbourhood F (16*l)}

theorem measurable_coarseFirstGrid (c : Cell d) (R l : ℕ) (F : Finset U) (ε : ℝ) (n : ℕ) :
    MeasurableSet (coarseFirstGrid c R l F ε n) := by
  have ma := measurable_flagNeighbourhood F (16*l)
  have mc (i : Fin (n+1)) (r : ℝ) : MeasurableSet {x : Fin (n+1) → Cell d | dist (x i) c ≤ r} :=
    measurableSet_le ((measurable_pi_apply _).dist measurable_const) measurable_const
  unfold coarseFirstGrid
  simp only [Set.setOf_and,Set.setOf_forall]
  refine ((MeasurableSet.const _).inter (MeasurableSet.const _)).inter ?_
  refine (mc _ _).inter ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => mc i _).inter
    ((MeasurableSet.iInter fun i => mc i _).inter (MeasurableSet.inter ?_ ?_)))
  · refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
    · exact (measurable_pi_apply i.castSucc) ma.compl
    · exact measurableSet_le ((measurable_pi_apply i.succ).dist
        (measurable_pi_apply i.castSucc)) measurable_const
  · exact (measurable_pi_apply (Fin.last n)) ma

def coarseFirstReport (B : OccupationBrownian d Ξ) (y c : Cell d) (R l : ℕ)
    (F : Finset U) (ε : ℝ) (n : ℕ) : Set Ξ :=
  gridFrom B y 0 n ⁻¹' coarseFirstGrid c R l F ε n

theorem coarseFirstReport_measurable (B : OccupationBrownian d Ξ) (y c : Cell d) (R l : ℕ)
    (F : Finset U) (ε : ℝ) (n : ℕ) :
    MeasurableSet (coarseFirstReport B y c R l F ε n) :=
  (show Measurable (gridFrom B y 0 n) from
    measurable_pi_lambda _ fun _ => measurable_const.add (B.measurablePath _))
    (measurable_coarseFirstGrid ..)

theorem coarseFirstReport_first (B : OccupationBrownian d Ξ) (y c : Cell d) (R l : ℕ)
    (F : Finset U) (ε : ℝ) (n : ℕ) :
    coarseFirstReport B y c R l F ε n ⊆ firstIn B y (flagNeighbourhood F (16*l)) n := by
  intro z hz
  change gridFrom B y 0 n z ∈ coarseFirstGrid c R l F ε n at hz
  refine ⟨fun i hi => ?_,?_⟩
  · simpa only [gridFrom, Nat.zero_add, Set.mem_compl_iff] using
      (hz.2.2.2.2.1 ⟨i,hi⟩).1
  · simpa only [gridFrom,Fin.val_last,Nat.zero_add] using hz.2.2.2.2.2

theorem coarseFirstReport_disjoint (B : OccupationBrownian d Ξ) (y c : Cell d) (R l : ℕ)
    (F : Finset U) (ε : ℝ) :
    (↑(Finset.range (R^2+1)) : Set ℕ).PairwiseDisjoint (coarseFirstReport B y c R l F ε) := by
  intro i hi j hj ne
  exact (firstIn_disjoint B y (flagNeighbourhood F (16*l)) (R^2) hi hj ne).mono
    (coarseFirstReport_first ..) (coarseFirstReport_first ..)
end ORRW.Theorem11.Coupling
