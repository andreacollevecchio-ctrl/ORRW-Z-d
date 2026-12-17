import BrownianFirstBuffer
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric
/-- Unbuffered input. The displacement constraint ends at a hit. -/
def approach (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) : Set Ξ :=
  {b | (∀ u ∈ F, H*l ≤ dist y u.val) ∧
    b ∈ hitInside B y (flagNeighbourhood F (16*l)) (closedBall y (J*(a*l:ℕ))) ((a*l)^2)}

/-- Observable on the first n+1 positions. Only the step into the target
is tested, and the step bound includes equality. -/
def reportGrid (y : Cell d) (F : Finset U) (l a : ℕ) (H J : ℝ) (n : ℕ) :
    Set (Fin (n+1) → Cell d) :=
  {x | (∀ u ∈ F, H*l ≤ dist y u.val) ∧
    (∀ i : Fin n, x i.castSucc ∈ (flagNeighbourhood F (16*l))ᶜ) ∧
    x (Fin.last n) ∈ flagNeighbourhood F (16*l) ∧
    (∀ i, dist (x i) y ≤ J*(a*l:ℕ)) ∧
    dist (x (Fin.last n)) (x ⟨n-1, by omega⟩) ≤ (l:ℝ)/4}

theorem measurable_reportGrid (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) (n : ℕ) : MeasurableSet (reportGrid y F l a H J n) := by
  have ma := measurable_flagNeighbourhood F (16*l)
  unfold reportGrid
  simp only [Set.setOf_and,Set.setOf_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.const _) (MeasurableSet.inter
    (MeasurableSet.iInter fun i => (measurable_pi_apply i.castSucc) ma.compl)
    (MeasurableSet.inter ((measurable_pi_apply _) ma) (MeasurableSet.inter ?_ ?_)))
  · exact MeasurableSet.iInter fun i =>
      measurableSet_le ((measurable_pi_apply i).dist measurable_const) measurable_const
  · exact measurableSet_le ((measurable_pi_apply _).dist (measurable_pi_apply _)) measurable_const

def report (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) (n : ℕ) :=
  gridFrom B y 0 n ⁻¹' reportGrid y F l a H J n

theorem measurable_report (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) (n : ℕ) : MeasurableSet (report B y F l a H J n) :=
  (show Measurable (gridFrom B y 0 n) from
    measurable_pi_lambda _ fun _ => measurable_const.add (B.measurablePath _))
    (measurable_reportGrid ..)

theorem report_iff (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) (n : ℕ) (b : Ξ) :
    b ∈ report B y F l a H J n ↔
      (∀ u ∈ F, H*l ≤ dist y u.val) ∧
      b ∈ firstIn B y (flagNeighbourhood F (16*l)) n ∧
      b ∈ stayInside B y (closedBall y (J*(a*l:ℕ))) n ∧
      dist (y+B.path n b) (y+B.path ((n-1:ℕ):ℝ) b) ≤ (l:ℝ)/4 := by
  simp only [report,Set.mem_preimage,reportGrid,Set.mem_setOf_eq,
    gridFrom,Nat.zero_add,Fin.val_last,Fin.coe_castSucc,firstIn,stayInside,mem_closedBall,Set.mem_compl_iff]
  constructor
  · rintro ⟨far,miss,hit,stay,step⟩
    exact ⟨far,⟨fun i hi => miss ⟨i,hi⟩,hit⟩,fun i hi => stay ⟨i,by omega⟩,step⟩
  · rintro ⟨far,⟨miss,hit⟩,stay,step⟩
    exact ⟨far,fun i => miss i.val i.isLt,hit,fun i => stay i.val (by omega),step⟩

theorem report_disjoint (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) :
    (↑(Finset.range ((a*l)^2)) : Set ℕ).PairwiseDisjoint
      (fun j => report B y F l a H J (j+1)) := by
  intro i _ j _ ne
  apply Set.disjoint_left.mpr
  intro b hi hj
  have u := ((report_iff ..).mp hi).2.1
  have v := ((report_iff ..).mp hj).2.1
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact v.1 _ (Nat.succ_lt_succ lt) u.2
  · exact u.1 _ (Nat.succ_lt_succ gt) v.2
end FineBridge
end ORRW.Theorem11.Coupling
