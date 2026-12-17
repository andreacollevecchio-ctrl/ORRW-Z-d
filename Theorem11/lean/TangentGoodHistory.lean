import TangentWeights
import BrownianRoundedCoarse
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- Choose the upward-rounded dwell prefix and use every tick of the
independent post-hit block, including its endpoint. -/
theorem coarseBuffered_goodHit (B : OccupationBrownian d Ξ) (y c : Cell d)
    (R l : ℕ) (F : Finset U) :
    coarseBuffered B y c R l F ⊆ goodHit B c R l (coarseHold R) (R^2/2) (l^2) F y := by
  intro z hz
  obtain ⟨k,_,report,after⟩ := Set.mem_iUnion₂.mp hz
  have grid : gridFrom B y 0 k z ∈ coarseFirstGrid c R l F (1/4) k := report
  have first := coarseFirstReport_first B y c R l F (1/4) k report
  have low := grid.1.1
  have eq (i : Fin (k+1)) : gridFrom B y 0 k z i = y + B.path i.val z := by
    simp only [gridFrom,Nat.zero_add]
  refine ⟨k,by omega,low.le,grid.1.2,?_,?_,?_,first.2,?_,?_⟩
  · intro i hi
    have q := grid.2.2.1 ⟨i,by omega⟩ hi
    rwa [eq] at q
  · intro i hi u hu
    exact lt_of_not_ge fun h => first.1 i hi ⟨u,hu,h⟩
  · intro i hi
    have q := grid.2.2.2.1 ⟨i,by omega⟩
    rwa [eq] at q
  · let i : Fin k := ⟨k-1,by omega⟩
    have e : i.succ = Fin.last k := Fin.ext (by simp only [i,Fin.val_succ,Fin.val_last]; omega)
    have q := (grid.2.2.2.2.1 i).2
    rw [e,eq,eq,dist_comm] at q
    exact q.trans (by linarith)
  · intro i hi
    rw [dist_add_left,dist_eq_norm]
    exact after _ hi

theorem goodHit_mass_of_buffer (B : OccupationBrownian d Ξ) (c : Cell d)
    (R l : ℕ) (F : Finset U) :
    (∫⁻ y, B.law (coarseBuffered B y c R l F) ∂volume) ≤
      ∫⁻ y, B.law (goodHit B c R l (coarseHold R) (R^2/2) (l^2) F y) ∂volume :=
  lintegral_mono fun y => measure_mono (coarseBuffered_goodHit B y c R l F)

theorem tangent_time_window {R l n : ℕ}
    (hn : n ∈ roundTimes (coarseHold R) (R^2/2) (l^2)) (fit : l ≤ R) :
    (R:ℝ)^2/25 ≤ n ∧ (n:ℝ) + (l:ℝ)^2 ≤ 3*(R:ℝ)^2 := by
  obtain ⟨hn,lo⟩ := Finset.mem_filter.mp hn
  have stay := (coarseHold_bounds R).1
  constructor
  · have : (coarseHold R:ℝ) ≤ n := by exact_mod_cast lo
    linarith [sq_nonneg (R:ℝ)]
  · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
    have bound : m ≤ (coarseHold R + R^2/2) / l^2 + 1 :=
      Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have high := Nat.mul_le_mul_left (l^2) bound
    rw [Nat.mul_add,Nat.mul_one] at high
    have total := (Nat.mul_div_le (coarseHold R + R^2/2) (l^2)).trans (coarseHold_bounds R).2.2
    have p := Nat.pow_le_pow_left fit 2
    exact_mod_cast (show l^2*m+l^2 ≤ 3*R^2 by omega)

theorem tangent_time_nonempty (R l : ℕ) (lp : 1 ≤ l) :
    (roundTimes (coarseHold R) (R^2/2) (l^2)).Nonempty := by
  let k := coarseHold R + R^2/2
  refine ⟨l^2*(k/l^2+1),Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨k/l^2+1,Finset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩,?_⟩⟩
  exact (Nat.le_add_right (coarseHold R) (R^2/2)).trans
    (Nat.lt_mul_div_succ k (by positivity : 0 < l^2)).le

theorem tangentWeight_max (B : OccupationBrownian d Ξ) (c : Cell d)
    (R l : ℕ) (lp : 1 ≤ l) (F : Finset U) (z : Cell d) :
    ∃ n ∈ roundTimes (coarseHold R) (R^2/2) (l^2),
      tangentWeight B c R l (coarseHold R) (R^2/2) (l^2) F z =
        ∫⁻ y, reversedMass B c R l (coarseHold R) F z n y ∂volume :=
  Finset.exists_mem_eq_sup _ (tangent_time_nonempty R l lp) _
end ORRW.Theorem11.Coupling
