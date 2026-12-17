import EscapeReversePrepend
import CoarseTriggerWeights
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {Ξ : Type} [MeasurableSpace Ξ] {U : Finset (Cell d)}
open Metric

/-- Index the reversed continuation at an absolute time, including both ends. -/
theorem reversed_tail_at (B : OccupationBrownian d Ξ) (y : Cell d) (b : Ξ)
    (k n j : ℕ) (lo : k ≤ j) (hi : j ≤ k+n) :
    ∃ i : Fin (n+1), i.val + j = k+n ∧
      (fun a : Fin (n+1) => gridFrom B y k n b ⟨n-a.val, by omega⟩) i =
        y + B.path (j:ℝ) b := by
  refine ⟨⟨k+n-j,by omega⟩,by simp only; omega,?_⟩
  simp only [gridFrom,show k+(n-(k+n-j)) = j by omega]

theorem prefix_flag_clearance {z x : Cell d} {l : ℕ} (lp : 1 ≤ l)
    {F : Finset U} (clear : ∀ u ∈ F, 16*(l:ℝ) ≤ dist z u.val)
    (near : dist x z ≤ 6*l) (u : U) (hu : u ∈ F) : 8*(l:ℝ) < dist x u.val := by
  have pos : (0:ℝ) < l := by positivity
  linarith only [pos,clear u hu,near,dist_triangle z x u.val,dist_comm x z]

/-- Dwell at the end is checked from the reversed grid alone. The prefix
includes its last point, so there is no gap at the join. -/
theorem prepend_coarse_event (B : OccupationBrownian d Ξ) {c z y : Cell d} {R l n : ℕ}
    {F : Finset U} (lp : 1 ≤ l) (fit : 107*(l:ℝ) ≤ R) (loc : dist z c ≤ 1.65*R)
    (clear : ∀ u ∈ F, 16*(l:ℝ) ≤ dist z u.val)
    (low : (R:ℝ)^2/25 ≤ n) :
    stayInside B y (closedBall z (6*l)) (l^2) ∩
      (gridFrom B y (l^2) n ⁻¹' backwardsTest n (tangentGrid c R l (coarseHold R) F z n)) ⊆
      {b | coarseEscapeEvent B c R F l (l^2+n) y b} := by
  rintro b ⟨stay,tail⟩
  let X := fun j : Fin (n+1) => gridFrom B y (l^2) n b ⟨n-j.val,by omega⟩
  have good : X ∈ tangentGrid c R l (coarseHold R) F z n := tail
  have lp' : (0:ℝ) < l := by positivity
  constructor
  · intro j hj
    rw [← dist_eq_norm]
    by_cases h : l^2 ≤ j
    · obtain ⟨i,_,eq⟩ := reversed_tail_at B y b (l^2) n j h hj
      change X i = _ at eq
      rw [← eq]
      exact ⟨(good.2.2.1 i).trans (by linarith),fun u hu =>
        lt_trans (by linarith) (good.2.1 i u hu)⟩
    · have near := mem_closedBall.mp (stay j (le_of_not_ge h))
      exact ⟨(dist_triangle _ z _).trans (by linarith),prefix_flag_clearance lp clear near⟩
  · intro j hj late
    push_cast at late
    have h : l^2 ≤ j := by
      exact_mod_cast (show (l:ℝ)^2 ≤ j by linarith only [low,late])
    obtain ⟨i,s,eq⟩ := reversed_tail_at B y b (l^2) n j h hj
    have sr : (i.val:ℝ) + j = (l:ℝ)^2+n := by exact_mod_cast s
    have step : i.val ≤ coarseHold R := by
      exact_mod_cast (show (i.val:ℝ) ≤ coarseHold R by
        linarith only [sr,late,(coarseHold_bounds R).1,sq_nonneg (R:ℝ)])
    change X i = _ at eq
    rw [← dist_eq_norm,← eq]
    exact (good.2.2.2 i step).trans (by linarith)
end ORRW.Theorem11.Coupling
