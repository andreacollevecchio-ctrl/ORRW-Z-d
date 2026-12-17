import EscapePrepend
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Metric
variable {Ξ : Type} [MeasurableSpace Ξ] {l : ℕ} {a : ℝ}

/-- The test is written in the forward hitting order. Its last point locates
the entire reversed mass inside the domain of the prefix estimate. -/
theorem TangentPrefix.reverse (pre : TangentPrefix d l a) (B : OccupationBrownian d Ξ)
    {z y : Cell d} (hy : dist y z ≤ 3*l)
    {n : ℕ} {D : Set (Fin (n+1) → Cell d)} (mD : MeasurableSet D)
    (loc : ∀ x ∈ D, dist (x (Fin.last n)) z ≤ 2*l) :
    ENNReal.ofReal (a * ((l:ℝ)^d)⁻¹) *
      (∫⁻ x, B.law {b | (fun j => x + B.path ((n-j.val:ℕ):ℝ) b) ∈ D} ∂volume) ≤
      B.law (stayInside B y (closedBall z (6*l)) (l^2) ∩
        (gridFrom B y (l^2) n ⁻¹' backwardsTest n D)) := by
  refine le_trans ?_ (pre Ξ B z y hy n _ (backwardsTest_measurable n mD))
  apply mul_le_mul' le_rfl
  rw [← lintegral_indicator measurableSet_closedBall]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ closedBall z (2*l)
  · rw [Set.indicator_of_mem hx]
    apply measure_mono
    intro b hb
    change (fun j : Fin (n+1) => x + B.path ((0+(n-j.val):ℕ):ℝ) b) ∈ D
    simpa only [Nat.zero_add] using hb
  · rw [Set.indicator_of_not_mem hx]
    refine le_trans (measure_mono (t:=∅) ?_) (le_of_eq measure_empty)
    intro b hb
    have e := loc _ hb
    simp only [Fin.val_last,Nat.sub_self,Nat.cast_zero,B.zero,add_zero] at e
    exact (hx (mem_closedBall.mpr e)).elim

theorem TangentPrefix.forward (pre : TangentPrefix d l a) (B : OccupationBrownian d Ξ)
    {z y : Cell d} (hy : dist y z ≤ 3*l)
    {n : ℕ} {D : Set (Fin (n+1) → Cell d)} (mD : MeasurableSet D)
    (loc : ∀ x ∈ D, dist (x (Fin.last n)) z ≤ 2*l) :
    ENNReal.ofReal (a * ((l:ℝ)^d)⁻¹) *
      (∫⁻ x, B.law {b | (fun j => x + B.path (j.val:ℝ) b) ∈ D} ∂volume) ≤
      B.law (stayInside B y (closedBall z (6*l)) (l^2) ∩
        (gridFrom B y (l^2) n ⁻¹' backwardsTest n D)) := by
  rw [reversal_duality B n mD]
  exact pre.reverse B hy mD loc
end ORRW.Theorem11.Coupling
