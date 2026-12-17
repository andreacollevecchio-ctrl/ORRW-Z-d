import FineTangentGrid
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Metric

noncomputable def fineGridWeight (B : OccupationBrownian d Ξ) (F : Finset U) (z : Cell d)
    (l a n : ℕ) (H J : ℝ) : ℝ :=
  ((l:ℝ)^d)⁻¹ *
    (∫⁻ x, B.law {b | (fun j => x + B.path (j.val:ℝ) b) ∈ fineTangentGrid F z l a n H J}
      ∂volume).toReal

/-- An integrated forward test pays for a complete escape at time 4L².
The chosen n can depend on the tangent point and rate. -/
theorem fine_grid_escape (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a n : ℕ} (cover : FineCoverAt F m l) (big : d ≤ l)
    {D J p : ℝ} (hD : 1 ≤ D) (hJ : 20*(d:ℝ) ≤ J) (ha : fineLateCut d m (2*D) < a)
    (hp : 0 < p) (pre : TangentPrefix d l p)
    (time : n ≤ (a*l)^2 + l^2) {z : Cell d} (clear : ∀ j ∈ F, 16*(l:ℝ) ≤ dist z j.val)
    (y : Cell d) (hy : dist y z ≤ 3*l) :
    (3/4*p) * fineGridWeight B F z l a n (fineFar d m D) J ≤
      B.law.real {b | fineEscapeEvent B F l z D ((3*J+4)*a) (4*a^2*l^2) y b} := by
  haveI := B.probability
  have jp : 2 ≤ J := by linarith [(show (4:ℝ) ≤ d by exact_mod_cast hd)]
  have stage := pre.forward B hy (measurable_fineTangentGrid F z l a n (fineFar d m D) J)
    (fun _ h => h.1)
  have arrive := stage.trans (measure_mono
    (prepend_fine_arrival B (by omega : 1 ≤ l) (by omega : 1 ≤ a) jp clear))
  have prob := ENNReal.toReal_mono (measure_ne_top _ _) arrive
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at prob
  refine le_trans ?_ (fine_continue_to_four B hd cover big hD hJ ha time z y)
  unfold fineGridWeight
  rw [mul_assoc (3/4:ℝ) p,← mul_assoc p]
  exact mul_le_mul_of_nonneg_left prob (by norm_num)

noncomputable def fineEscapeParamsFor {D J : ℝ} {a : ℕ} (hD : 1 ≤ D)
    (jp : 0 < J) (ap : 0 < a) : FineEscapeParams :=
  ⟨D,(3*J+4)*a,4*a^2,hD,by positivity⟩

theorem fine_support_of_grid (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a n : ℕ} (cover : FineCoverAt F m l) (big : d ≤ l)
    {D J p : ℝ} (hD : 1 ≤ D) (hJ : 20*(d:ℝ) ≤ J) (ha : fineLateCut d m (2*D) < a)
    (hp : 0 < p) (pre : TangentPrefix d l p)
    (time : n ≤ (a*l)^2 + l^2) {z : Cell d} (clear : ∀ j ∈ F, 16*(l:ℝ) ≤ dist z j.val) :
    FineSupportAt B.rate
      (fineEscapeParamsFor hD (J:=J) (a:=a)
        (by linarith [(show (4:ℝ) ≤ d by exact_mod_cast hd)]) (by omega))
      F l z ((3/4*p) * fineGridWeight B F z l a n (fineFar d m D) J) := by
  apply fineSupportAt_of_one B
  · unfold fineGridWeight
    positivity
  · exact fun y hy => fine_grid_escape B hd cover big hD hJ ha hp pre time clear y
      (mem_closedBall.mp hy)
end ORRW.Theorem11.Coupling
