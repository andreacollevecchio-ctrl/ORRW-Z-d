import CoarseEscapePath
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {Ξ : Type} [MeasurableSpace Ξ] {U : Finset (Cell d)}
open Metric

/-- Choose the deterministic maximizing time before quantifying over the
initial position. This same time works throughout the starting ball. -/
theorem coarse_weight_uniform_start (B : OccupationBrownian d Ξ) {c z : Cell d}
    {R l : ℕ} {F : Finset U} {a : ℝ} (ha : 0 < a) (pre : TangentPrefix d l a)
    (lp : 1 ≤ l) (fit : 107*(l:ℝ) ≤ R) (loc : dist z c ≤ 1.65*R)
    (clear : ∀ u ∈ F, 16*(l:ℝ) ≤ dist z u.val) :
    ∃ t : ℕ, (R:ℝ)^2/25 ≤ t ∧ (t:ℝ) ≤ 3*(R:ℝ)^2 ∧
      ∀ y ∈ closedBall z (3*(l:ℝ)), a * coarseRawWeight B c R l F z ≤
        B.law.real {b | coarseEscapeEvent B c R F l t y b} := by
  haveI := B.probability
  have p : (0:ℝ) < l := by positivity
  obtain ⟨n,hn,best⟩ := tangentWeight_max B c R l lp F z
  have le : l ≤ R := by exact_mod_cast (show (l:ℝ) ≤ R by linarith)
  obtain ⟨low,up⟩ := tangent_time_window hn le
  refine ⟨l^2+n,by push_cast; nlinarith,by push_cast; linarith,?_⟩
  intro y hy
  have step := pre.reverse B (mem_closedBall.mp hy)
    (measurable_tangentGrid c R l (coarseHold R) F z n)
    (fun _ h => h.1.trans (by linarith))
  have cmp := step.trans (measure_mono (prepend_coarse_event B lp fit loc clear low))
  have bound := ENNReal.toReal_mono (measure_ne_top _ _) cmp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at bound
  unfold coarseRawWeight
  rw [best,← mul_assoc]
  exact bound

/-- Turn normalized integrals into weights at a fixed deterministic rate.
No single choice of weights is required to work across different rates. -/
theorem coarse_net_of_raw (B : OccupationBrownian d Ξ) {c : Cell d}
    {R l k : ℕ} {F : Finset U} {a p : ℝ} (ha : 0 < a) (pre : TangentPrefix d l a)
    (lp : 1 ≤ l) (fit : 107*(l:ℝ) ≤ R)
    (N : TangentNet F l p (coarseRawCap d) k (coarseRawSupport B c R l F)) :
    Nonempty (TangentNet F l (a*p) (max 1 (a*coarseRawCap d)) k
      (fun j z w => CoarseSupportAt B.rate c R F l j.val z w)) := by
  refine ⟨⟨N.points,N.sep,N.near,N.near_mem,N.tangent,N.clear,fun z => a * N.weight z,
    fun z hz => mul_nonneg ha.le (N.weight0 z hz),fun z hz =>
      (mul_le_mul_of_nonneg_left (N.weight1 z hz) ha.le).trans (le_max_right _ _),?_,?_⟩⟩
  · intro z hz
    obtain ⟨loc,near,eq⟩ := N.supported z hz
    obtain ⟨t,lo,up,prob⟩ := coarse_weight_uniform_start B ha pre lp fit loc (N.clear z hz)
    exact coarseSupportAt_of_one B (mul_nonneg ha.le (N.weight0 z hz)) near t lo up
      (by simpa only [eq] using prob)
  · rw [← Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left N.mass ha.le
end ORRW.Theorem11.Coupling
