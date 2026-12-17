import OccupationBlocks
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Classical

namespace ORRW.Theorem11.Occupation


/-- One covariance is used at all stopping starts and horizons. Its quadratic
form lies between 0.9 and 1.1 times the squared Euclidean norm. -/
structure OccupationBrownian (d : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] where
  law : Measure Ξ
  probability : IsProbabilityMeasure law
  path : ℝ → Ξ → EuclideanSpace ℝ (Fin d)
  rate : EuclideanSpace ℝ (Fin d) → ℝ≥0
  spectrum : ∀ u, 0.9*‖u‖^2 ≤ (rate u : ℝ) ∧ (rate u : ℝ) ≤ 1.1*‖u‖^2
  zero : ∀ b, path 0 b = 0
  continuousPath : ∀ b, Continuous (fun t => path t b)
  measurablePath : ∀ t, Measurable (path t)
  independent : ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → 0 ≤ t 0 →
    iIndepFun (fun (j : Fin n) (b : Ξ) => path (t (j.val+1)) b - path (t j.val) b) law
  gaussian : ∀ (u : EuclideanSpace ℝ (Fin d)) (s t : ℝ), 0 ≤ s → 0 ≤ t →
    law.map (fun b => ⟪u, path t b - path s b⟫_ℝ) =
      gaussianReal 0 (⟨|t-s|, abs_nonneg _⟩ * rate u)

/-- The condition on earlier ticks includes the first hit of a hole, outer
exit, or stopping tick itself in the comparison. -/
def tracksUntil {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (B : OccupationBrownian d Ξ) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (region : Set (EuclideanSpace ℝ (Fin d))) (s m : ℕ) (v : Ω) (b : Ξ) : Prop :=
  ∀ j ≤ m, s+j ≤ T v → (∀ i < j, Y v (s+i) ∈ region) →
    dist (Y v (s+j)) (Y v s + B.path j b) ≤ (m:ℝ)^(0.492:ℝ)

def occupationStop {Ω H : Type*} (history : ℕ → Ω → H) (σ : Ω → ℕ) : Prop :=
  ∀ w v, history (σ w) w = history (σ w) v → σ v = σ w

def observedAt {Ω H : Type*} (history : ℕ → Ω → H) (σ : Ω → ℕ) (w : Ω) : ℕ × H :=
  (σ w, history (σ w) w)

/-- The hypothesis of Lemma 3.5 on the marked walk. Each comparison can
use its own coupling. Both conditional marginals and the failure mass
are specified, uniformly for r² ≤ m ≤ 4R². -/
def StoppedOccupationComparison {d : ℕ} {Ω H Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (history : ℕ → Ω → H) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (region : Set (EuclideanSpace ℝ (Fin d))) (r R : ℕ) (B : OccupationBrownian d Ξ) : Prop :=
  ∀ σ, occupationStop history σ → ∀ w, σ w < T w → Y w (σ w) ∈ region →
    let E := observedAt history σ ⁻¹' {observedAt history σ w}
    μ E ≠ 0 → ∀ m, r^2 ≤ m → m ≤ 4*R^2 →
      ∃ (π : Measure (Ω × Ξ)), IsProbabilityMeasure π ∧
        MeasurePreserving Prod.fst π (cond μ E) ∧ MeasurePreserving Prod.snd π B.law ∧
        ∃ F : Set (Ω × Ξ), MeasurableSet F ∧ π.real F ≤ (m:ℝ)^(-6:ℝ) ∧
          ∀ p ∉ F, tracksUntil B Y T region (σ w) m p.1 p.2

/-- Transfer a fresh-to-Brownian coupling to the marked window on the same
proposal word. The marked-to-fresh failure is measured under the conditional
word marginal. This is the interface for the stopped retry estimate. -/
theorem tracksViaFresh {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (B : OccupationBrownian d Ξ) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (region : Set (EuclideanSpace ℝ (Fin d))) (s m : ℕ) (fresh : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    {ν : Measure Ω} {π : Measure (Ω × Ξ)} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (word : MeasurePreserving Prod.fst π ν) (D : Set Ω) (F : Set (Ω × Ξ))
    (mD : MeasurableSet D) (mF : MeasurableSet F)
    (retry : ν.real D ≤ (m:ℝ)^(-450:ℝ)) (gaussian : π.real F ≤ (m:ℝ)^(-15:ℝ))
    (close : ∀ v ∉ D, ∀ j ≤ m, s+j ≤ T v → (∀ i < j, Y v (s+i) ∈ region) →
      dist (Y v (s+j)) (Y v s + fresh v j) ≤ (m:ℝ)^(0.05:ℝ))
    (brownian : ∀ p ∉ F, ∀ j ≤ m, dist (fresh p.1 j) (B.path j p.2) ≤ (m:ℝ)^(0.49:ℝ))
    (errors : (m:ℝ)^(0.05:ℝ)+(m:ℝ)^(0.49:ℝ) ≤ (m:ℝ)^(0.492:ℝ))
    (masses : (m:ℝ)^(-450:ℝ)+(m:ℝ)^(-15:ℝ) ≤ (m:ℝ)^(-6:ℝ)) :
    ∃ A : Set (Ω × Ξ), MeasurableSet A ∧ π.real A ≤ (m:ℝ)^(-6:ℝ) ∧
      ∀ p ∉ A, tracksUntil B Y T region s m p.1 p.2 := by
  have pull : π.real (Prod.fst ⁻¹' D) = ν.real D := by
    change (π (Prod.fst ⁻¹' D)).toReal = (ν D).toReal
    rw [← word.map_eq, Measure.map_apply word.measurable mD]
  refine ⟨Prod.fst ⁻¹' D ∪ F, (word.measurable mD).union mF,
    (measureReal_union_le _ _).trans ((add_le_add (pull.le.trans retry) gaussian).trans masses), ?_⟩
  intro p good j jm jt inRegion
  refine (dist_triangle _ (Y p.1 s + fresh p.1 j) _).trans ((add_le_add
    (close p.1 (fun h => good (Or.inl h)) j jm jt inRegion) ?_).trans errors)
  simpa using brownian p (fun h => good (Or.inr h)) j jm

/-- One lower cutoff suffices for both error budgets in the fresh/marked
composition. -/
theorem occupationComparisonScales : ∀ᶠ m : ℕ in Filter.atTop,
    (m:ℝ)^(0.05:ℝ)+(m:ℝ)^(0.49:ℝ) ≤ (m:ℝ)^(0.492:ℝ) ∧
    (m:ℝ)^(-450:ℝ)+(m:ℝ)^(-15:ℝ) ≤ (m:ℝ)^(-6:ℝ) := by
  have growth := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.002)).comp tendsto_natCast_atTop_atTop
  filter_upwards [growth.eventually_ge_atTop 2, Filter.eventually_ge_atTop 2] with m grow m2
  change (2:ℝ) ≤ (m:ℝ)^(0.002:ℝ) at grow
  have two : (2:ℝ) ≤ m := by exact_mod_cast m2
  have one : (1:ℝ) ≤ m := by linarith
  have mp : 0 < (m:ℝ) := by linarith
  have mono (a b : ℝ) (h : a ≤ b) := Real.rpow_le_rpow_of_exponent_le one h
  constructor
  · rw [show (0.492:ℝ)=0.49+0.002 by norm_num, Real.rpow_add mp]
    linarith only [mono 0.05 0.49 (by norm_num), mul_le_mul_of_nonneg_left grow (Real.rpow_nonneg mp.le (0.49:ℝ))]
  · have huge : (2:ℝ) ≤ (m:ℝ)^(9:ℝ) := two.trans (by simpa only [Real.rpow_one] using mono 1 9 (by norm_num))
    rw [show (-6:ℝ) = -15+9 by norm_num, Real.rpow_add mp]
    linarith only [mono (-450) (-15) (by norm_num), mul_le_mul_of_nonneg_left huge (Real.rpow_nonneg mp.le (-15:ℝ))]

section Transfer

variable {Ω Ξ : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Ξ]

private theorem marginalIntegral {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {π : Measure X} {P : Measure S} {f : X → S} (mp : MeasurePreserving f π P)
    (g : S → ℝ) (ig : Integrable g P) : (∫ x, g (f x) ∂π) = ∫ s, g s ∂P := by
  have h := ig.aestronglyMeasurable
  rw [← mp.map_eq] at h ⊢
  exact (integral_map mp.measurable.aemeasurable h).symm

/-- Transfer a bounded Brownian test score on the comparison event.
A second exceptional set on the walk can, for instance, be an early hole
hit estimated with the dyadic comparisons. Each exceptional unit of mass
costs at most four in the mean. -/
theorem transferScore {P : Measure Ξ} {ν : Measure Ω} [IsProbabilityMeasure ν]
    {π : Measure (Ω × Ξ)} [IsProbabilityMeasure π]
    (walk : MeasurePreserving Prod.fst π ν) (brownian : MeasurePreserving Prod.snd π P)
    (Z : Ω → ℝ) (V : Ξ → ℝ) (iV : Integrable V P) (sizeZ : ∀ v, |Z v| ≤ 2)
    (sizeV : ∀ b, |V b| ≤ 2) (E D : Set Ω) (support : ∀ᵐ v ∂ν, v ∈ E)
    (F : Set (Ω × Ξ)) (measF : MeasurableSet F) (ε : ℝ) (failure : π.real F ≤ ε)
    (good : ∀ p ∉ F, p.1 ∈ E → p.1 ∉ D → V p.2 ≤ Z p.1) :
    (∫ b, V b ∂P) - 4*(ε + ν.real D) ≤ ∫ v, Z v ∂ν := by
  classical
  let bad := F ∪ Prod.fst ⁻¹' D
  have md : MeasurableSet D := (Set.to_countable _).measurableSet
  have mb : MeasurableSet bad := measF.union (walk.measurable md)
  have pre : π.real (Prod.fst ⁻¹' D) = ν.real D := by
    change (π (Prod.fst ⁻¹' D)).toReal = (ν D).toReal
    rw [← walk.map_eq, Measure.map_apply walk.measurable md]
  have prob : π.real bad ≤ ε + ν.real D :=
    (measureReal_union_le _ _).trans (add_le_add failure pre.le)
  have iz : Integrable Z ν := Integrable.of_finite
  have iz' := (walk.integrable_comp iz.aestronglyMeasurable).mpr iz
  have iv' := (brownian.integrable_comp iV.aestronglyMeasurable).mpr iV
  have ib := (integrable_const (μ := π) (4:ℝ)).indicator mb
  have le : (fun p : Ω × Ξ => V p.2) ≤ᵐ[π]
      fun p => Z p.1 + bad.indicator (fun _ => (4:ℝ)) p := by
    filter_upwards [walk.quasiMeasurePreserving.ae support] with p hp
    by_cases h : p ∈ bad
    · rw [indicator_of_mem h]
      linarith only [(abs_le.mp (sizeV p.2)).2, (abs_le.mp (sizeZ p.1)).1]
    · rw [indicator_of_not_mem h, add_zero]
      exact good p (fun hf => h (Or.inl hf)) hp (fun hd => h (Or.inr hd))
  have h := integral_mono_ae iv' (iz'.add ib) le
  change (∫ p, V p.2 ∂π) ≤ ∫ p, Z p.1 + bad.indicator (fun _ => (4:ℝ)) p ∂π at h
  have zi : Integrable (fun p : Ω × Ξ => Z p.1) π := iz'
  rw [integral_add zi ib, marginalIntegral walk Z iz, marginalIntegral brownian V iV,
    integral_indicator_const _ mb, smul_eq_mul] at h
  linarith

end Transfer

/-- The tube test uses the indicator of a Brownian event, whose mean is
exactly its reference probability. -/
theorem tubeScore {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (S : Set Ξ) (ms : MeasurableSet S) :
    Integrable (S.indicator (fun _ => (1:ℝ))) P ∧
    (∀ b, |S.indicator (fun _ => (1:ℝ)) b| ≤ 2) ∧
    (∫ b, S.indicator (fun _ => (1:ℝ)) b ∂P) = P.real S := by
  refine ⟨(integrable_const _).indicator ms, ?_, integral_indicator_one ms⟩
  intro b
  by_cases h : b ∈ S <;> simp [Set.indicator, h]

/-- The mean of the quadratic Taylor term in the manuscript. The trace and
directional variance inequalities follow from the stated spectral interval. -/
theorem quadraticLogGain (d : ℕ) (dim : 4 ≤ d) (m V distSq trace dir : ℝ)
    (mn : 0 ≤ m) (vp : 0 < V) (smoothed : distSq ≤ V)
    (lower : 0.9*(d:ℝ) ≤ trace) (upper : dir ≤ 1.1*distSq) :
    0.7*m/V ≤ m/2 * (trace/V - 2*dir/V^2) := by
  have four : (4:ℝ) ≤ d := by exact_mod_cast dim
  have tr : 3.6 ≤ trace := by linarith
  have dg : dir ≤ 1.1*V := by linarith
  have h : 1.4/V ≤ trace/V - 2*dir/V^2 := by
    rw [show (1.4:ℝ)/V = (1.4*V)/V^2 by field_simp; ring,
      show trace/V - 2*dir/V^2 = (trace*V-2*dir)/V^2 by field_simp; ring]
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right tr vp.le, dg])
      (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left h mn, show 0.7*m/V = m*(1.4/V)/2 by ring]

/-- Truncate the Taylor lower bound at -2 and use the terminal lower bound
on the Brownian exceptional set. -/
noncomputable def logBlockScore {Ξ : Type*} (good : Set Ξ) (P loss : Ξ → ℝ) (b : Ξ) : ℝ :=
  if b ∈ good then max (-2) (P b-loss b) else -2

theorem logBlockScore_le {Ξ : Type*} (good : Set Ξ) (P loss : Ξ → ℝ) (b : Ξ) (Z : ℝ)
    (lower : -2 ≤ Z) (taylor : b ∈ good → P b-loss b ≤ Z) : logBlockScore good P loss b ≤ Z := by
  classical
  by_cases hb : b ∈ good
  · simpa [logBlockScore, hb] using max_le lower (taylor hb)
  · simpa [logBlockScore, hb] using lower

theorem logBlockScoreMean {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (good : Set Ξ) (mg : MeasurableSet good) (P L : Ξ → ℝ)
    (mP : Measurable P) (mL : Measurable L) (iP : Integrable P μ) (iL : Integrable L μ)
    (loss : ∀ b, 0 ≤ L b) (upper : ∀ b ∈ good, P b-L b ≤ 2) :
    Integrable (logBlockScore good P L) μ ∧ (∀ b, |logBlockScore good P L b| ≤ 2) ∧
      (∫ b, P b ∂μ) - (∫ b, L b ∂μ) - (∫ b in goodᶜ, |P b| ∂μ) - 2*μ.real goodᶜ ≤
      ∫ b, logBlockScore good P L b ∂μ := by
  classical
  let V := logBlockScore good P L
  have size (b) : |V b| ≤ 2 := by
    by_cases h : b ∈ good
    · change |logBlockScore good P L b| ≤ 2
      rw [logBlockScore, if_pos h, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (upper b h)⟩
    · simp [V, logBlockScore, h]
  have mV : Measurable V := Measurable.ite mg (measurable_const.max (mP.sub mL)) measurable_const
  have iV : Integrable V μ := Integrable.mono' (integrable_const 2) mV.aestronglyMeasurable
    (ae_of_all _ (fun b => by simpa only [Real.norm_eq_abs] using size b))
  refine ⟨iV,size,?_⟩
  have pt (b) : P b ≤ V b + L b + goodᶜ.indicator (fun y => |P y|) b +
      goodᶜ.indicator (fun _ => (2:ℝ)) b := by
    by_cases h : b ∈ good
    · simp only [V, logBlockScore, if_pos h, indicator_of_not_mem (show b ∉ goodᶜ from fun hn => hn h),
        add_zero]
      linarith only [le_max_right (-2:ℝ) (P b-L b)]
    · simp only [V, logBlockScore, if_neg h, indicator_of_mem (show b ∈ goodᶜ from h)]
      linarith only [le_abs_self (P b), loss b]
  have mag := iP.abs.indicator mg.compl
  have ci := (integrable_const (μ := μ) (2:ℝ)).indicator mg.compl
  have h := integral_mono iP (((iV.add iL).add mag).add ci) pt
  simp only [Pi.add_apply] at h
  have vl : Integrable (fun b => V b+L b) μ := iV.add iL
  have vlm : Integrable (fun b => V b+L b+goodᶜ.indicator (fun y => |P y|) b) μ := vl.add mag
  rw [integral_add vlm ci, integral_add vl mag,
    integral_add iV iL, integral_indicator mg.compl, integral_indicator_const _ mg.compl,
    smul_eq_mul] at h
  linarith only [h]

/-- A second moment controls the linear Taylor error on an exceptional
Brownian event, with a free positive scale for the Cauchy--Schwarz bound. -/
theorem exceptionalFirstMoment {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (S : Set Ξ) (ms : MeasurableSet S) (P : Ξ → ℝ) (iP : Integrable P μ)
    (iP2 : Integrable (fun b => (P b)^2) μ) (k : ℝ) (kp : 0 < k) :
    (∫ b in S, |P b| ∂μ) ≤ ((∫ b, (P b)^2 ∂μ) + k^2*μ.real S)/(2*k) := by
  classical
  have pair (b) : (2*k)*S.indicator (fun y => |P y|) b ≤ (P b)^2 + S.indicator (fun _ => k^2) b := by
    by_cases h : b ∈ S
    · simp only [indicator_of_mem h]
      nlinarith only [sq_nonneg (|P b|-k), sq_abs (P b)]
    · simp only [indicator_of_not_mem h, mul_zero, add_zero]
      exact sq_nonneg _
  have left := (iP.abs.indicator ms).const_mul (2*k)
  have right := (integrable_const (μ := μ) (k^2)).indicator ms
  have h := integral_mono left (iP2.add right) pair
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_indicator ms, integral_add iP2 right,
    integral_indicator_const _ ms, smul_eq_mul] at h
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [h]

section Records

variable {d : ℕ} {Ω H Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- A bounded reference score for a single live comparison window. -/
def HasScoreProxy (B : OccupationBrownian d Ξ) (ν : Measure Ω) (E : Set Ω)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (region : Set (EuclideanSpace ℝ (Fin d)))
    (s m : ℕ) (Z : Ω → ℝ) (κ : ℝ) : Prop :=
  ∃ (V : Ξ → ℝ) (D : Set Ω), Integrable V B.law ∧ (∀ b, |V b| ≤ 2) ∧
    κ + 4*((m:ℝ)^(-6:ℝ) + ν.real D) ≤ ∫ b, V b ∂B.law ∧
    ∀ v ∈ E, v ∉ D → ∀ b, tracksUntil B Y T region s m v b → V b ≤ Z v

/-- Use the Brownian tube event for the excursion-success indicator. -/
theorem scoreProxyOfTube (B : OccupationBrownian d Ξ) (ν : Measure Ω) (E D : Set Ω)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (region : Set (EuclideanSpace ℝ (Fin d)))
    (s m : ℕ) (Z : Ω → ℝ) (κ : ℝ) (tube : Set Ξ) (mt : MeasurableSet tube)
    (mass : κ+4*((m:ℝ)^(-6:ℝ)+ν.real D) ≤ B.law.real tube)
    (nonneg : ∀ v ∈ E, 0 ≤ Z v)
    (success : ∀ v ∈ E, v ∉ D → ∀ b ∈ tube, tracksUntil B Y T region s m v b → 1 ≤ Z v) :
    HasScoreProxy B ν E Y T region s m Z κ := by
  letI := B.probability
  obtain ⟨iv,size,mean⟩ := tubeScore B.law tube mt
  refine ⟨tube.indicator (fun _ => (1:ℝ)),D,iv,size,mass.trans_eq mean.symm,?_⟩
  intro v hv hd b track
  by_cases hb : b ∈ tube
  · simpa only [indicator_of_mem hb] using success v hv hd b hb track
  · simpa only [indicator_of_not_mem hb] using nonneg v hv

/-- Use a second-moment Taylor estimate and its remainder for the log-radius
block. The two exceptional probabilities refer to their respective marginals. -/
theorem scoreProxyOfTaylor (B : OccupationBrownian d Ξ) (ν : Measure Ω) (E D : Set Ω)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (region : Set (EuclideanSpace ℝ (Fin d)))
    (s m : ℕ) (Z : Ω → ℝ) (κ : ℝ) (good : Set Ξ) (mg : MeasurableSet good)
    (P L : Ξ → ℝ) (mp : Measurable P) (ml : Measurable L) (ip : Integrable P B.law)
    (il : Integrable L B.law) (ip2 : Integrable (fun b => (P b)^2) B.law)
    (loss : ∀ b, 0 ≤ L b) (upper : ∀ b ∈ good, P b-L b ≤ 2) (k : ℝ) (kp : 0 < k)
    (margin : κ+4*((m:ℝ)^(-6:ℝ)+ν.real D) ≤
      (∫ b, P b ∂B.law)-(∫ b, L b ∂B.law)-
      ((∫ b, (P b)^2 ∂B.law)+k^2*B.law.real goodᶜ)/(2*k)-2*B.law.real goodᶜ)
    (lower : ∀ v ∈ E, -2 ≤ Z v)
    (taylor : ∀ v ∈ E, v ∉ D → ∀ b ∈ good, tracksUntil B Y T region s m v b → P b-L b ≤ Z v) :
    HasScoreProxy B ν E Y T region s m Z κ := by
  letI := B.probability
  obtain ⟨iv,size,mean⟩ := logBlockScoreMean B.law good mg P L mp ml ip il loss upper
  have cost := exceptionalFirstMoment B.law goodᶜ mg.compl P ip ip2 k kp
  refine ⟨logBlockScore good P L,D,iv,size,?_,?_⟩
  · linarith only [margin,mean,cost]
  · intro v hv hd b track
    exact logBlockScore_le good P L b (Z v) (lower v hv) (fun hb => taylor v hv hd b hb track)

/-- Inputs for one excursion-success test or one log-radius increment.
At a padded start the score already exceeds κ. At a live start the test
uses the Brownian marginal, a bounded proxy (e.g. the clipped Taylor
polynomial), and a pathwise inequality on paths tracked through the stop. -/
structure OccupationTrials (μ : Measure Ω) (history : ℕ → Ω → H) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (T : Ω → ℕ) (region : Set (EuclideanSpace ℝ (Fin d))) (r R : ℕ) (B : OccupationBrownian d Ξ) (κ : ℝ) where
  start : ℕ → Ω → ℕ
  stopping : ∀ j, occupationStop history (start j)
  score : ℕ → Ω → ℝ
  size : ∀ j w, |score j w| ≤ 2
  known : ∀ j w v, observedAt history (start j) w = observedAt history (start j) v →
    (∑ i ∈ Finset.range j, score i w) = ∑ i ∈ Finset.range j, score i v
  localTest : ∀ j w, let s := start j w
    let E := observedAt history (start j) ⁻¹' {observedAt history (start j) w}
    let ν := cond μ E
    μ E ≠ 0 →
      (∀ v ∈ E, κ ≤ score j v) ∨
      (s < T w ∧ Y w s ∈ region ∧ ∃ m, r^2 ≤ m ∧ m ≤ 4*R^2 ∧
        HasScoreProxy B ν E Y T region s m (score j) κ)

variable [Fintype Ω] [MeasurableSingletonClass Ω]

theorem OccupationTrials.tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {hist : ℕ → Ω → H} {Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)} {T : Ω → ℕ} {region : Set (EuclideanSpace ℝ (Fin d))}
    {r R : ℕ} {B : OccupationBrownian d Ξ} {κ : ℝ}
    (trials : OccupationTrials μ hist Y T region r R B κ)
    (cmp : StoppedOccupationComparison μ hist Y T region r R B) (n : ℕ) (b lam : ℝ)
    (lp : 0 < lam) (ls : 2*lam ≤ 1) (margin : 8*lam ≤ κ) :
    μ.real {w | (∑ j ∈ Finset.range n, trials.score j w) ≤ b} ≤
      Real.exp (lam*b - (lam*κ/2)*n) := by
  apply trialSumTail μ (fun j => observedAt hist (trials.start j)) trials.score n b κ lam lp ls margin
    (fun j _ => trials.size j) (fun j _ => trials.known j)
  intro j _ w E pos
  let ν := cond μ E
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure pos
  have support : ∀ᵐ v ∂ν, v ∈ E := ae_cond_mem (Set.to_countable _).measurableSet
  rcases trials.localTest j w pos with padded | ⟨live,inside,m,lo,hi,V,D,iv,sv,mean,test⟩
  · have h := integral_mono_ae (μ := ν) (integrable_const κ) Integrable.of_finite
        (support.mono (fun v hv => padded v hv))
    simpa using h
  · obtain ⟨π,prob,walk,bm,F,mF,failure,tracked⟩ :=
      cmp _ (trials.stopping j) w live inside pos m lo hi
    letI := prob
    have h := transferScore walk bm (trials.score j) V iv (trials.size j) sv E D support F mF _
      failure (fun p hp hv hd => test p.1 hv hd p.2 (tracked p hp))
    linarith only [mean,h]

end Records

#print axioms tracksViaFresh
#print axioms occupationComparisonScales
#print axioms logBlockScoreMean
#print axioms quadraticLogGain
#print axioms exceptionalFirstMoment
#print axioms scoreProxyOfTube
#print axioms scoreProxyOfTaylor
#print axioms transferScore
#print axioms OccupationTrials.tail

end ORRW.Theorem11.Occupation
