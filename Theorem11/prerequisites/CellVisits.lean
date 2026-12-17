import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Mathlib.Probability.ConditionalProbability

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical Topology

namespace ORRW.Theorem11.Occupation

section History

variable {Ω H : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Multiply a conditional expectation bound by any nonnegative quantity known
at that history. Histories of zero mass contribute zero. -/
theorem history_mul_le (history : Ω → H) (W U : Ω → ℝ) (q : ℝ)
    (nonneg : ∀ w, 0 ≤ W w)
    (known : ∀ w v, history w = history v → W w = W v)
    (bound : ∀ w, let E := history ⁻¹' {history w}; μ E ≠ 0 →
      (∫ v, U v ∂(cond μ E)) ≤ q) :
    (∫ w, W w * U w ∂μ) ≤ q * ∫ w, W w ∂μ := by
  classical
  let S := Finset.univ.image history
  let E := fun a => history ⁻¹' {a}
  have ms (a) : MeasurableSet (E a) := (Set.to_countable _).measurableSet
  have split (f : Ω → ℝ) :
      (∑ a ∈ S, ∫ w in E a, f w ∂μ) = ∫ w, f w ∂μ := by
    simp_rw [← integral_indicator (ms _)]
    rw [← integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    apply integral_congr_ae
    filter_upwards with w
    have mem : history w ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [E, Set.indicator, mem]
  rw [← split (fun w => W w * U w), ← split W, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp ha
  by_cases zero : μ (E a) = 0
  · simp [Measure.restrict_eq_zero.mpr zero]
  have mass : 0 < μ.real (E a) := ENNReal.toReal_pos zero (measure_ne_top _ _)
  have source := bound w
  rw [hw] at source
  have hc := source zero
  change (∫ v, U v ∂(cond μ (E a))) ≤ q at hc
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hc
  have hi : (∫ v in E a, U v ∂μ) ≤ q * μ.real (E a) := by
    apply (div_le_iff₀ mass).mp
    simpa [div_eq_inv_mul, Measure.real] using hc
  have same : ∀ᵐ v ∂(μ.restrict (E a)), W v = W w := by
    filter_upwards [ae_restrict_mem (ms a)] with v hv
    exact known v w ((show history v = a from hv).trans hw.symm)
  calc
    _ = ∫ v in E a, W w * U v ∂μ := integral_congr_ae
      (same.mono (fun v hv => by rw [hv]))
    _ = W w * ∫ v in E a, U v ∂μ := integral_const_mul _ _
    _ ≤ W w * (q * μ.real (E a)) := mul_le_mul_of_nonneg_left hi (nonneg w)
    _ = q * ∫ v in E a, W v ∂μ := by
      rw [integral_congr_ae same, setIntegral_const, smul_eq_mul]
      ring

end History

/-- Number of visits in [0,n). Calling this with h+1 includes both endpoints. -/
noncomputable def cellVisits {X : Type*} (Y : ℕ → X) (x : X) : ℕ → ℕ
  | 0 => 0
  | n+1 => cellVisits Y x n + if Y n = x then 1 else 0

private noncomputable def visitWeight {X : Type*} (Y : ℕ → X) (θ : ℝ) (t : ℕ) : ℝ :=
  (1+θ) ^ cellVisits Y (Y t) t

private theorem visitWeight_sum {X : Type*} (Y : ℕ → X) (x : X) (θ : ℝ) (n : ℕ) :
    (1+θ) ^ cellVisits Y x n =
      1 + θ * ∑ t ∈ Finset.range n, if Y t = x then visitWeight Y θ t else 0 := by
  classical
  induction n with
  | zero => simp [cellVisits]
  | succ n ih =>
    rw [cellVisits, Finset.sum_range_succ]
    by_cases hit : Y n = x
    · simp only [hit, if_true, pow_succ]
      have w : visitWeight Y θ n = (1+θ)^cellVisits Y x n := by simp [visitWeight, hit]
      rw [w, ih]
      ring
    · simp [hit, ih]

private noncomputable def laterHit {X : Type*} (Y : ℕ → X) (s t : ℕ) : ℝ :=
  if s < t ∧ Y s = Y t then 1 else 0

/-- After any observed prefix, the expected number of strictly later returns
to its current cell through the finite horizon is at most G. The initial law
may itself be the law after a stopping start. -/
def HistoryGreen {Ω H X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (history : ℕ → Ω → H) (Y : Ω → ℕ → X) (n : ℕ) (G : ℝ) : Prop :=
  ∀ s < n, ∀ w, let E := history s ⁻¹' {history s w}; μ E ≠ 0 →
    (∑ t ∈ Finset.range n, if s < t then
      (cond μ E).real {v | Y v t = Y w s} else 0) ≤ G

private theorem totalVisitWeight {X : Type*} (Y : ℕ → X) (θ : ℝ) (n : ℕ) :
    (∑ t ∈ Finset.range n, visitWeight Y θ t) =
      n + θ * ∑ s ∈ Finset.range n, visitWeight Y θ s *
        ∑ t ∈ Finset.range n, laterHit Y s t := by
  classical
  have atTick (t) (ht : t ∈ Finset.range n) :
      visitWeight Y θ t = 1 + θ * ∑ s ∈ Finset.range n, visitWeight Y θ s * laterHit Y s t := by
    rw [visitWeight, visitWeight_sum]
    congr 2
    have small : (Finset.range n).filter (· < t) = Finset.range t := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      have := Finset.mem_range.mp ht
      omega
    rw [← small, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s < t <;> by_cases e : Y s = Y t <;> simp [laterHit, h, e]
  calc
    _ = ∑ t ∈ Finset.range n, (1 + θ * ∑ s ∈ Finset.range n, visitWeight Y θ s * laterHit Y s t) :=
      Finset.sum_congr rfl atTick
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      simp [Finset.mul_sum]

/-- A finite-horizon maximum estimate with no enumeration of the cells.
Weight a visit by (1+θ) to the power of its number of previous visits.
The conditional Green bound sums all future matches of each earlier visit. -/
theorem maximumVisitsOfGreen {Ω H X : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (history : ℕ → Ω → H) (Y : Ω → ℕ → X) (n : ℕ) (G θ u : ℝ)
    (θpos : 0 < θ) (small : θ * G ≤ 1/2)
    (seen : ∀ s w v, history s w = history s v → ∀ j ≤ s, Y w j = Y v j)
    (green : HistoryGreen μ history Y n G) :
    μ.real {w | ∃ x, u < (cellVisits (Y w) x n : ℝ)} ≤
      (1 + 2*θ*n) * Real.exp (-Real.log (1+θ)*u) := by
  classical
  let W := fun s w => visitWeight (Y w) θ s
  let S := fun w => ∑ s ∈ Finset.range n, W s w
  have W0 (s w) : 0 ≤ W s w := pow_nonneg (by linarith : 0 ≤ 1+θ) _
  have known (s w v) (eq : history s w = history s v) : W s w = W s v := by
    have xy := seen s w v eq
    have cnt (i) (hi : i ≤ s) : cellVisits (Y w) (Y w s) i = cellVisits (Y v) (Y v s) i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [cellVisits, cellVisits, ih (by omega), xy i (by omega), xy s le_rfl]
    exact congrArg ((1+θ)^·) (cnt s le_rfl)
  have step (s) (hs : s ∈ Finset.range n) :
      (∫ w, W s w * ∑ t ∈ Finset.range n, laterHit (Y w) s t ∂μ) ≤ G * ∫ w, W s w ∂μ := by
    apply history_mul_le μ (history s) _ _ _ (W0 s) (known s)
    intro w E pos
    let Q := cond μ E
    letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure pos
    have inside : ∀ᵐ v ∂Q, history s v = history s w :=
      ae_cond_mem (Set.to_countable E).measurableSet
    change (∫ v, ∑ t ∈ Finset.range n, laterHit (Y v) s t ∂Q) ≤ G
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (green s (Finset.mem_range.mp hs) w pos)
    intro t _
    by_cases st : s < t
    · simp only [st, if_true]
      calc
        _ = ∫ v, ({z | Y z t = Y w s} : Set Ω).indicator (fun _ => (1:ℝ)) v ∂Q := by
          apply integral_congr_ae
          filter_upwards [inside] with v hv
          simp [laterHit, st, seen s v w hv s le_rfl, Set.indicator, eq_comm]
        _ = _ := integral_indicator_one (Set.to_countable _).measurableSet
    · simp [laterHit, st]
  have si : (∫ w, S w ∂μ) = ∑ s ∈ Finset.range n, ∫ w, W s w ∂μ :=
    integral_finset_sum _ (fun _ _ => Integrable.of_finite)
  have budget : (∫ w, S w ∂μ) ≤ n + θ * (G * ∫ w, S w ∂μ) := by
    calc
      _ = ∫ w, (n:ℝ) + θ * ∑ s ∈ Finset.range n, W s w * ∑ t ∈ Finset.range n, laterHit (Y w) s t ∂μ :=
        integral_congr_ae (ae_of_all μ (fun w => totalVisitWeight (Y w) θ n))
      _ = n + θ * ∑ s ∈ Finset.range n, ∫ w, W s w * ∑ t ∈ Finset.range n, laterHit (Y w) s t ∂μ := by
        rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
          integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
        simp
      _ ≤ _ := by
        have h := Finset.sum_le_sum step
        rw [← Finset.mul_sum, ← si] at h
        exact add_le_add_left (mul_le_mul_of_nonneg_left h θpos.le) _
  have S0 (w) : 0 ≤ S w := Finset.sum_nonneg (fun s _ => W0 s w)
  have cap : (∫ w, S w ∂μ) ≤ 2*n := by
    nlinarith only [budget, mul_le_mul_of_nonneg_right small (integral_nonneg (μ := μ) S0)]
  let bad := {w | ∃ x, u < (cellVisits (Y w) x n : ℝ)}
  let c := Real.log (1+θ)
  have cp : 0 < c := Real.log_pos (by linarith)
  have mark (w) : bad.indicator (fun _ => Real.exp (c*u)) w ≤ 1 + θ*S w := by
    by_cases hw : w ∈ bad
    · rw [indicator_of_mem hw]
      obtain ⟨x, hx⟩ := hw
      have inc := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le cp.le)
      have ei : Real.exp (c * (cellVisits (Y w) x n : ℝ)) = (1+θ)^cellVisits (Y w) x n := by
        rw [mul_comm c, Real.exp_nat_mul, Real.exp_log (by linarith : 0 < 1+θ)]
      rw [ei, visitWeight_sum] at inc
      refine inc.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) θpos.le) _)
      intro t _
      by_cases eq : Y w t = x <;> simp [eq, W, visitWeight, pow_nonneg (by linarith : 0 ≤ 1+θ)]
    · rw [indicator_of_not_mem hw]
      exact add_nonneg zero_le_one (mul_nonneg θpos.le (S0 w))
  have mk := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite mark
  rw [integral_indicator_const _ (Set.to_countable bad).measurableSet, smul_eq_mul,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul] at mk
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at mk
  have res : μ.real bad * Real.exp (c*u) ≤ 1+2*θ*n := by
    nlinarith only [mk, mul_le_mul_of_nonneg_left cap θpos.le]
  rw [show -Real.log (1+θ)*u = -(c*u) by dsimp [c]; ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr res

universe uWord uHistory uCell

/-- Lemma 3.4 under the history-uniform finite-horizon Green estimate.
The lower cutoff depends only on G and A. -/
theorem lemma34 (G A : ℝ) (G0 : 0 ≤ G) :
    ∀ᶠ h : ℕ in atTop, ∀ {Ω : Type uWord} {H : Type uHistory} {X : Type uCell}
      [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (history : ℕ → Ω → H) (Y : Ω → ℕ → X),
      (∀ s w v, history s w = history s v → ∀ j ≤ s, Y w j = Y v j) →
      HistoryGreen μ history Y (h+1) G →
      μ.real {w | ∃ x, (h:ℝ)^(0.6:ℝ) < (cellVisits (Y w) x (h+1) : ℝ)} ≤ (h:ℝ)^(-A) := by
  let θ := (2*(G+1))⁻¹
  have tp : 0 < θ := by dsimp [θ]; positivity
  have small : θ*G ≤ 1/2 := by
    dsimp [θ]
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  let c := Real.log (1+θ)
  have cp : 0 < c := Real.log_pos (by linarith)
  have decay : Tendsto (fun x : ℝ => x^(A+1) * Real.exp (-c*x^(0.6:ℝ))) atTop (𝓝 0) := by
    apply ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((A+1)/0.6) c cp).comp
      (tendsto_rpow_atTop (by norm_num : 0 < (0.6:ℝ)))).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hx, show (0.6:ℝ)*((A+1)/0.6)=A+1 by ring]
  have dec := (decay.const_mul (1+4*θ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [dec.eventually (gt_mem_nhds (by simp : (1+4*θ)*0 < 1)), eventually_ge_atTop 1] with h ht h1
  intro Ω H X _ _ _ μ inst history Y seen green
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have one : (1:ℝ) ≤ h := by exact_mod_cast h1
  change (1+4*θ)*((h:ℝ)^(A+1)*Real.exp (-c*(h:ℝ)^(0.6:ℝ))) < 1 at ht
  refine (maximumVisitsOfGreen μ history Y (h+1) G θ _ tp small seen green).trans ?_
  rw [Real.rpow_neg hp.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
  have fac : 1+2*θ*((h+1:ℕ):ℝ) ≤ (1+4*θ)*h := by
    push_cast
    nlinarith only [one, mul_le_mul_of_nonneg_left one tp.le]
  have m := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right fac (Real.exp_pos (-c*(h:ℝ)^(0.6:ℝ))).le)
    (Real.rpow_nonneg hp.le A)
  rw [Real.rpow_add_one hp.ne'] at ht
  change (1+2*θ*((h+1:ℕ):ℝ))*Real.exp (-c*(h:ℝ)^(0.6:ℝ))*(h:ℝ)^A ≤ 1
  linarith only [m, ht]

#print axioms maximumVisitsOfGreen
#print axioms lemma34

end ORRW.Theorem11.Occupation
