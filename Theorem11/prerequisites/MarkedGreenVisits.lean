import CellVisits
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical Topology

namespace ORRW.Theorem11.Occupation

/-- One-step compensation on either clock. The probability of an actual
move along a label is its conductance divided by the clock denominator. A
hold contributes zero to the potential difference. -/
theorem potentialCompensator {L : Type*} (labels : Finset L)
    (prob rate change : L → ℝ) (clock hit : ℝ) (clockPos : 0 < clock)
    (positive : ∀ l ∈ labels, 0 < rate l)
    (law : ∀ l ∈ labels, prob l = rate l / clock)
    (laplacian : (∑ l ∈ labels, change l) = -hit) :
    (∑ l ∈ labels, prob l * (change l / rate l)) + hit/clock = 0 := by
  have eq : (∑ l ∈ labels, prob l * (change l / rate l)) =
      ∑ l ∈ labels, change l / clock := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [law l hl]
    field_simp [clockPos.ne', (positive l hl).ne']
    ring
  rw [eq, ← Finset.sum_div, laplacian]
  ring

theorem correctionSize (c z : ℝ) (lo : 1/2 ≤ c) (hi : c ≤ 1) :
    |(c⁻¹-1)*z| ≤ |z| := by
  have cp : 0 < c := by linarith
  have invHi : c⁻¹ ≤ 2 := by rw [← one_div]; exact (div_le_iff₀ cp).mpr (by linarith)
  have invLo : 1 ≤ c⁻¹ := by rw [← one_div]; exact (le_div_iff₀ cp).mpr (by linarith)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr invLo)]
  exact (mul_le_mul_of_nonneg_right (by linarith : c⁻¹-1 ≤ 1) (abs_nonneg z)).trans_eq (one_mul _)

/-- Charging each nonzero correction to a distinct edge gives the pathwise
energy bound from the Dirichlet energy of the Green potential. -/
theorem firstCrossingEnergy {Edge : Type*} (n : ℕ) (first : Finset ℕ) (edge : ℕ → Edge)
    (correction : ℕ → ℝ) (gradient : Edge → ℝ) (E : ℝ)
    (inside : first ⊆ Finset.range n) (distinct : Set.InjOn edge (first : Set ℕ))
    (off : ∀ j ∈ Finset.range n, j ∉ first → correction j = 0)
    (on : ∀ j ∈ first, |correction j| ≤ |gradient (edge j)|)
    (energy : ∀ S : Finset Edge, (∑ e ∈ S, (gradient e)^2) ≤ E) :
    (∑ j ∈ Finset.range n, (correction j)^2) ≤ E := by
  classical
  calc
    _ = ∑ j ∈ first, (correction j)^2 :=
      (Finset.sum_subset inside (fun j hj no => by simp [off j hj no])).symm
    _ ≤ ∑ j ∈ first, (gradient (edge j))^2 := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (on j hj) 2
    _ = ∑ e ∈ first.image edge, (gradient e)^2 :=
      (Finset.sum_image (f := fun e => (gradient e)^2) (fun _ ha _ hb eq => distinct ha hb eq)).symm
    _ ≤ E := energy _

/-- The Green-potential data on a finite marked continuation. The per-step
identity is the zero mean of the compensated potential difference. Squared
corrections are charged to distinct first crossings in the walk application. -/
structure PotentialWindow {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (hit : ℕ → Set Ω) (n : ℕ) (M B E : ℝ) where
  value : ℕ → Ω → ℝ
  correction : ℕ → Ω → ℝ
  clock : ℕ → Ω → ℝ
  clockBounds : ∀ j < n, ∀ w, 0 < clock j w ∧ clock j w ≤ M
  endpoints : ∀ w, value 0 w - value n w ≤ 2*B
  energy : ∀ w, (∑ j ∈ Finset.range n, (correction j w)^2) ≤ E
  compensated : ∀ j < n, (∫ w, value (j+1) w - value j w + correction j w +
    (hit j).indicator (fun _ => (1:ℝ)) w / clock j w ∂Q) = 0

theorem PotentialWindow.green {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {hit : ℕ → Set Ω} {n : ℕ} {M B E : ℝ}
    (data : PotentialWindow Q hit n M B E) (M0 : 0 ≤ M) (_E0 : 0 ≤ E) :
    (∑ j ∈ Finset.range n, Q.real (hit j)) ≤ M*(2*B+Real.sqrt (n*E)) := by
  classical
  let I := fun j => (hit j).indicator (fun _ => (1:ℝ))
  let visits := fun w => ∑ j ∈ Finset.range n, I j w
  let comp := fun j w => data.value (j+1) w - data.value j w + data.correction j w + I j w / data.clock j w
  have tel (l w) : (∑ j ∈ Finset.range l, (data.value (j+1) w - data.value j w)) =
      data.value l w - data.value 0 w := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ, ih]; ring
  have pt (w) : visits w ≤ M*((∑ j ∈ Finset.range n, comp j w) + (2*B+Real.sqrt (n*E))) := by
    have each (j) (hj : j ∈ Finset.range n) : I j w ≤ M*(I j w/data.clock j w) := by
      obtain ⟨cp,le⟩ := data.clockBounds j (Finset.mem_range.mp hj) w
      by_cases h : w ∈ hit j
      · simp only [I, indicator_of_mem h, mul_one_div]
        exact (one_le_div cp).mpr le
      · simp [I, h]
    have sum := Finset.sum_le_sum each
    rw [← Finset.mul_sum] at sum
    have cs : (∑ j ∈ Finset.range n, data.correction j w)^2 ≤
        n*(∑ j ∈ Finset.range n, (data.correction j w)^2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) (fun j => data.correction j w)
    have sq := cs.trans (mul_le_mul_of_nonneg_left (data.energy w) (Nat.cast_nonneg n))
    have corr : -(∑ j ∈ Finset.range n, data.correction j w) ≤ Real.sqrt (n*E) := by
      have h := Real.sqrt_le_sqrt sq
      rw [Real.sqrt_sq_eq_abs] at h
      exact (neg_le_abs _).trans h
    have account : (∑ j ∈ Finset.range n, comp j w) =
        (data.value n w-data.value 0 w) + (∑ j ∈ Finset.range n, data.correction j w) +
        ∑ j ∈ Finset.range n, I j w/data.clock j w := by
      simp only [comp, Finset.sum_add_distrib, tel]
    exact sum.trans (mul_le_mul_of_nonneg_left (by linarith only [corr, account, data.endpoints w]) M0)
  have total := integral_mono (μ := Q) Integrable.of_finite Integrable.of_finite pt
  have zero : (∫ w, ∑ j ∈ Finset.range n, comp j w ∂Q) = 0 := by
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    exact Finset.sum_eq_zero (fun j hj => data.compensated j (Finset.mem_range.mp hj))
  have count : (∫ w, visits w ∂Q) = ∑ j ∈ Finset.range n, Q.real (hit j) := by
    change (∫ w, ∑ j ∈ Finset.range n, I j w ∂Q) = _
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    exact Finset.sum_congr rfl (fun j _ => integral_indicator_one (Set.to_countable _).measurableSet)
  rw [count, integral_const_mul, integral_add Integrable.of_finite (integrable_const _), zero] at total
  simpa using total

/-- The on-history inputs can grow like sqrt(h) for the arbitrary-mark
argument. No uniform comparison of the marked law to a fresh law is needed. -/
theorem historyGreenOfPotential {Ω H X : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : ℕ → Ω → H)
    (Y : Ω → ℕ → X) (h : ℕ) (h1 : 1 ≤ h) (M B E : ℝ) (M0 : 0 ≤ M) (B0 : 0 ≤ B) (E0 : 0 ≤ E)
    (windows : ∀ s < h+1, ∀ w, let S := hist s ⁻¹' {hist s w}; μ S ≠ 0 →
      Nonempty (PotentialWindow (cond μ S) (fun t => if s<t then {v | Y v t = Y w s} else ∅)
        (h+1) M B E)) :
    HistoryGreen μ hist Y (h+1) (M*(2*B+2*Real.sqrt E)*(h:ℝ)^(0.5:ℝ)) := by
  intro s hs w S pos
  let Q := cond μ S
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure pos
  obtain ⟨data⟩ := windows s hs w pos
  have g := data.green M0 E0
  have first : (∑ t ∈ Finset.range (h+1), if s<t then Q.real {v | Y v t = Y w s} else 0) ≤
      M*(2*B+Real.sqrt (((h+1:ℕ):ℝ)*E)) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) g
    intro t _
    by_cases ht : s<t <;> simp [ht, Q, S]
  have one : (1:ℝ) ≤ h := by exact_mod_cast h1
  have hsqrt : 1 ≤ Real.sqrt h := by simpa using Real.sqrt_le_sqrt one
  have s2 : Real.sqrt ((h:ℝ)+1) ≤ 2*Real.sqrt h := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg h), one]
  have enlarged := mul_le_mul_of_nonneg_right s2 (Real.sqrt_nonneg E)
  rw [Nat.cast_add, Nat.cast_one, Real.sqrt_mul (by positivity)] at first
  rw [show (0.5:ℝ)=1/2 by norm_num, ← Real.sqrt_eq_rpow]
  refine first.trans ?_
  rw [mul_assoc M]
  apply mul_le_mul_of_nonneg_left _ M0
  nlinarith only [enlarged, mul_le_mul_of_nonneg_left hsqrt B0]

universe uWord uHistory uCell

/-- The finite-horizon maximum theorem with history Green constant K sqrt(h).
The remaining exponent 0.6-0.5 is positive. -/
theorem lemma34OfSqrtGreen (K A : ℝ) (K0 : 0 ≤ K) :
    ∀ᶠ h : ℕ in atTop, ∀ {Ω : Type uWord} {H : Type uHistory} {X : Type uCell}
      [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (hist : ℕ → Ω → H) (Y : Ω → ℕ → X),
      (∀ s w v, hist s w = hist s v → ∀ j ≤ s, Y w j = Y v j) →
      HistoryGreen μ hist Y (h+1) (K*(h:ℝ)^(0.5:ℝ)) →
      μ.real {w | ∃ x, (h:ℝ)^(0.6:ℝ) < (cellVisits (Y w) x (h+1) : ℝ)} ≤ (h:ℝ)^(-A) := by
  let c := (2*(K+1))⁻¹
  have cp : 0 < c := by dsimp [c]; positivity
  have c1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ 2*(K+1))
  have ck : c*K ≤ 1/2 := by
    dsimp [c]
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have decay : Tendsto (fun x : ℝ => x^(A+1) * Real.exp (-(c/2)*x^(0.1:ℝ))) atTop (𝓝 0) := by
    apply ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((A+1)/0.1) (c/2) (by positivity)).comp
      (tendsto_rpow_atTop (by norm_num : 0 < (0.1:ℝ)))).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hx, show (0.1:ℝ)*((A+1)/0.1)=A+1 by ring]
  have dec := (decay.const_mul 5).comp tendsto_natCast_atTop_atTop
  filter_upwards [dec.eventually (gt_mem_nhds (by norm_num : 5*(0:ℝ) < 1)), eventually_ge_atTop 1] with h ht h1
  intro Ω H X _ _ _ μ _ hist Y seen green
  have one : (1:ℝ) ≤ h := by exact_mod_cast h1
  have hp : 0 < (h:ℝ) := lt_of_lt_of_le zero_lt_one one
  let s := (h:ℝ)^(0.5:ℝ)
  have sp : 0 < s := Real.rpow_pos_of_pos hp _
  have s1 : 1 ≤ s := Real.one_le_rpow one (by norm_num)
  let θ := c/s
  have tp : 0 < θ := div_pos cp sp
  have t1 : θ ≤ 1 := (div_le_one sp).mpr (c1.trans s1)
  have small : θ*(K*s) ≤ 1/2 := by
    rw [show θ*(K*s)=c*K by dsimp [θ]; field_simp; ring]
    exact ck
  have logBound : θ/2 ≤ Real.log (1+θ) := by
    have b := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1+θ))
    rw [Real.log_inv] at b
    have id : (1+θ)⁻¹ + θ/(1+θ) = 1 := by field_simp
    have low : θ/2 ≤ θ/(1+θ) := by
      apply (le_div_iff₀ (by linarith)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left t1 tp.le]
    linarith
  have id : (h:ℝ)^(0.6:ℝ) = s*(h:ℝ)^(0.1:ℝ) := by
    dsimp [s]
    rw [← Real.rpow_add hp]
    norm_num
  have ex : Real.exp (-Real.log (1+θ)*(h:ℝ)^(0.6:ℝ)) ≤ Real.exp (-(c/2)*(h:ℝ)^(0.1:ℝ)) := by
    apply Real.exp_le_exp.mpr
    have z := mul_le_mul_of_nonneg_right logBound (Real.rpow_nonneg hp.le (0.6:ℝ))
    have eq : θ/2*(h:ℝ)^(0.6:ℝ) = c/2*(h:ℝ)^(0.1:ℝ) := by rw [id]; dsimp [θ]; field_simp; ring
    linarith only [z,eq]
  have pref : 1+2*θ*((h+1:ℕ):ℝ) ≤ 5*h := by
    push_cast
    nlinarith only [one, t1, mul_le_mul_of_nonneg_right t1 hp.le]
  have env := mul_le_mul pref ex (Real.exp_pos _).le (by positivity)
  refine (maximumVisitsOfGreen μ hist Y (h+1) (K*s) θ _ tp small seen green).trans (env.trans ?_)
  rw [Real.rpow_neg hp.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
  change 5*((h:ℝ)^(A+1)*Real.exp (-(c/2)*(h:ℝ)^(0.1:ℝ))) < 1 at ht
  rw [Real.rpow_add_one hp.ne'] at ht
  linarith only [ht]

/-- Maximum visits after an arbitrary marked start given the finite-energy
Green potential and its compensated increments on every observed history. -/
theorem lemma34FromPotential (M B E A : ℝ) (M0 : 0 ≤ M) (B0 : 0 ≤ B) (E0 : 0 ≤ E) :
    ∀ᶠ h : ℕ in atTop, ∀ {Ω : Type uWord} {H : Type uHistory} {X : Type uCell}
      [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (hist : ℕ → Ω → H) (Y : Ω → ℕ → X),
      (∀ s w v, hist s w = hist s v → ∀ j ≤ s, Y w j = Y v j) →
      (∀ s < h+1, ∀ w, let S := hist s ⁻¹' {hist s w}; μ S ≠ 0 →
        Nonempty (PotentialWindow (cond μ S) (fun t => if s<t then {v | Y v t = Y w s} else ∅)
          (h+1) M B E)) →
      μ.real {w | ∃ x, (h:ℝ)^(0.6:ℝ) < (cellVisits (Y w) x (h+1) : ℝ)} ≤ (h:ℝ)^(-A) := by
  filter_upwards [lemma34OfSqrtGreen (M*(2*B+2*Real.sqrt E)) A (by positivity),
    eventually_ge_atTop 1] with h tail h1
  intro Ω H X _ _ _ μ _ hist Y seen windows
  exact tail μ hist Y seen (historyGreenOfPotential μ hist Y h h1 M B E M0 B0 E0 windows)

#print axioms potentialCompensator
#print axioms lemma34FromPotential
#print axioms firstCrossingEnergy
#print axioms PotentialWindow.green
#print axioms historyGreenOfPotential
#print axioms lemma34OfSqrtGreen

end ORRW.Theorem11.Occupation
