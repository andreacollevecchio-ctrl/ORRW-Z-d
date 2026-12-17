import CellVisits

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical

namespace ORRW.Theorem11.Occupation

section Trials

variable {Ω H : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A stopped trial with bounded score and positive conditional mean has a
strict exponential contraction. The constants are uniform over histories. -/
theorem drift_exp_le (Z : Ω → ℝ) (κ lam : ℝ) (lp : 0 < lam) (ls : 2*lam ≤ 1)
    (margin : 8*lam ≤ κ) (size : ∀ w, |Z w| ≤ 2) (drift : κ ≤ ∫ w, Z w ∂μ) :
    (∫ w, Real.exp (-lam*Z w) ∂μ) ≤ Real.exp (-(lam*κ/2)) := by
  have pt (w) : Real.exp (-lam*Z w) ≤ 1 + (-lam)*Z w + 4*lam^2 := by
    have small : |(-lam)*Z w| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos lp]
      exact (mul_le_mul_of_nonneg_left (size w) lp.le).trans (by linarith)
    have sq : ((-lam)*Z w)^2 ≤ 4*lam^2 := by
      have zw := sq_le_sq' (abs_le.mp (size w)).1 (abs_le.mp (size w)).2
      nlinarith only [mul_le_mul_of_nonneg_left zw (sq_nonneg lam)]
    linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le small)).2, sq]
  have h := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite pt
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul] at h
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
  nlinarith only [h, Real.add_one_le_exp (-(lam*κ/2)),
    mul_le_mul_of_nonneg_left drift lp.le, mul_le_mul_of_nonneg_left margin lp.le]

/-- Iterate on the observed histories. On an event where the first n scores
telescope to at most b, the resulting probability costs exp(lam b - lam κ n/2). -/
theorem trialSumTail (history : ℕ → Ω → H) (Z : ℕ → Ω → ℝ)
    (n : ℕ) (b κ lam : ℝ) (lp : 0 < lam) (ls : 2*lam ≤ 1) (margin : 8*lam ≤ κ)
    (size : ∀ j < n, ∀ w, |Z j w| ≤ 2)
    (known : ∀ j < n, ∀ w v, history j w = history j v →
      (∑ i ∈ Finset.range j, Z i w) = ∑ i ∈ Finset.range j, Z i v)
    (drift : ∀ j < n, ∀ w, let E := history j ⁻¹' {history j w}; μ E ≠ 0 →
      κ ≤ ∫ v, Z j v ∂(cond μ E)) :
    μ.real {w | (∑ j ∈ Finset.range n, Z j w) ≤ b} ≤
      Real.exp (lam*b - (lam*κ/2)*n) := by
  classical
  let S := fun j w => ∑ i ∈ Finset.range j, Z i w
  let c := lam*κ/2
  have mg (j) (hj : j ≤ n) :
      (∫ w, Real.exp (-lam*S j w) ∂μ) ≤ Real.exp (-c*(j:ℝ)) := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      have jn : j < n := by omega
      have step := history_mul_le μ (history j) (fun w => Real.exp (-lam*S j w))
        (fun w => Real.exp (-lam*Z j w)) (Real.exp (-c))
        (fun _ => (Real.exp_pos _).le)
        (fun w v h => congrArg (fun x : ℝ => Real.exp (-lam*x)) (known j jn w v h))
        (fun w pos => by
          letI := cond_isProbabilityMeasure pos
          exact drift_exp_le _ _ κ lam lp ls margin (size j jn) (drift j jn w pos))
      have eq (w) : Real.exp (-lam*S (j+1) w) = Real.exp (-lam*S j w)*Real.exp (-lam*Z j w) := by
        simp only [S, Finset.sum_range_succ, mul_add, Real.exp_add]
      simp_rw [eq]
      refine step.trans ((mul_le_mul_of_nonneg_left (ih jn.le) (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
  let A := {w | S n w ≤ b}
  have pointwise (w) : A.indicator (fun _ => Real.exp (-lam*b)) w ≤ Real.exp (-lam*S n w) := by
    by_cases h : w ∈ A
    · rw [indicator_of_mem h]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith))
    · rw [indicator_of_not_mem h]
      exact (Real.exp_pos _).le
  have tail := (integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite pointwise).trans (mg n le_rfl)
  rw [integral_indicator_const _ (Set.to_countable A).measurableSet, smul_eq_mul] at tail
  change μ.real A ≤ _
  calc
    _ ≤ Real.exp (-c*(n:ℝ)) / Real.exp (-lam*b) := (le_div_iff₀ (Real.exp_pos _)).mpr tail
    _ = _ := by rw [← Real.exp_sub]; congr 1; dsimp [c]; ring

end Trials

section Weights

variable {E : Type*} [PseudoMetricSpace E]

/-- The smoothing length b is D*r. -/
noncomputable def occupationKernel (b : ℝ) (x z : E) : ℝ := 1 / (b^2 + dist x z ^ 2)

noncomputable def weightedOccupation (Y : ℕ → E) (ticks : Finset ℕ) (b : ℝ) (z : E) : ℝ :=
  ∑ j ∈ ticks, occupationKernel b (Y j) z

/-- Lipschitz control of the smoothed radius sqrt(b²+dist²). -/
theorem radius_triangle (b : ℝ) (x y z : E) :
    Real.sqrt (b^2 + dist x z ^ 2) ≤ Real.sqrt (b^2 + dist y z ^ 2) + dist x y := by
  let u := Real.sqrt (b^2 + dist y z ^ 2)
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have us : u^2 = b^2 + dist y z ^ 2 := Real.sq_sqrt (by positivity)
  have dy : dist y z ≤ u := by nlinarith [sq_nonneg b, (show 0 ≤ dist y z from dist_nonneg)]
  have dx := dist_triangle x y z
  have sq := pow_le_pow_left₀ dist_nonneg dx 2
  apply (Real.sqrt_le_iff).2
  refine ⟨add_nonneg u0 dist_nonneg, ?_⟩
  change _ ≤ (u+dist x y)^2
  nlinarith only [sq, us, mul_le_mul_of_nonneg_right dy (show 0 ≤ dist x y from dist_nonneg)]

/-- The running part of a block counts at most 16 a / 9. Its endpoint
is accounted for by the next block or the separate terminal tick. -/
theorem blockCharge (b a : ℝ) (bp : 0 < b) (Y : ℕ → E) (x z : E) (ticks : Finset ℕ)
    (duration : (ticks.card : ℝ) ≤ a*(b^2+dist x z^2))
    (displacement : ∀ j ∈ ticks, dist x (Y j) ≤ Real.sqrt (b^2+dist x z^2)/4) :
    weightedOccupation Y ticks b z ≤ 16*a/9 := by
  let V := b^2+dist x z^2
  have vp : 0 < V := by dsimp [V]; positivity
  have single (j) (hj : j ∈ ticks) : occupationKernel b (Y j) z ≤ 16/(9*V) := by
    let U := b^2+dist (Y j) z^2
    have up : 0 < U := by dsimp [U]; positivity
    have tri := radius_triangle b x (Y j) z
    have step := displacement j hj
    change Real.sqrt V ≤ Real.sqrt U + dist x (Y j) at tri
    change dist x (Y j) ≤ Real.sqrt V/4 at step
    have h : 3*Real.sqrt V ≤ 4*Real.sqrt U := by linarith
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 3*Real.sqrt V) h 2
    change 1/U ≤ 16/(9*V)
    apply (div_le_div_iff₀ up (by positivity)).2
    nlinarith only [sq, Real.sq_sqrt vp.le, Real.sq_sqrt up.le]
  calc
    _ ≤ ∑ _j ∈ ticks, 16/(9*V) := Finset.sum_le_sum single
    _ = ticks.card * (16/(9*V)) := by simp
    _ ≤ (a*V) * (16/(9*V)) := mul_le_mul_of_nonneg_right duration (by positivity)
    _ = _ := by field_simp; ring

/-- Rounding a pole by at most one smoothing length costs a factor of three. -/
theorem roundOccupation (b : ℝ) (bp : 0 < b) (Y : ℕ → E) (ticks : Finset ℕ)
    {z p : E} (near : dist z p ≤ b) :
    weightedOccupation Y ticks b z ≤ 3*weightedOccupation Y ticks b p := by
  unfold weightedOccupation
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have tri := (dist_triangle (Y j) z p).trans (add_le_add_left near _)
  have sq := pow_le_pow_left₀ dist_nonneg tri 2
  unfold occupationKernel
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [sq, sq_nonneg (dist (Y j) z-b)]

/-- The pole at zero also counts the number of retained ticks. -/
theorem ticksOfOccupation (b M : ℝ) (bp : 0 < b) (Y : ℕ → E) (o : E) (ticks : Finset ℕ)
    (inside : ∀ j ∈ ticks, dist (Y j) o ≤ M) :
    (ticks.card : ℝ) ≤ (b^2+M^2)*weightedOccupation Y ticks b o := by
  unfold weightedOccupation
  rw [Finset.mul_sum]
  calc
    _ = ∑ _j ∈ ticks, (1:ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      unfold occupationKernel
      rw [mul_one_div]
      apply (le_div_iff₀ (by positivity)).2
      linarith only [pow_le_pow_left₀ dist_nonneg (inside j hj) 2]

/-- Finite block cover, allowing overlaps and holes. Only ticks in the
running parts and at most one final tick need to be charged. -/
theorem chargeCover (Y : ℕ → E) (z : E) (b a : ℝ) (bp : 0 < b)
    (ticks last : Finset ℕ) (n : ℕ) (parts : ℕ → Finset ℕ) (centre : ℕ → E)
    (cover : ticks ⊆ last ∪ (Finset.range n).biUnion parts) (lastSize : last.card ≤ 1)
    (duration : ∀ i < n, ((parts i).card : ℝ) ≤ a*(b^2+dist (centre i) z^2))
    (displacement : ∀ i < n, ∀ j ∈ parts i, dist (centre i) (Y j) ≤
      Real.sqrt (b^2+dist (centre i) z^2)/4) :
    weightedOccupation Y ticks b z ≤ b⁻¹^2 + n*(16*a/9) := by
  classical
  let f := fun j => occupationKernel b (Y j) z
  have nn (j) : 0 ≤ f j := by dsimp [f, occupationKernel]; positivity
  have lastBound : (∑ j ∈ last, f j) ≤ b⁻¹^2 := by
    calc
      _ ≤ ∑ _j ∈ last, b⁻¹^2 := by
        apply Finset.sum_le_sum
        intro j _
        dsimp [f, occupationKernel]
        rw [inv_pow, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (dist (Y j) z)])
      _ = last.card * b⁻¹^2 := by simp
      _ ≤ 1 * b⁻¹^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast lastSize) (sq_nonneg _)
      _ = _ := one_mul _
  have sumUnion (s t : Finset ℕ) : (∑ j ∈ s ∪ t, f j) ≤ (∑ j ∈ s, f j) + ∑ j ∈ t, f j := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => nn j)
  have groups (K : Finset ℕ) : (∑ j ∈ K.biUnion parts, f j) ≤ ∑ i ∈ K, ∑ j ∈ parts i, f j := by
    induction K using Finset.induction_on with
    | empty => simp
    | @insert i K ni ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ni]
      exact (sumUnion _ _).trans (add_le_add_left ih _)
  have sumBound := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
    blockCharge b a bp Y (centre i) z (parts i) (duration i (Finset.mem_range.mp hi))
      (displacement i (Finset.mem_range.mp hi)))
  change (∑ j ∈ ticks, f j) ≤ _
  refine (Finset.sum_le_sum_of_subset_of_nonneg cover (fun j _ _ => nn j)).trans ?_
  refine (sumUnion _ _).trans (add_le_add lastBound ((groups _).trans ?_))
  simpa [weightedOccupation, f] using sumBound

end Weights

#print axioms trialSumTail
#print axioms chargeCover

end ORRW.Theorem11.Occupation
