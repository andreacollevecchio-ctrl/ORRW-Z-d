import LatticeJumpCalibration

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11 ORRW.Theorem11.TypeSynchronization ORRW.ProposalClockInvariance
variable {d : ℕ} [NeZero d]

/-- A single-coordinate restart inequality on the genuine-jump clock. -/
def StdRestart (V : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
    |Real.sqrt (V (i+j))-Real.sqrt (V i+V j)| ≤ C*((i+j:ℕ):ℝ)^(0.06:ℝ)

theorem variance_range (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ) (j : Fin d) :
    0 ≤ variance d a ha n j ∧ variance d a ha n j ≤ (n:ℝ)^2 := by
  refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  let X := fun ω => (W d n ω j)^2
  have hb (ω) : X ω ≤ (n:ℝ)^2 := by simpa [X,sq_abs] using
    (pow_le_pow_left₀ (abs_nonneg _) (W_bound n ω j) 2)
  have ix : Integrable X (law d a ha) := ORRW.NearestNeighbourVariance.bdd_int
    (((measurable_pi_apply j).comp (measurable_W n)).pow_const 2)
    (fun ω => by rw [abs_of_nonneg (sq_nonneg _)]; exact hb ω)
  simpa [variance,X] using integral_mono ix (integrable_const ((n:ℝ)^2)) hb

/-- The coefficient is chosen once for all functions with the same restart constant. -/
theorem variance_rate_of_stdRestart (C : ℝ) (c0 : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ V : ℕ → ℝ, (∀ n, 0 ≤ V n ∧ V n ≤ (n:ℝ)^2) →
      StdRestart V C → ∃ q : ℝ, ∀ n : ℕ, 1 ≤ n →
        |V n - n*q| ≤ D*(n:ℝ)^(0.56:ℝ) := by
  obtain ⟨A,hA,linear⟩ := linearVarianceBound 1 C (by norm_num) c0
  let K := 2*Real.sqrt A
  let E := C*K
  let D := E*(2:ℝ)^(0.56:ℝ)/2/(1-ratio)
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have E0 := mul_nonneg c0 K0
  have rt : 0 < 1-ratio := sub_pos.mpr ratio_lt_one
  refine ⟨D,by dsimp only [D,E]; positivity,?_⟩
  intro V rangeV restart
  have lin (n : ℕ) (hn : 1 ≤ n) : V n ≤ A*n := linear V n (fun k => (rangeV k).1)
    (fun k _ => by simpa using (rangeV k).2) (fun i j hi hj _ => restart i j hi hj) n hn le_rfl
  have defct (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
      ‖V (i+j)-V i-V j‖ ≤ E*((i+j:ℕ):ℝ)^(0.56:ℝ) := by
    let n := i+j
    have line := lin n (by dsimp [n]; omega)
    have line' : V i + V j ≤ A*(n:ℝ) := by
      dsimp [n]; push_cast; linarith [lin i hi,lin j hj]
    have sq₁ := Real.sqrt_le_sqrt line
    have sq₂ := Real.sqrt_le_sqrt line'
    rw [Real.sqrt_mul hA] at sq₁ sq₂
    have hp : 0 < (n:ℝ) := by dsimp [n]; positivity
    simpa only [Real.norm_eq_abs,sub_sub] using projectedCovarianceDefect (V n) (V i+V j)
      (n:ℝ) C K hp (rangeV n).1 (add_nonneg (rangeV i).1 (rangeV j).1)
      (restart i j hi hj) (by dsimp [K]; linarith)
  obtain ⟨q,rate⟩ := dyadic_covariance_limit_explicit V E defct
  exact ⟨q, fun n hn => by simpa [D,Real.norm_eq_abs,smul_eq_mul] using rate n hn⟩

private theorem one_sub_pow (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    1-x^n ≤ n*(1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have := mul_nonneg (sub_nonneg.mpr (show x^n ≤ 1 from pow_le_one₀ hx hx')) (sub_nonneg.mpr hx')
    nlinarith

/-- A finite horizon gives a two-sided calibration of any candidate variance rate. -/
theorem limiting_variance_calibration (a : ℝ≥0∞) (ha : a ≤ 1) (j : Fin d)
    (q D : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (rate : |variance d a ha n j-n*q| ≤ D*(n:ℝ)^(0.56:ℝ)) :
    |q-1/(d:ℝ)| ≤ D*(n:ℝ)^(-(0.44:ℝ)) + (n:ℝ)^2*(1-a.toReal) := by
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have p := variance_calibration a ha n j
  have hOne : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono (by simp) ha
  have mass := mul_le_mul_of_nonneg_left (one_sub_pow a.toReal ENNReal.toReal_nonneg hOne n)
    (sq_nonneg (n:ℝ))
  have e : n*|q-1/(d:ℝ)| ≤ D*(n:ℝ)^(0.56:ℝ)+(n:ℝ)^2*(n*(1-a.toReal)) := by
    rw [← abs_of_pos np,← abs_mul,abs_of_pos np,mul_sub]
    have h := abs_sub_le (n*q) (variance d a ha n j) (n*(1/(d:ℝ)))
    exact h.trans (add_le_add (by rwa [abs_sub_comm]) (p.trans mass))
  rw [← rpow_div_self hn]
  apply (le_of_mul_le_mul_right ?_ np : _)
  field_simp [np.ne']
  nlinarith only [e]

/-- A common reinforcement cutoff and a common error constant for every coordinate.
The only probabilistic input is the genuine-jump restart estimate. -/
theorem variance_window_of_restart (C : ℝ) (c0 : 0 ≤ C) :
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ 0 ≤ D ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a → ∀ j : Fin d,
        StdRestart (fun n => variance d a ha n j) C →
        ∃ q : ℝ, 0.9/(d:ℝ) ≤ q ∧ q ≤ 1.1/(d:ℝ) ∧ (a=1 → q=1/(d:ℝ)) ∧
          ∀ n : ℕ, 1 ≤ n → |variance d a ha n j-n*q| ≤ D*(n:ℝ)^(0.56:ℝ) := by
  obtain ⟨D,D0,asymp⟩ := variance_rate_of_stdRestart C c0
  have dp : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let ε := 1/(20*(d:ℝ))
  have ep : 0<ε := by dsimp [ε]; positivity
  have decay : Tendsto (fun n : ℕ => D*(n:ℝ)^(-(0.44:ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_rpow_nat_neg.const_mul D
  obtain ⟨n,h,hn⟩ := ((decay.eventually (gt_mem_nhds ep)).and (eventually_ge_atTop 1)).exists
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let δ := ε/(n:ℝ)^2
  have δp : 0<δ := by dsimp [δ]; positivity
  let c := ENNReal.ofReal (1-δ)
  have ct : c<1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  refine ⟨max 2⁻¹ c,D,le_max_left ..,max_lt (by norm_num) ct,D0,?_⟩
  intro a ha weak j restart
  obtain ⟨q,rate⟩ := asymp _ (fun t => variance_range a ha t j) restart
  have close := limiting_variance_calibration a ha j q D n hn (rate n hn)
  have aa := (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ha)).mp
    (show c ≤ a from (le_max_right ..).trans weak)
  have small : (1-a.toReal)*(n:ℝ)^2 ≤ ε :=
    (le_div_iff₀ (sq_pos_of_pos np)).mp (show 1-a.toReal ≤ δ by linarith)
  have dist : |q-1/(d:ℝ)| ≤ ε+ε := by
    change D*(n:ℝ)^(-(0.44:ℝ)) < ε at h
    linarith
  have el : 1/(d:ℝ)-(ε+ε) = 0.9/d := by dsimp [ε]; ring
  have eu : 1/(d:ℝ)+(ε+ε) = 1.1/d := by dsimp [ε]; ring
  refine ⟨q,by rw [←el]; linarith [(abs_le.mp dist).1],by rw [←eu]; linarith [(abs_le.mp dist).2],?_,rate⟩
  rintro rfl
  apply ORRW.NearestNeighbourVariance.sigma_sq_of_exact (Nat.pos_of_ne_zero (NeZero.ne d)) (C := D)
  intro m hm
  simpa only [variance_one] using rate m hm

#print axioms ORRW.ProposalClockInvariance.dyadic_covariance_limit_explicit
#print axioms variance_rate_of_stdRestart
#print axioms limiting_variance_calibration
#print axioms variance_window_of_restart
end ORRW.FreshLatticeSymmetry.NN
