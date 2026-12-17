import TangentExitScales

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling.TangentExit
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

noncomputable def exitTime (B : OccupationBrownian d Ξ) (x : Cell d) (A r : ℝ) : Ξ → ℕ :=
  clock B x (outer r + err A r) (cap A r)

variable {A r : ℝ}

theorem error_payment {m ε : ℝ} (one : 1 ≤ m) (he : ε ≤ m^(-6:ℝ)) : ε*m ≤ 1 := by
  have h := he.trans (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (-6:ℝ) ≤ -1))
  have pos := zero_lt_one.trans_le one
  rw [Real.rpow_neg pos.le,Real.rpow_one] at h
  exact (mul_le_mul_of_nonneg_right h pos.le).trans_eq (inv_mul_cancel₀ pos.ne')

/-- The unused unit pays for the entire failure contribution εm. Only
the upper bound on depth is needed, even if the start is outside. -/
theorem Fits.mean_reserve (fit : Fits d A r) (B : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) (x : Cell d) (gap : 63*r/4 - ‖x‖ ≤ 9*width r/8) :
    (∫ w, (exitTime B x A r w:ℝ) ∂B.law) + 1 ≤ 10*r*width r := by
  have rp : 0 < r := by linarith only [fit.1]
  have wp : 1 ≤ width r := Real.one_le_rpow (by linarith only [fit.1]) (by norm_num)
  have rb : 64 ≤ r*width r := fit.1.trans (le_mul_of_one_le_right rp.le wp)
  have room : outer r + err A r ≤ 63*r/4 - r^(0.992:ℝ) := by
    unfold outer
    linarith only [fit.2.2.1]
  have h := (stopped_drift B hd (by positivity) room fit.2.2.2 x (cap A r)).trans
    (radius_budget rp.le (zero_le_one.trans wp) x gap)
  unfold exitTime
  linarith only [h,rb]

theorem Fits.mean (fit : Fits d A r) (B : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) (x : Cell d) (gap : 63*r/4 - ‖x‖ ≤ 9*width r/8) :
    (∫ w, (exitTime B x A r w:ℝ) ∂B.law) ≤ 10*r*width r :=
  (le_add_of_nonneg_right zero_le_one).trans (fit.mean_reserve B hd x gap)

theorem Fits.normalized (fit : Fits d A r) (B : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) (x : Cell d) (gap : 63*r/4 - ‖x‖ ≤ 9*width r/8) :
    (∫ w, (exitTime B x A r w:ℝ)/r^2 ∂B.law) ≤ 10*(width r/r) := by
  have rp : 0 < r := by linarith only [fit.1]
  rw [integral_div]
  refine (div_le_div_of_nonneg_right (fit.mean B hd x gap) (sq_nonneg r)).trans_eq ?_
  field_simp
  ring

theorem Fits.cost (fit : Fits d A r) (B : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) (x : Cell d) (gap : 63*r/4 - ‖x‖ ≤ 9*width r/8)
    {C ε : ℝ} (hC : 14 ≤ C) (he : ε ≤ (cap A r:ℝ)^(-6:ℝ)) :
    (∫ w, (exitTime B x A r w:ℝ)/r^2 ∂B.law) + ε*((cap A r:ℝ)/r^2) ≤
        (C-4)*(width r/r) := by
  have rp : 0 < r := by linarith only [fit.1]
  have wp : 0 < width r := Real.rpow_pos_of_pos rp _
  have sum := (add_le_add le_rfl (error_payment fit.cap_one he)).trans
    (fit.mean_reserve B hd x gap)
  rw [integral_div,← mul_div_assoc,← add_div]
  have eq : 10*r*width r / r^2 = 10*(width r/r) := by
    field_simp
    ring
  exact ((div_le_div_of_nonneg_right sum (sq_nonneg r)).trans_eq eq).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity))

theorem Fits.timeout_bound (fit : Fits d A r) (B : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) (x : Cell d) (gap : 63*r/4 - ‖x‖ ≤ 9*width r/8) :
    B.law.real (timeout B x (cap A r) (outer r) (err A r)) ≤ (10/A)*(width r/r) := by
  have rp : 0 < r := by linarith only [fit.1]
  have ap := zero_lt_one.trans_le fit.2.1
  have ep : 0 ≤ err A r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply le_of_mul_le_mul_right _ (show 0 < A*r^2 by positivity)
  have cm : A*r^2 ≤ (cap A r:ℝ) := Nat.le_ceil _
  refine (mul_le_mul_of_nonneg_left cm measureReal_nonneg).trans
    ((timeout_payment B x (cap A r) (outer r) ep).trans ((fit.mean B hd x gap).trans_eq ?_))
  field_simp
  ring

theorem translate_dist (y z v : Cell d) : dist (y+v) z = ‖y-z+v‖ := by
  rw [dist_eq_norm,add_sub_right_comm]

/-- Directly usable in the three proof slots after the exit function
in Family.tangent_of_comparison. -/
theorem Fits.exit_inputs (fit : Fits d A r) (B : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) (y z : Cell d) (gap : 63*r/4 - dist y z ≤ 9*width r/8)
    {C ε : ℝ} (hC : 14 ≤ C) (he : ε ≤ (cap A r:ℝ)^(-6:ℝ)) :
    let exit := exitTime B (y-z) A r
    Integrable (fun w => (exit w:ℝ)/r^2) B.law ∧
    (∫ w, (exit w:ℝ)/r^2 ∂B.law) + ε*((cap A r:ℝ)/r^2) ≤ (C-4)*(width r/r) ∧
    ∀ w, exit w < cap A r → outer r+err A r ≤ dist (y+B.path (exit w) w) z := by
  rw [dist_eq_norm] at gap
  refine ⟨integrable_normalized B (y-z) _ _ r,fit.cost B hd (y-z) gap hC he,?_⟩
  intro w h
  rw [translate_dist]
  exact (clock_spec B (y-z) _ _ w).2.2.2 h

theorem Fits.translated_timeout (fit : Fits d A r) (B : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) (y z : Cell d) (gap : 63*r/4 - dist y z ≤ 9*width r/8) :
    let T := {w | ∀ i < cap A r, dist (y+B.path i w) z + err A r < outer r}
    MeasurableSet T ∧ T ⊆ {w | exitTime B (y-z) A r w = cap A r} ∧
    B.law.real T ≤ (10/A)*(width r/r) := by
  rw [dist_eq_norm] at gap
  simp only [translate_dist]
  exact ⟨measurable_timeout B (y-z) _ _ _,
    timeout_subset B (y-z) _ _ (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    fit.timeout_bound B hd (y-z) gap⟩

/-- Uniform tangent exit bounds. The scale cutoff precedes all Brownian
and starting-point data. The numerical coefficient is independent of A. -/
theorem tangent_exit_estimates (hd : 4 ≤ d) (hA : 1 ≤ A) :
    ∀ᶠ r : ℝ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω]
      (B : OccupationBrownian d Ω) (x : Cell d),
      63*r/4 - ‖x‖ ≤ 9*width r/8 →
      let τ := exitTime B x A r
      let T := timeout B x (cap A r) (outer r) (err A r)
      Measurable τ ∧
      (∀ w, 0 ≤ τ w ∧ τ w ≤ cap A r ∧
        (∀ i < τ w, ‖x+B.path i w‖ < outer r+err A r) ∧
        (τ w < cap A r → outer r+err A r ≤ ‖x+B.path (τ w) w‖)) ∧
      Integrable (fun w => (τ w:ℝ)/r^2) B.law ∧
      (∫ w, (τ w:ℝ) ∂B.law) ≤ 10*r*width r ∧
      (∫ w, (τ w:ℝ)/r^2 ∂B.law) ≤ 10*(width r/r) ∧
      (∀ C ε : ℝ, 14 ≤ C → ε ≤ (cap A r:ℝ)^(-6:ℝ) →
        (∫ w, (τ w:ℝ)/r^2 ∂B.law) + ε*((cap A r:ℝ)/r^2) ≤ (C-4)*(width r/r)) ∧
      MeasurableSet T ∧ T ⊆ {w | τ w = cap A r} ∧
      B.law.real T ≤ (10/A)*(width r/r) := by
  filter_upwards [fits_eventually d hA] with r fit
  intro Ω _ B x gap
  exact ⟨measurable_clock B x _ _,clock_spec B x _ _,integrable_normalized B x _ _ r,
    fit.mean B hd x gap,fit.normalized B hd x gap,fun _ _ => fit.cost B hd x gap,
    measurable_timeout B x _ _ _,
    timeout_subset B x _ _ (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    fit.timeout_bound B hd x gap⟩

end ORRW.Theorem11.Coupling.TangentExit
