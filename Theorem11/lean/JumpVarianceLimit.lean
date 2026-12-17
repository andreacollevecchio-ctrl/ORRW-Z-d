import JumpFourthMoment

/-! Identify the quantitative variance coefficient with the second moment of
a weak endpoint limit by testing clipped squares on the dyadic subsequence. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology BoundedContinuousFunction
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11 ORRW.JumpClockTimeChange
variable {d : ℕ} [NeZero d]

noncomputable def scaledJumpCoord (l : Fin d) (n : ℕ) (ω : Stream d) : ℝ :=
  W d n ω l / Real.sqrt n

omit [NeZero d] in
theorem measurable_scaledJumpCoord (l : Fin d) (n : ℕ) : Measurable (scaledJumpCoord l n) :=
  ((measurable_pi_apply l).comp (measurable_W n)).div_const _

private noncomputable def clipSq (R : ℝ) (h : 0≤R) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (x^2) R)
    ((continuous_id.pow 2).min continuous_const) R (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) h)]
      exact min_le_right _ _)

private theorem clip_error (x R : ℝ) (h : 0<R) :
    x^2 ≤ clipSq R h.le x + x^4/R := by
  change _ ≤ min (x^2) R + _
  by_cases le : x^2≤R
  · rw [min_eq_left le]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right (le_of_not_ge le)]
    have hh : R*x^2≤x^4 := by nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (le_of_not_ge le))]
    have le' : x^2≤x^4/R := (le_div_iff₀ h).2 (by linarith)
    linarith

private theorem scaledMoment (a : ℝ≥0∞) (ha : a≤1) (l : Fin d) (n k : ℕ) :
    (∫ ω,(scaledJumpCoord l n ω)^k ∂law d a ha) = jumpMoment a ha l n k / (Real.sqrt n)^k := by
  simp only [scaledJumpCoord,div_pow,integral_div,jumpMoment]

/-- Weak convergence at time one identifies the coefficient in the
quantitative variance estimate. The limit law only needs a finite second moment. -/
theorem variance_coefficient_of_endpoint_limit (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a)
    (l : Fin d) (K H : ℝ) (hK : 0≤K) (hH : 0≤H) (tail : DirectJumpTail a ha l K H)
    (q D : ℝ) (rate : ∀ n : ℕ, 1≤n → |variance d a ha n l-n*q|≤D*(n:ℝ)^(0.56:ℝ))
    (ν : ProbabilityMeasure ℝ) (int2 : Integrable (fun x : ℝ => x^2) (ν : Measure ℝ))
    (weak : Tendsto (fun n => lawOf (law d a ha) (measurable_scaledJumpCoord l n)) atTop (𝓝 ν)) :
    q = ∫ x : ℝ,x^2 ∂(ν : Measure ℝ) := by
  let P := law d a ha
  let t (k : ℕ) := (2:ℕ)^k
  let X (k : ℕ) := scaledJumpCoord l (t k)
  have tlim : Tendsto t atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨B,_,four⟩ := jump_fourth_dyadic (d := d) K H hK hH
  have iX (k j : ℕ) : Integrable (fun ω => X k ω^j) P := by
    simpa only [X,scaledJumpCoord,div_pow] using
      (integrable_jump_pow a ha l (t k) j).div_const ((Real.sqrt (t k))^j)
  have qt : Tendsto (fun k => ∫ ω,(X k ω)^2 ∂P) atTop (𝓝 q) := by
    have h := ORRW.ProposalClockInvariance.normalized_tendsto (fun n => variance d a ha n l) q D
      (by intro n hn; simpa [Real.norm_eq_abs,smul_eq_mul] using rate n hn)
    have e (k) : (∫ ω,(X k ω)^2 ∂P) = ((t k:ℝ)⁻¹)*variance d a ha (t k) l := by
      rw [show (∫ ω,(X k ω)^2 ∂P)=_ from scaledMoment a ha l (t k) 2,Real.sq_sqrt (by positivity)]
      rw [div_eq_inv_mul]; rfl
    simpa only [e,smul_eq_mul,Function.comp_def] using h.comp tlim
  have fourth (k) : (∫ ω,(X k ω)^4 ∂P)≤B := by
    have pos : 0<(t k:ℝ) := by dsimp [t]; positivity
    rw [show (∫ ω,(X k ω)^4 ∂P)=_ from scaledMoment a ha l (t k) 4,
      show (Real.sqrt (t k))^4 = (t k:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt pos.le]]
    exact (div_le_iff₀ (sq_pos_of_pos pos)).2 (four a ha ap l tail k)
  have sandwich (R : ℝ) (hR : 0<R) :
      (∫ x,clipSq R hR.le x ∂(ν : Measure ℝ)) ≤ q ∧
      q ≤ (∫ x,clipSq R hR.le x ∂(ν : Measure ℝ))+B/R := by
    let f := clipSq R hR.le
    have conv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak f).comp tlim
    have eq (k) : (∫ x,f x ∂(lawOf P (measurable_scaledJumpCoord l (t k)) : Measure ℝ)) =
        ∫ ω,f (X k ω) ∂P := integral_map (measurable_scaledJumpCoord l (t k)).aemeasurable f.continuous.aestronglyMeasurable
    have conv' : Tendsto (fun k => ∫ ω,f (X k ω) ∂P) atTop (𝓝 (∫ x,f x ∂(ν : Measure ℝ))) := by
      simpa only [Function.comp_def,eq,P] using conv
    have ifx (k) : Integrable (fun ω => f (X k ω)) P :=
      ORRW.NearestNeighbourVariance.bdd_int (f.continuous.measurable.comp (measurable_scaledJumpCoord l (t k)))
        (fun ω => f.norm_coe_le_norm (X k ω))
    constructor
    · exact le_of_tendsto_of_tendsto' conv' qt (fun k =>
        integral_mono (ifx k) (iX k 2) (fun _ => min_le_left _ _))
    · apply le_of_tendsto_of_tendsto' qt (conv'.add_const (B/R))
      intro k
      have b := integral_mono (iX k 2) ((ifx k).add ((iX k 4).div_const R))
        (fun ω => clip_error (X k ω) R hR)
      change _ ≤ ∫ ω,f (X k ω) + (X k ω)^4/R ∂P at b
      rw [integral_add (ifx k) ((iX k 4).div_const R),integral_div] at b
      exact b.trans (add_le_add_left (div_le_div_of_nonneg_right (fourth k) hR.le) _)
  let R (m : ℕ) := (m:ℝ)+1
  have Rp (m) : 0<R m := by dsimp [R]; positivity
  have rlim : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ct : Tendsto (fun m => ∫ x,clipSq (R m) (Rp m).le x ∂(ν : Measure ℝ))
      atTop (𝓝 (∫ x : ℝ,x^2 ∂(ν : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ => x^2)
      (fun m => (clipSq (R m) (Rp m).le).continuous.aestronglyMeasurable) int2
      (fun m => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · change ‖min (x^2) (R m)‖≤_
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (Rp m).le)]; exact min_le_left _ _
    · apply tendsto_const_nhds.congr'
      filter_upwards [rlim.eventually_ge_atTop (x^2)] with m hm
      exact (min_eq_left hm).symm
  have decay : Tendsto (fun m => B/R m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop rlim
  apply le_antisymm
  · have bound := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := q)) (ct.add decay)
        (fun m => (sandwich _ (Rp m)).2)
    simpa using bound
  · exact le_of_tendsto_of_tendsto' ct tendsto_const_nhds (fun m => (sandwich _ (Rp m)).1)

#print axioms variance_coefficient_of_endpoint_limit
end ORRW.FreshLatticeSymmetry.NN
