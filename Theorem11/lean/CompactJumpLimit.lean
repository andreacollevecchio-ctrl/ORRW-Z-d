import BrownianClockScaling
import NearestGreenClockVariance

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.BrownianCovarianceContinuity
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ}
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

private theorem scale_psd {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (b : ℝ) (hb : 0≤b) : (b • A).PosSemidef := by
  refine ⟨?_,fun x => ?_⟩
  · change (b • A)ᴴ=b • A
    rw [Matrix.conjTranspose_smul,star_trivial,hA.1.eq]
  · simpa only [Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul] using mul_nonneg hb (hA.2 x)

theorem jumpBrownianLaw_timeChange (T H θ : ℝ) (t0 : 0<T) (h0 : 0<H) (pos : 0<θ) (fit : T/θ≤H)
    (V : Matrix (Fin d) (Fin d) ℝ) (psd : V.PosSemidef) :
    (jumpBrownianLaw H h0 V).map (continuous_timeChange (E := Fin d → ℝ) T H θ pos t0.le fit).measurable.aemeasurable =
    jumpBrownianLaw T t0 (θ⁻¹ • V) := by
  have hp := scale_psd psd θ⁻¹ (inv_nonneg.mpr pos.le)
  have eq : Real.sqrt θ⁻¹ • rt V = rt (θ⁻¹ • V) := by
    rw [rt_of_psd psd,rt_of_psd hp]
    apply (scale_psd psd.posSemidef_sqrt _ (Real.sqrt_nonneg _)).eq_sqrt_of_sq_eq
    rw [pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Real.mul_self_sqrt (inv_nonneg.mpr pos.le),psd.sqrt_mul_self]
  simpa only [jumpBrownianLaw,eq] using linearBrownianLaw_timeChange T H θ t0 h0 pos fit (rt V)

/-- On every positive compact horizon the proposal FCLT and the common jump
rate give the actual ORRW jump-polygon limit, using the canonical positive
root of the clock-adjusted covariance. All fresh starting types are allowed. -/
theorem compact_jump_limit_of_common_rate {E I L : Type*} [AddCommGroup E] [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (A : Table E I L) (o : I)
    (φ : E →+ (Fin d → ℝ)) (offset : I → (Fin d → ℝ))
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (θ : ℝ) (clock : CommonJumpRate A ν θ)
    (T H : ℝ) (t0 : 0<T) (fit : T/θ<H) (V : Matrix (Fin d) (Fin d) ℝ) (psd : V.PosSemidef) :
    let P := Measure.infinitePi (fun _ : ℕ => ν)
    let X := fun (k : ℕ) (ω : ℕ → Rows I L) => ω k
    let hH : 0<H := lt_trans (div_pos t0 clock.1) fit
    let m := measurable_tickPos A o X φ offset (fun k => measurable_pi_apply k)
    Tendsto (fun n => lawOf P (measurable_polygon m H n)) atTop (𝓝 (jumpBrownianLaw H hH V)) →
      Tendsto (fun n => lawOf P (measurable_jumpPolygon m
        (countAt_measurable A o X (fun k => measurable_pi_apply k)) T n)) atTop (𝓝 (jumpBrownianLaw T t0 (θ⁻¹ • V))) := by
  intro P X hH m ticks
  exact orrw_jump_limit A o X φ offset P (fun k => measurable_pi_apply k) clock.1 t0.le fit
    (clock.2.mono fun _ h => (h o).1) (jumpBrownianLaw H hH) (jumpBrownianLaw T t0) V ticks
    (jumpBrownianLaw_timeChange T H θ t0 hH clock.1 fit.le V psd)

/-- After identification of the finite-time variance coefficient, the genuine
jump path has exactly the law of sqrt(q) times standard Brownian motion. -/
theorem nearest_scalar_clock_limit [NeZero d] (a : ℝ≥0∞) (ha : a≤1)
    (q θ H : ℝ) (q0 : 0≤q) (hH : 0<H) (positive : 0<θ) (fit : 1/θ<H)
    (V : Matrix (Fin d) (Fin d) ℝ) (psd : V.PosSemidef) (eq : θ⁻¹ • V=q • 1)
    (lim : Tendsto (jumpPolygonLaw (d := d) a ha) atTop (𝓝 (clockBrownianLaw H θ hH positive fit.le V))) :
    Tendsto (jumpPolygonLaw (d := d) a ha) atTop (𝓝 (linearBrownianLaw 1 zero_lt_one (Real.sqrt q • 1))) := by
  have id : clockBrownianLaw H θ hH positive fit.le V = jumpBrownianLaw 1 zero_lt_one (θ⁻¹ • V) :=
    jumpBrownianLaw_timeChange 1 H θ zero_lt_one hH positive fit.le V psd
  simpa only [id,eq,jumpBrownianLaw,scalar_brownian_root q q0] using lim

#print axioms jumpBrownianLaw_timeChange
#print axioms compact_jump_limit_of_common_rate
#print axioms nearest_scalar_clock_limit
end ORRW.FreshLatticeSymmetry.NN
