import HalfIdleClockMoment
import PeriodicCommonJumpRate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock
variable {G L : Type*} [AddCommGroup G] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

theorem clockMoment_linear (T : Table G Unit L) (a : ℝ≥0∞) (ha : a≤1)
    (θ D : ℝ) (D0 : 0≤D)
    (mean : ∀ n : ℕ, |meanCount T (tickLaw Unit L a ha) () n-(n:ℝ)*θ|≤D*scale n)
    (variance : ∀ n : ℕ, varCount T (tickLaw Unit L a ha) () n ≤ D*n) (n : ℕ) :
    clockMoment T a ha n (n*θ) ≤ (D+D^2)*n := by
  let ν := tickLaw Unit L a ha
  let μ := words ν n
  let f := fun w : Word Unit L n => freshCount T () (List.ofFn w)
  let m := meanCount T ν () n
  have shift : clockMoment T a ha n (n*θ) = varCount T ν () n + (m-n*θ)^2 := by
    change (∫ w,(f w - n*θ)^2 ∂μ) = (∫ w,(f w - m)^2 ∂μ) + (m-n*θ)^2
    rw [var_expand,var_expand]
    change _ = _ - 2*m*m+m^2+(m-↑n*θ)^2
    change _ - 2*(↑n*θ)*m+(↑n*θ)^2 = _
    ring
  have sq : (m-n*θ)^2 ≤ D^2*n := by
    have le := (mean n).trans (mul_le_mul_of_nonneg_left (scale_le_sqrt n) D0)
    have sqle := pow_le_pow_left₀ (abs_nonneg _) le 2
    simpa [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),m,ν] using sqle
  rw [shift,add_mul]
  exact add_le_add (variance n) sq

/-- Linear mean squared deviation about a deterministic slope is enough
for an almost sure jump-clock law. The centering need not be the mean. -/
theorem clock_limit_of_moment (T : Table G Unit L) (a : ℝ≥0∞) (ha : a≤1)
    (θ D : ℝ) (D0 : 0≤D) (bound : ∀ n : ℕ, clockMoment T a ha n (n*θ) ≤ D*n) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => tickLaw Unit L a ha)),
      Tendsto (fun n : ℕ => countAt T () (fun k v => v k) n ω/n) atTop (𝓝 θ) := by
  let ν := tickLaw Unit L a ha
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let X := fun (k : ℕ) (v : ℕ → Rows Unit L) => v k
  let C := countAt T () X
  have sq (n : ℕ) : (∫ ω,(C n ω-n*θ)^2 ∂P) ≤ D*n := by
    have eq := integral_countAt ν P X (fun k => measurable_pi_apply k) (coordinate_law ν) n
      (fun w => (freshCount T () (List.ofFn w)-n*θ)^2)
    exact eq.le.trans (bound n)
  have ae : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k : ℕ in atTop,
      |C ((k+1)^2) ω-(((k+1)^2:ℕ):ℝ)*θ| < 1/(m+1:ℝ)*(((k+1)^2:ℕ):ℝ) :=
    ae_all_iff.2 fun m => dev_ae P C (fun n => n*θ) D D0 (countAt_measurable T () X (fun k => measurable_pi_apply k))
      (countAt_bounds T () X) sq _ (by positivity)
  filter_upwards [ae] with ω good
  apply tendsto_of_squares (fun n => C n ω) (fun n => countAt_mono T () X n ω)
    (fun n => (countAt_bounds T () X n ω).1)
  rw [← Filter.tendsto_add_atTop_iff_nat 1,Metric.tendsto_atTop]
  intro ε pos
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt pos
  obtain ⟨k0,h0⟩ := eventually_atTop.1 (good m)
  refine ⟨k0,fun k hk => ?_⟩
  have hp : 0<(((k+1)^2:ℕ):ℝ) := by positivity
  have cover := (div_lt_iff₀ hp).2 (h0 k hk)
  have e : C ((k+1)^2) ω / (((k+1)^2:ℕ):ℝ)-θ =
      (C ((k+1)^2) ω - (((k+1)^2:ℕ):ℝ)*θ)/(((k+1)^2:ℕ):ℝ) := by field_simp
  have near := cover.trans hm
  have exactNear : |C ((k+1)^2) ω / (((k+1)^2:ℕ):ℝ)-θ| < ε := by
    rw [e,abs_div,abs_of_pos hp]
    exact near
  simpa only [Real.dist_eq,Nat.cast_pow] using exactNear

#print axioms clockMoment_linear
#print axioms clock_limit_of_moment
end ORRW.Theorem11.Coupling
