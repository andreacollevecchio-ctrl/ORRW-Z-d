import InwardHit
import TangentExitAssembly
import TangentGateAssembly

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation PathMaximum TangentExit
variable {d : ℕ}

/-- The inward reserve in the normalization used by the controller. -/
theorem ihitConst_formula (d : ℕ) :
    ihitConst d = 20 * (d:ℝ) * Real.exp (-10240 * (d:ℝ)) := by
  unfold ihitConst ihitLam
  rw [show -(256 * (40 * (d:ℝ))) = -10240 * (d:ℝ) by ring]
  ring

theorem ihitConst_le_one (d : ℕ) : ihitConst d ≤ 1 := by
  unfold ihitConst
  rw [Real.exp_neg, ← div_eq_mul_inv,div_le_iff₀ (by norm_num),
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [ihitLam_nonneg d,Real.add_one_le_exp (256 * ihitLam d)]

namespace TangentExit

/-- Explicitly identify the timeout in the two independent arguments.
An inward success can also belong to this event. -/
theorem timeout_eq_ihit {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (y z : Cell d) (O e : ℝ) (m : ℕ) :
    timeout B (y-z) m O e = ihitTimeout B y z O e m := by
  ext w
  simp only [timeout,ihitTimeout,Set.mem_setOf_eq,translate_dist]

/-- All scale restrictions for one exact price. -/
def CrossingFit (d : ℕ) (A c r : ℝ) : Prop :=
  Fits d A r ∧ ihitScale d ≤ r ∧ 1 ≤ c*r ∧ width r ≤ r ∧
    4*err A r ≤ r ∧ 2*r^(0.992:ℝ)+err A r ≤ 3*width r/8

theorem crossing_fit_eventually (d : ℕ) {A c : ℝ} (hA : 1 ≤ A) (hc : 0 < c) :
    ∀ᶠ r : ℝ in atTop, CrossingFit d A c r := by
  obtain ⟨L,hm⟩ := ihit_margins (zero_le_one.trans hA)
  filter_upwards [fits_eventually d hA,eventually_ge_atTop L,
    eventually_ge_atTop (ihitScale d),eventually_ge_atTop (1/c)] with r fit ge size le
  obtain ⟨_,hb,_,_,he,hgap⟩ := hm r ge
  exact ⟨fit,size,by rw [mul_comm]; exact (div_le_iff₀ hc).mp le,hb,he,hgap⟩

/-- Inward success with the full marked comparison error already paid.
All tests use integer times and the strict outer margin before k. -/
theorem CrossingFit.inward {A c r : ℝ} (fit : CrossingFit d A c r) (hd : 4 ≤ d)
    (budget : 2*c+10/A ≤ ihitConst d) {Ξ : Type*} [MeasurableSpace Ξ]
    (B : OccupationBrownian d Ξ) (y z : Cell d)
    (low : 7*width r/8 ≤ 63*r/4 - dist y z)
    (high : 63*r/4 - dist y z ≤ 9*width r/8) :
    let S := ihitInward B y z r (outer r) (err A r) (cap A r)
    MeasurableSet S ∧ c*(width r/r) + (cap A r:ℝ)^(-6:ℝ) ≤ B.law.real S := by
  obtain ⟨fits,size,large,small,margin,gap⟩ := fit
  have rp : 0 < r := by linarith only [fits.1]
  have combined := ihit_inward_plus_timeout B (by omega : 1 ≤ d) (cap A r) size small
    (Real.rpow_nonneg rp.le (0.992:ℝ)) (Real.rpow_nonneg (Nat.cast_nonneg _) (0.492:ℝ))
    margin gap y z low
  have pay := fits.timeout_bound B hd (y-z) (by rwa [dist_eq_norm] at high)
  rw [timeout_eq_ihit] at pay
  exact ⟨measurableSet_ihitInward _ _ _ _ _ _ _,fits.subtract_timeout large budget combined pay⟩

end TangentExit
namespace OuterEntrance

set_option maxHeartbeats 1800000 in
/-- The two Brownian inputs to the marked crossing use the same law,
start, centre and horizon. The threshold is independent of the law. -/
theorem gate_radial_bounds (hd : 4 ≤ d) {A C c : ℝ}
    (hA : 1 ≤ A) (hC : 14 ≤ C) (hc : 0 < c) (budget : 2*c+10/A ≤ ihitConst d) :
    ∀ᶠ n : ℕ in atTop, ∀ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
      GateExit B n A C ∧ GateInward B n A c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (crossing_fit_eventually d hA hc)] with n fit
  intro Ξ ms B
  constructor
  · intro y z start
    refine ⟨TangentExit.exitTime B (y-z) A n,?_⟩
    exact fit.1.exit_inputs B hd y z start.2.1 hC (le_refl ((cap A n:ℝ)^(-6:ℝ)))
  · intro y z start
    obtain ⟨meas,prob⟩ := fit.inward hd budget B y z start.1 start.2.1
    exact ⟨ihitInward B y z n (outer n) (err A n) (cap A n),meas,prob,fun _ h => h⟩

end OuterEntrance
end ORRW.Theorem11.Coupling
