import TangentHorizon
import TangentLiveWindows
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

namespace Family
variable {d : ℕ} (f : Family d)

noncomputable def tilePrice := (f.K+40000*ballCost d f.K)/eta d

theorem tilePrice_nonneg (hd : 1 ≤ d) : 0 ≤ f.tilePrice := by
  have := f.trace_K_nonneg
  have := eta_pos hd
  unfold tilePrice ballCost
  positivity

theorem tile_price_bound (hd : 1 ≤ d) {R e m : ℕ} (pos : 0 < R)
    (lo : rScale d R ≤ e) (le : e ≤ m) :
    (f.K+40000*ballCost d f.K)*Real.log R ≤ f.tilePrice*Real.log m := by
  have rp : 0 < (R:ℝ) := by exact_mod_cast pos
  have h := Real.log_le_log (Real.rpow_pos_of_pos rp (eta d))
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (lo.trans le)) : (R:ℝ)^eta d ≤ m)
  rw [Real.log_rpow rp] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (f.tilePrice_nonneg hd))
  rw [← mul_assoc,tilePrice,div_mul_cancel₀ _ (eta_pos hd).ne']

structure TrialFit (R : ℕ) (tag : Option f.g.Tag) (A J : ℝ) (m₀ : ℕ) : Prop where
  tiles : f.TileFit R tag J
  logR : 1 ≤ Real.log R
  full : 2016*‖f.e.symm.toContinuousLinearMap‖^2 ≤ (f.scale R tag:ℝ)
  time : HorizonFit (f.scale R tag) ⌈A*(f.scale R tag:ℝ)^2⌉₊ m₀ J
  upper : ⌈A*(f.scale R tag:ℝ)^2⌉₊ ≤ 4*R^2
  price : (f.K+40000*ballCost d f.K)*Real.log R ≤
    f.tilePrice*Real.log (⌈A*(f.scale R tag:ℝ)^2⌉₊:ℕ)

set_option maxHeartbeats 1600000 in
/-- All scales share the threshold, including the lattice-spacing cutoff
for the larger manuscript ball. Q can be chosen after fixing A. -/
theorem trial_fit (hd : 1 ≤ d) (A J : ℝ) (ha : 0 < A) (hj : 0 ≤ J)
    (aq : A ≤ 4*(f.g.Q:ℝ)^2) (m₀ : ℕ) :
    ∀ᶠ R : ℕ in atTop, 0 < R ∧ ∀ tag, f.TrialFit R tag A J m₀ := by
  obtain ⟨M,good⟩ := eventually_atTop.mp ((tangent_horizon A J ha hj m₀).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2016*‖f.e.symm.toContinuousLinearMap‖^2)))
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have qp : 0 < (f.g.Q:ℝ) := by exact_mod_cast (show 0 < f.g.Q by have := f.g.q; omega)
  filter_upwards [f.entrance_tags hd M, f.scales hd J hj, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop J, logs.eventually_ge_atTop 1,
    ring_radius_eventually hd 33 f.g.ξ (by norm_num) f.g.pos,
    ring_radius_eventually hd (2*(f.g.Q:ℝ)) 1 (by positivity) one_pos]
    with R tagSizes sc pos jle logR fine less
  have small : rScale d R ≤ R/f.g.Q := by
    rw [one_mul] at less
    exact_mod_cast le_of_mul_le_mul_left (less.trans (f.coarse_scale R sc.large))
      (by positivity : 0 < 2*(f.g.Q:ℝ))
  have short : rScale d (R/f.g.Q:ℕ) ≤ rScale d R :=
    rScale_mono d (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.div_le_self ..))
  have sp : (1:ℝ) ≤ (R/f.g.Q:ℕ) := by
    exact_mod_cast (show 1 ≤ R/f.g.Q by have := sc.sp; omega)
  have positive := hScale_pos (zero_lt_one.trans_le (one_le_rScale hd sp))
  refine ⟨pos,?_⟩
  intro tag
  let e := f.scale R tag
  have pair : rScale d R ≤ e ∧ e ≤ R/f.g.Q := by
    unfold e scale
    split
    · exact ⟨le_rfl,small⟩
    · exact ⟨small,le_rfl⟩
  obtain ⟨time,big⟩ := good e (tagSizes tag).1
  refine ⟨⟨jle,?_,fine,pair.2,positive,
    hScale_mono (Nat.cast_nonneg _) (Nat.cast_le.mpr (short.trans pair.1)),?_⟩,
    logR,big,time,f.horizon_upper pair.2 aq,f.tile_price_bound hd pos pair.1 time.lower⟩
  · have hi := (Nat.cast_le (α:=ℝ)).mpr pair.2
    have cap := sc.coarse.trans (mul_le_mul_of_nonneg_right f.g.delta_le (Nat.cast_nonneg R))
    change 33*(e:ℝ) ≤ 0.2*R
    linarith only [hi,cap,Nat.cast_nonneg (α:=ℝ) R]
  · change (hScale e:ℝ)*J ≤ (e:ℝ)/400
    linarith only [time.width,Nat.cast_nonneg (α:=ℝ) (hScale e)]
end Family

end OuterEntrance
end ORRW.Theorem11.Coupling
