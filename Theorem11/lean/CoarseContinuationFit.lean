import TangentScaleSelection
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

namespace Family
variable {d : ℕ} (f : Family d)

/-- All numerical constraints at the coarse scale. The rounding
denominator is the one in Family.ListId for the trial lists. -/
structure CoarseFit (R : ℕ) (tag : Option f.g.Tag) (J : ℝ) : Prop where
  tiles : f.TileFit R tag J
  logR : 1 ≤ Real.log R
  lower : rScale d R ≤ f.scale R tag
  mesh : (R:ℝ) ≤ (2*(f.g.Q:ℝ))*(f.scale R tag:ℝ)
  upper : (f.scale R tag)^2 ≤ 4*R^2
  error : ((4*R^2:ℕ):ℝ)^(0.492:ℝ) ≤ (f.scale R tag:ℝ)
  margin : 1.85*R + ((4*R^2:ℕ):ℝ)^(0.492:ℝ) ≤ 1.9*R
  interior : 0.8*R + ((4*R^2:ℕ):ℝ)^(0.492:ℝ) < R
  reward : (1/50:ℝ)*(R:ℝ)^2/2 ≤ (R:ℝ)^2/25-1
  loss : ((4*R^2:ℕ):ℝ)^(-6:ℝ) ≤ (1/((2*f.g.holes+2:ℕ):ℝ))/2

set_option maxHeartbeats 1400000 in
/-- Choose the cutoff before the reinforcement, word and list. The
horizon lemma is used at the parent radius with multiplier four. -/
theorem coarse_fit (hd : 1 ≤ d) (J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ R : ℕ in atTop, f.CoarseFit R none J := by
  let M := 2*f.g.holes+2
  have qp : 2 ≤ (f.g.Q:ℝ) := by exact_mod_cast f.g.q
  have pos : 0 < (f.g.Q:ℝ) := by linarith
  have fit : 1 ≤ 4*(f.g.Q:ℝ)^2 := by nlinarith
  have growth := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.014)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [f.trial_fit hd 1 J one_pos hj fit 0, tangent_horizon 4 J (by norm_num) hj 0,
    ring_radius_eventually hd (2*(f.g.Q:ℝ)) 1 (by positivity) one_pos,
    growth.eventually_ge_atTop (2*(f.g.Q:ℝ)),eventually_ge_atTop f.g.Q,
    eventually_ge_atTop 10,eventually_ge_atTop (2*M)] with R tr hor small grow ge ten big
  have info := tr.2 none
  have mesh : (R:ℝ) ≤ (2*(f.g.Q:ℝ))*(f.scale R none:ℝ) := f.coarse_scale R ge
  have root : rScale d R ≤ f.scale R none := by
    rw [one_mul] at small
    exact_mod_cast le_of_mul_le_mul_left (small.trans mesh) (by positivity : 0 < 2*(f.g.Q:ℝ))
  have ub := info.tiles.upper.trans (Nat.div_le_self ..)
  have cap : ⌈4*(R:ℝ)^2⌉₊ = 4*R^2 := by
    rw [show (4:ℝ)*(R:ℝ)^2 = ((4*R^2:ℕ):ℝ) by push_cast; rfl,Nat.ceil_natCast]
  rw [cap] at hor
  have large : (10:ℝ) ≤ R := by exact_mod_cast ten
  have rp : 0 < (R:ℝ) := by linarith
  change 2*(f.g.Q:ℝ) ≤ (R:ℝ)^(0.014:ℝ) at grow
  have err : ((4*R^2:ℕ):ℝ)^(0.492:ℝ) ≤ (f.scale R none:ℝ) := by
    have e := mul_le_mul_of_nonneg_right grow (Real.rpow_nonneg rp.le (0.986:ℝ))
    rw [← Real.rpow_add rp,show (0.014:ℝ)+0.986 = 1 by norm_num,Real.rpow_one] at e
    exact hor.error.le.trans (le_of_mul_le_mul_left (e.trans mesh) (by positivity))
  refine ⟨info.tiles,info.logR,root,mesh,(Nat.pow_le_pow_left ub 2).trans
    (Nat.le_mul_of_pos_left _ (by decide)),err,?_,?_,?_,?_⟩
  · linarith only [err,info.tiles.small,large]
  · linarith only [err,info.tiles.small,large]
  · nlinarith only [large]
  · have mp : 0 < (M:ℝ) := by unfold M; positivity
    have bd := hor.failure.trans
      (Real.rpow_le_rpow_of_exponent_le hor.one (by norm_num : (-10:ℝ) ≤ -1))
    rw [Real.rpow_neg rp.le,Real.rpow_one,← one_div] at bd
    have bm : 2*(M:ℝ) ≤ R := by exact_mod_cast big
    change _ ≤ 1/(M:ℝ)/2
    rw [div_div, mul_comm (M:ℝ)]
    exact bd.trans (one_div_le_one_div_of_le (by positivity) bm)

end Family
end OuterEntrance
end ORRW.Theorem11.Coupling
