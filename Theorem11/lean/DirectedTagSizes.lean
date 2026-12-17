import DirectedUniformLaw
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}
local notation "Row" => Rows I L

/-- Fixed inequalities at one scale of the trial list. -/
structure SearchFit (r : ℕ) (Cv J : ℝ) : Prop where
  scale : 1 ≤ (r:ℝ)
  move : (hScale r:ℝ)*J ≤ (r:ℝ)^(0.999:ℝ)/32
  spare : 2*hScale r ≤ visitCap Cv r
  sep : 2*(r:ℝ)^(0.992:ℝ) < 7*(r:ℝ)^(0.999:ℝ)/8
  margin : (r:ℝ)/2 < 63*(r:ℝ)/4 - 2*(r:ℝ)^(0.992:ℝ)

theorem search_fit (d : ℕ) (Cv J : ℝ) (cv : 0 < Cv) (hj : 0 ≤ J) :
    ∀ᶠ r : ℕ in atTop, SearchFit r Cv J := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.007)).comp tendsto_natCast_atTop_atTop
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [entrance_sizes d 0 J hj,grow.eventually_ge_atTop 4,
    logs.eventually_ge_atTop (4/Cv)] with r sz g h
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast sz.one
  have rp := zero_lt_one.trans_le r1
  have small : (r:ℝ)^(0.992:ℝ) ≤ r :=
    (Real.rpow_le_rpow_of_exponent_le r1 (by norm_num : (0.992:ℝ) ≤ 1)).trans (Real.rpow_one _).le
  refine ⟨r1,sz.shift,?_,?_,by linarith only [small,r1]⟩
  · have h1 : (hScale r:ℝ) ≤ 2*(r:ℝ)^2 := by
      rw [← Real.rpow_natCast]
      exact (hScale_le_two_mul_rpow r1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)) (by norm_num))
    have e : 4 ≤ Real.log (r:ℝ)*Cv := (div_le_iff₀ cv).mp h
    have hc : Cv*(r:ℝ)^2*Real.log r ≤ visitCap Cv r := Nat.le_ceil _
    have bound : 2*(hScale r:ℝ) ≤ visitCap Cv r := by
      linarith only [h1,hc,mul_le_mul_of_nonneg_right e (sq_nonneg (r:ℝ))]
    exact_mod_cast bound
  · change 4 ≤ (r:ℝ)^(0.007:ℝ) at g
    have inc := mul_le_mul_of_nonneg_right g (Real.rpow_nonneg rp.le (0.992:ℝ))
    rw [← Real.rpow_add rp,show (0.007:ℝ)+0.992 = 0.999 by norm_num] at inc
    linarith only [inc, Real.rpow_pos_of_pos rp (0.992:ℝ)]

namespace Family
variable (f : Family d)

/-- Simultaneous passage to the large local scale for every catalogue tag. -/
theorem entrance_tags (hd : 1 ≤ d) (threshold : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ tag, threshold ≤ f.scale R tag ∧ f.scale R tag ≤ R ∧
      (f.scale R tag:ℝ) ≤ 0.2*R := by
  obtain ⟨M,_,fit⟩ := rScale_between hd threshold
  have qp : 0 < f.g.Q := by have := f.g.q; omega
  filter_upwards [f.scales hd 0 le_rfl,eventually_ge_atTop M,eventually_ge_atTop (threshold*f.g.Q),
    ring_radius_eventually hd 1 0.2 one_pos.le (by norm_num)] with R sc large c h
  intro tag
  unfold scale
  split
  · rw [one_mul] at h
    exact ⟨(fit R large).1,(fit R large).2.le,h⟩
  · exact ⟨(Nat.le_div_iff_mul_le qp).mpr c,Nat.div_le_self ..,
      sc.coarse.trans (mul_le_mul_of_nonneg_right (by linarith [f.g.delta_le]) (Nat.cast_nonneg _))⟩
end Family
end OuterEntrance
end ORRW.Theorem11.Coupling
