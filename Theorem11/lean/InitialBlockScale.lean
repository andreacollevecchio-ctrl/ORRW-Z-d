import InitialPolicyMismatch
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
open OuterEntrance JumpClock
namespace OuterEntrance
variable {d : ℕ}
noncomputable def initialFrame (f : Family d) (R r : ℕ) (tag : f.g.Tag) : FineData d :=
  {f.frame R tag with sc := {(f.frame R tag).sc with r := r}}

set_option maxHeartbeats 1200000 in
theorem initial_block_hyp (f : Family d) (u : DriftChoice f.g) (fit : f.DriftFit u.a)
    (smooth : 1 ≤ f.D) {J : ℝ} (hj : 0 ≤ J) {R r₀ : ℕ}
    (tag : f.g.Tag) 
    (one : 1 ≤ (r₀:ℝ)) (jr : J ≤ (r₀:ℝ))
    (big : 1/u.ε ≤ (r₀:ℝ))
    (grow : 200/u.a ≤ (r₀:ℝ)^(0.016:ℝ))
    (upper : f.D*r₀ ≤ (R:ℝ)) (m0 : ℕ)
    (par : HoleParams d f.g.holes f.Lh (r₀) R m0 (tubeP d (f.g.theta tag) f.g.ξ))
    (q : qHole d f.g.holes f.Lh m0 ≤ u.ε) :
    BlockDriftHyp (blockSetup (initialFrame f R r₀ tag) u.a) f.g.holes m0 J (2*R) u.ζ u.κ := by
  let r : ℝ := r₀
  let k := (initialFrame f R r₀ tag).centres.card
  have rp : 0 < r := zero_lt_one.trans_le one
  have major : r ≤ f.D*r := le_mul_of_one_le_left rp.le smooth
  have bp := rp.trans_le major
  have ap := u.apos
  have small : u.a ≤ 1 := by linarith [u.small]
  have rr : r ≤ r^2 := by nlinarith [show 1 ≤ r from one]
  have low : 2*r ≤ m0 := calc
    _ ≤ f.Lh*r^2 := by
      linarith only [mul_le_mul_of_nonneg_right par.Lh500 (sq_nonneg r),rr,rp]
    _ ≤ _ := par.lo
  have run : (m0:ℝ) ≤ u.a*(f.D*r)^2 := by
    rw [mul_pow,← mul_assoc]
    exact par.hi.trans (mul_le_mul_of_nonneg_right fit.1 (sq_nonneg r))
  have card : k ≤ f.g.holes := by change (∅ : Finset (Cell d)).card ≤ _; simp
  have skip := skip_budget f.l jr rp.le card fit.2
  change 200*(J + skipB (f.Lh*r) J k) ≤ u.a*(f.D*r) at skip
  have pow {ρ : ℝ} := block_power_error (ρ:=ρ) ap small rp grow
  refine ⟨ap,u.small,?_,bp,upper,f.g.pos.le,?_,hj,par.Lh500,?_,?_,card,par.dr,par.lo,
    par.hi,par.eps,par.big,run,?_,?_,u.cut,u.z1,u.z2,?_,u.ksmall⟩
  · change 2 ≤ u.a*(f.D*r)^2
    linarith only [low,run,show 1 ≤ r from one]
  · change f.g.theta tag ≤ 2
    linarith [(f.g.range tag).2]
  · change (f.g.theta tag+f.g.ξ/2)*R ≤ 2*(R:ℝ)
    exact mul_le_mul_of_nonneg_right
      (by linarith [(f.g.range tag).2,f.g.xi_le,f.g.delta_le]) (Nat.cast_nonneg _)
  · change 4*(J+skipB (f.Lh*r) J k) ≤ f.D*r
    linarith only [skip,mul_le_of_le_one_left bp.le small,bp]
  · intro ρ m h hm
    have le : f.D*r ≤ ρ := h
    linarith only [pow (major.trans le) m hm,mul_le_of_le_one_left (bp.le.trans le) small,
      bp.trans_le le]
  · intro ρ m h hm
    have le : f.D*r ≤ ρ := h
    change 3*((m:ℝ)^(0.492:ℝ) + skipB (f.Lh*r) J k)/ρ ≤ 4/100*u.a
    apply (div_le_iff₀ (bp.trans_le le)).mpr
    linarith only [skip,hj,pow (major.trans le) m hm,mul_le_mul_of_nonneg_left le ap.le,
      mul_pos ap (bp.trans_le le)]
  · intro m hm
    have rm : r ≤ (m:ℝ) := by
      have le : (m0:ℝ) ≤ m := by exact_mod_cast hm
      linarith only [le,low,rp]
    exact (add_le_add (block_tail_error u.epos one big m rm) q).trans u.error
end OuterEntrance
end ORRW.Theorem11.Coupling
