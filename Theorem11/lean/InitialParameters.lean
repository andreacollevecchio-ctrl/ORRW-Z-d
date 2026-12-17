import InitialBlockScale
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
open OuterEntrance JumpClock
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
namespace OuterEntrance

theorem initial_parameters (hd : 4 ≤ d) (g : Mesh d) (u : DriftChoice g) :
    ∃ Lmin : ℝ, 500 ≤ Lmin ∧ ∀ f : Family d, f.g = g →
    f.Calibrated Lmin u.a u.κ → f.DriftFit u.a →
    ∀ (J : ℝ), 0 ≤ J → ∀ M : ℕ, ∃ r : ℕ, 1 ≤ r ∧ M ≤ r^2 ∧
    ∀ᶠ R : ℕ in atTop, let tag : f.g.Tag := (0,0)
      let cfg := initialFrame f R r tag
      1 ≤ f.D*r ∧ f.D*r ≤ (R:ℝ) ∧ 6*J ≤ f.g.ξ*R ∧
      ((2*R^2:ℕ):ℝ)^(0.492:ℝ) ≤ f.g.ξ*R/8 ∧
      tubeR0 d cfg.sc.t f.g.ξ ≤ R ∧
      ∃ m0, HoleParams d f.g.holes f.Lh r R m0 (tubeP d cfg.sc.t f.g.ξ) ∧
      BlockDriftHyp (blockSetup cfg u.a) f.g.holes m0 J (2*R) u.ζ u.κ := by
  obtain ⟨Lmin,l,go⟩ := budget_for_larger_holes d g.holes hd
    (lt_min (tubeP_pos d 2 g.ξ) u.epos)
  refine ⟨Lmin,l,?_⟩
  intro f grid fit drift J hj M
  subst g
  obtain ⟨r0,all⟩ := go f.Lh fit.holes
  let tag : f.g.Tag := (0,0)
  have t : f.g.theta tag = 1.2 := by simp [tag,Mesh.theta,Mesh.base]
  have hx := f.g.pos
  obtain ⟨r,one,large,jr,big,grow⟩ := ((eventually_ge_atTop (max r0 (max M 1))).and
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 1).and
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop J).and
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (1/u.ε)).and
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.016)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (200/u.a)))))).exists
  obtain ⟨dr,m0,lo,hi,ep,b,err⟩ := all r (by omega)
  have minp := min_le_left (tubeP d 2 f.g.ξ) u.ε
  have mine := min_le_right (tubeP d 2 f.g.ξ) u.ε
  have order := (tube_uniform_in_annulus d hx (show 0 ≤ f.g.theta tag by linarith)
    (by linarith)).1
  obtain ⟨N,tail⟩ := tail_small (tubeP_pos d (f.g.theta tag) f.g.ξ)
  obtain ⟨A,tracking⟩ := tubeTrackingScale hx
  refine ⟨r,by omega,(show M ≤ r by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) r),?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop A,eventually_ge_atTop m0,
    eventually_ge_atTop r,eventually_ge_atTop (tubeR0 d (f.g.theta tag) f.g.ξ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (f.D*r),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (6*J/f.g.ξ)]
    with R tailR trackR mR rR tubeR up room
  have par : HoleParams d f.g.holes f.Lh r R m0 (tubeP d (f.g.theta tag) f.g.ξ) :=
    ⟨l.trans fit.holes,dr,rR,lo,hi,by nlinarith,ep,b,by linarith only [err,minp,order],tail R tailR⟩
  refine ⟨one_le_mul_of_one_le_of_one_le fit.smooth large,up,?_,tracking R trackR,
    tubeR,m0,par,initial_block_hyp f u drift fit.smooth hj tag large jr big grow up m0 par
      (by linarith only [err,mine,u.epos])⟩
  rw [mul_comm f.g.ξ]
  exact (div_le_iff₀ hx).mp room
end OuterEntrance
end ORRW.Theorem11.Coupling
