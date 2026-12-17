import InitialWindowTransfer
import InitialParameters
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
open OuterEntrance JumpClock
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
namespace OuterEntrance
open private small_splice_cutoff from PeriodicGreenSpliceBase

set_option maxHeartbeats 1600000 in
theorem initial_child_range [Fintype F] {T : Table (Cell d) I L} (G : Geometry F T)
    (hd : 4 ≤ d) (g : Mesh d) (u : DriftChoice g) :
    ∃ Lmin : ℝ, 500 ≤ Lmin ∧ ∀ f : Family d, f.g = g →
    f.Calibrated Lmin u.a u.κ → f.DriftFit u.a →
    ∃ Kmin : ℝ, ∃ R0 : ℕ, ∀ Rmax : ℕ, ∃ a₁ : ℝ≥0∞, 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a → ∀ R ≥ R0, R ≤ Rmax →
      (∀ z : Cell d, 0.9 * ‖z‖ ^ 2 ≤ (horizonForm T (tickLaw I L a ha) G.root (4*R^2) z : ℝ) ∧
        (horizonForm T (tickLaw I L a ha) G.root (4*R^2) z : ℝ) ≤ 1.1 * ‖z‖ ^ 2) →
      ∀ K ≥ Kmin, ∀ count lat, ChildPolicyBounds T a ha (Pstar d) R
        (fun x => policyWindowTests R x f.Cv K count lat) := by
  obtain ⟨M,compare⟩ := cmp_of_offsetRetry G
  obtain ⟨Lmin,low,params⟩ := initial_parameters hd g u
  refine ⟨Lmin,low,?_⟩
  intro f grid fit drift
  subst g
  have hj := G.step_nonneg
  have step : ∀ row z, dist (tick T row z).1 z.1 ≤ G.step := by
    intro row z; rw [dist_eq_norm]; exact tick_step_of_edge T G.step hj G.edge row z
  obtain ⟨r,one,mr,ev⟩ := params f rfl fit drift G.step hj M
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨R0,range⟩ := eventually_atTop.mp (ev.and
    ((initial_windows_eventually (by omega : 1 ≤ d) hj).and
    ((logs.eventually_ge_atTop 1).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max 5 G.step)))))
  refine ⟨(f.D^2*(r:ℝ)^2+1)*f.Clog,R0,?_⟩
  intro Rmax
  obtain ⟨a₀,lt,cut⟩ := small_splice_cutoff (4*Rmax^2)
  refine ⟨max (2⁻¹) a₀,le_max_left ..,max_lt (by norm_num) lt,?_⟩
  intro a ha near R lo high spectrum K cost count lat
  obtain ⟨pars,⟨slow,fast,frac⟩,lg,big⟩ := range R lo
  let tag : f.g.Tag := (0,0)
  let cfg := initialFrame f R r tag
  obtain ⟨lb,ub,room,err,tube,m0,hole,hyp⟩ := pars
  have xr : f.g.ξ ≤ 0.01 := by linarith [f.g.xi_le,f.g.delta_le]
  have tx : cfg.sc.t = 1.2 := by change f.g.theta tag = 1.2; simp [tag,Mesh.theta,Mesh.base]
  have xx : cfg.sc.ξ = f.g.ξ := rfl
  have five : (5:ℝ) ≤ R := (le_max_left ..).trans big
  have jr : G.step ≤ (R:ℝ) := (le_max_right ..).trans big
  have bound : 4*R^2 ≤ 4*Rmax^2+1 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high 2)).trans (Nat.le_succ _)
  have mismatch : 1-a.toReal ≤ 1/((4*Rmax^2+1:ℕ):ℝ)^201 := by
    simpa using cut a ha ((le_max_right ..).trans near)
  have splice := splices_of_stages T (tickLaw I L a ha) (4*R^2)
    (fun j hj => spliceStage_initial T a ha (hj.trans bound) mismatch)
  have tar : Pstar d ≤ f.target := by unfold Family.target Family.exponent; linarith [Nat.cast_nonneg (α:=ℝ) (d*f.g.holes+1)]
  have inner : 1.175 ≤ cfg.sc.t-cfg.sc.ξ/2 := by linarith
  have budget := (tube_uniform_in_annulus d f.g.pos (show 0 ≤ cfg.sc.t by linarith)
    (by linarith)).1
  refine initial_child_of_occupation T a ha R f.Cv K count lat cfg.sc rfl tx.ge inner
    (by linarith) f.smooth (show 0 < (r:ℝ) by exact_mod_cast one) cost G.step hj step jr
    slow fast frac f.target tar ?_
  intro i N c C P Y τ
  have term (v) : τ v ≤ N+2 := (violationStop_le cfg.sc Y
    (policyHorizon T i R N c C P) ∅ v).trans (policyHorizon_le T i R N c C P v)
  have fitR : (cfg.sc.t+cfg.sc.ξ)*(R:ℝ)+G.step ≤ 4*R := by
    linarith only [jr,mul_le_mul_of_nonneg_right (show cfg.sc.t+cfg.sc.ξ ≤ 3 by linarith)
      (Nat.cast_nonneg R : (0:ℝ) ≤ R)]
  obtain ⟨Ξ,inst,B,cmp⟩ := compare a ha ((le_max_left ..).trans near) i R N c C P cfg.sc ∅
    G.step step cfg.sc.t cfg.sc.ξ fitR r mr splice spectrum
    (initial_policy_offset T i R N c C P a ha _ bound mismatch τ term _ r one)
  letI := inst
  let μ := iid (tickLaw I L a ha) (N+1+(hScale (R:ℝ)+1))
  have hz : 0 ≤ cfg.sc.t-cfg.sc.ξ/2 := by linarith
  refine fullClock_occupation cfg T i N c f.Cv K count lat P μ B hd G.step hj step room
    (by change ∀ y ∈ (∅ : Finset (Cell d)), _; simp) u.a f.target u.κ u.apos.le
    (by unfold Family.target Family.exponent Pstar; positivity) f.cv u.kpos five lg ⟨lb,ub⟩
    hz (by linarith) f.g.pos (by linarith) hyp.hab fit.threshold f.g.holes m0
    (by change (∅ : Finset (Cell d)).card ≤ _; simp) tube hole err ?_ cmp ?_
  · change u.κ ≤ tubeP d cfg.sc.t f.g.ξ / 2
    linarith only [budget,u.tube]
  · intro poles test
    refine chronological_of_drift hd (policyWord_measurableSet _) μ
      (fun s w => policyHist R w s) B cfg Y τ u.a
      (policyHistData T i R N c C P cfg.sc ∅) hyp ?_ cmp hz poles test
    intro w j _ hn
    have move := path_move P w j 1 G.step (2*R+G.step) hj step (by linarith)
      (by rw [Nat.cast_one,one_mul]; exact add_le_add_right hn _) 1 le_rfl
    rw [Nat.cast_one,one_mul,dist_comm] at move
    exact move
end OuterEntrance
end ORRW.Theorem11.Coupling
