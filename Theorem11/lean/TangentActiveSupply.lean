import TangentActiveGate
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

open ORRW.ControllerTriggers ORRW.InnerHitContinuation
namespace Family
variable {d : ℕ} {I L F : Type*} [MeasurableSpace L] (f : Family d)

/-- One law for the crossing field, the full translated active-gate
comparison and the conditional continuation comparison. -/
def ActiveGateSupply (rateQ : Cell d → ℝ≥0) (T : Table (Cell d) I L) (ν : Measure (Rows I L))
    (R : ℕ) (J A₀ : ℝ) {Ξ : Type} [MeasurableSpace Ξ] (β : OccupationBrownian d Ξ) : Prop :=
  f.GateSupply rateQ T ν R J A₀ β ∧
  ∀ (i : I) (x : Cell d) (N : ℕ) (P : CoverPolicy T i R N x (f.tests R x))
    (U : Finset (Cell d)), f.Enumerates R x U →
  ∀ (n : ℕ) (point : Cell d → Fin n → Cell d)
    (l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2))
    (b : f.WeightConstants) (par : FineEscapeParams),
    f.listReady P point l b (f.escapeSupportAt rateQ R x par) →
  ∀ tm : f.Timing P point l A₀ b, f.ActiveGateMotion P point l A₀ b tm ν β

variable [Fintype I] [Fintype L] [Nonempty L] [Fintype F] [MeasurableSingletonClass L]

set_option maxHeartbeats 1800000 in
/-- Uniform in the reinforcement interval and both tags. The prior input
is exactly the earlier-scale policy bound used by the controller. -/
theorem marked_active_gate_comparison (hd : 1 ≤ d) {T : Table (Cell d) I L}
    (G : Geometry F T) (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (lat : TableInLattice T f.e) (hCv : 0 < f.Cv)
    (A₀ : ℝ) (ha₀ : 0 < A₀) (fit : A₀ ≤ 4*(f.g.Q:ℝ)^2)
    (R0 : ℕ) (Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ (a₁ : ℝ≥0∞) (Rmin : ℕ), 2⁻¹ ≤ a₁ ∧ a₁ < 1 ∧ R0 ≤ Rmin ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
    ∀ R ≥ Rmin, let ν := tickLaw I L a ha
    let q := horizonForm T ν G.root (4*R^2)
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    (∀ j ≥ R0, j < R → ChildPolicyBounds T a ha (Pstar d) j (f.tests j)) →
    RealizedRate q →
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
      f.ActiveGateSupply q T ν R G.step A₀ β := by
  obtain ⟨a₀,half,lt,m₀,go⟩ := motion_of_trace_tiles hd G noLoop holdHalf step f.e lat
    f.tilePrice f.Cv f.K Cg (f.tilePrice_nonneg hd) hCv f.trace_K_nonneg hCg R0
  obtain ⟨M,big⟩ := eventually_atTop.mp (f.trial_fit hd A₀ G.step ha₀ G.step_nonneg fit m₀)
  obtain ⟨M',_,fine⟩ := rScale_between hd m₀
  have low : 2⁻¹ ≤ ENNReal.ofReal a₀ := by
    apply (ENNReal.toReal_le_toReal (by simp) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ a₀)]
    simpa using half
  refine ⟨ENNReal.ofReal a₀,max R0 (max M M'),low,ENNReal.ofReal_lt_one.mpr lt,
    le_max_left ..,?_⟩
  intro a ha near R large ν q prior earlier realized
  have threshold : a₀ ≤ a.toReal := by
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ha) near
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ a₀)] at h
  obtain ⟨rp,sizes⟩ := big R (by omega)
  obtain ⟨Ξ,ms,β,rate,common,run⟩ := go a ha threshold R rp
    (fun j lo hi => childData_of_windowTest_bounds T a ha f.Cv _ f.K j f.g.k₁ f.lattice
      (earlier j lo hi)) prior realized
  refine ⟨Ξ,ms,β,⟨rate,?_,?_⟩,?_⟩
  · intro i N c C P τ cb region ρ r hr
    exact common i N c C P τ cb region ρ r
      ((fine R (by omega)).1.trans ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans hr))
  · intro i x N P U enum n point l b par ok tm
    exact f.gate_motion_of_tiles P point l A₀ b tm ν β lat enum q par ok G.step G.step_nonneg
      (fun row z => by rw [dist_eq_norm]; exact step row z) m₀ (sizes l.1) run
  · intro i x N P U enum n point l b par ok tm
    exact f.active_gate_of_tiles P point l A₀ b tm ν β lat enum q par ok G.step G.step_nonneg
      (fun row z => by rw [dist_eq_norm]; exact step row z) m₀ (sizes l.1) run
end Family

end OuterEntrance
end ORRW.Theorem11.Coupling
