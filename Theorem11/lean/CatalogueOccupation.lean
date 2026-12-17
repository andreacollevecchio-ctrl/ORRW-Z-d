import CatalogueBlockInputs
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
namespace OuterEntrance.Family

set_option maxHeartbeats 2800000 in
/-- One cutoff for all tagged candidates. The hole lower bound is fixed
before D, Clog, K, and even the lattice coordinates of the family. -/
theorem catalogue_occupation [Fintype F] (g : Mesh d) (hd : 4 ≤ d)
    (a₀ κ ε : ℝ) (ha₀ : 0 ≤ a₀) (hk : 0 < κ) (he : 0 < ε)
    (budget : κ ≤ tubeP d 2 g.ξ/2) :
    ∃ Lmin : ℝ, 500 ≤ Lmin ∧ ∀ f : Family d, f.g = g → f.Calibrated Lmin a₀ κ →
    ∀ {T : Table (Cell d) I L} (G : Geometry F T),
    (∀ i l, T i l ≠ some (0,i)) →
    (∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none}) →
    (∀ row z, ‖(tick T row z).1-z.1‖ ≤ G.step) → TableInLattice T f.e →
    ∀ (R0 : ℕ) (Cg : ℝ), 0 ≤ Cg →
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ᶠ R : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    let ν := tickLaw I L a ha
    (∀ j ≥ R0, j < R → ChildPolicyBounds T a ha (Pstar d) j (f.tests j)) →
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤ (horizonForm T ν G.root (4*R^2) u : ℝ) ∧
      (horizonForm T ν G.root (4*R^2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
    ∀ (i : I) (N : ℕ) (x : Cell d) (P : CoverPolicy T i R N x (f.tests R x))
      (U : Finset (Cell d)) (cfg : FineData d), cfg ∈ f.catalogue R x U →
      let μ := iid ν (N+1+(hScale (R:ℝ)+1))
      f.BlockInput P μ cfg a₀ κ ε →
      μ.real (candidateBad P cfg) ≤ (R:ℝ)^(-f.target) := by
  obtain ⟨Lmin,low,holes⟩ := annulus_hole_budget d g.holes hd g.pos he
  refine ⟨Lmin,low,?_⟩
  intro f grid fit T G noLoop holdHalf step lat R0 Cg hCg
  subst g
  have hx := f.g.pos
  have hx1 : f.g.ξ ≤ 1 := by linarith [f.g.xi_le,f.g.delta_le]
  have hd1 : 1 ≤ d := by omega
  have q1 : (2:ℝ) ≤ f.g.Q := by exact_mod_cast f.g.q
  obtain ⟨a₁,half,lt,R₁,cmp⟩ := comparison_uniform_ring hd1 G noLoop holdHalf step f.e lat
    f.g.holes (2*f.g.Q) f.K f.Lh f.D f.bandCost f.Clog f.g.ξ (Nat.cast_nonneg _)
    (by linarith) (zero_le_one.trans f.l) hx f.Cv f.K Cg fit.cvPos
    (by linarith [f.k_nonneg]) hCg R0
  have hA : 0 ≤ f.target := by unfold target exponent Pstar; positivity
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨a₁,half,lt,?_⟩
  filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop f.g.Q,
    holes f.Lh fit.holes, ring_radius_eventually hd1 f.Lh f.g.ξ (zero_le_one.trans f.l) hx,
    ring_radius_eventually hd1 f.D 1 f.smooth.le one_pos, logs.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 5 (6*G.step/f.g.ξ))]
    with R large coarse holeData width upper lg big
  intro a ha near ν earlier stages spec i N x P U cfg mem μ blocks
  have range := f.ring coarse mem
  obtain ⟨tag,S,size,rfl⟩ := f.member mem
  let cfg := f.candidate R x tag S
  have early (j) (hj : R0 ≤ j) (jr : j < R) : ChildData T a ha f.Cv (Pstar d) f.K j :=
    childData_of_windowTest_bounds T a ha f.Cv _ f.K j f.g.k₁ f.lattice (earlier j hj jr)
  obtain ⟨_,Ξ,inst,B,stop⟩ := cmp a ha near cfg i N x _ P large range
    (fun _ h => h) early stages spec
  letI := inst
  have lo : 1.18 ≤ cfg.sc.t := (f.g.range tag).1
  have hi : cfg.sc.t ≤ 1.35 := (f.g.range tag).2
  have nn : 0 ≤ cfg.sc.t := by linarith
  have two : cfg.sc.t ≤ 2 := by linarith
  obtain ⟨eps,m0,q,par⟩ := holeData
  obtain ⟨tube,hole⟩ := par cfg.sc.t nn two
  have b : max 5 (6*G.step/f.g.ξ) ≤ (R:ℝ) := big
  have five := (le_max_left ..).trans b
  have room : 6*G.step ≤ f.g.ξ*R := by
    rw [mul_comm f.g.ξ]; exact (div_le_iff₀ hx).mp ((le_max_right ..).trans b)
  have rone := one_le_rScale hd1 (show (1:ℝ) ≤ R by linarith)
  have scale : 1 ≤ f.D*rScale d R ∧ f.D*rScale d R ≤ (R:ℝ) :=
    ⟨one_le_mul_of_one_le_of_one_le fit.smooth rone,by simpa only [one_mul] using upper⟩
  have length : 1 ≤ a₀*(f.D*rScale d R)^2 := fit.length.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f.smooth.le
      (le_mul_of_one_le_right f.smooth.le rone) 2) ha₀)
  have price := (tube_uniform_in_annulus d hx nn two).1
  refine candidateBad_of_chronological cfg T i N x f.Cv f.K f.g.k₁ f.lattice P μ B hd G.step
    G.step_nonneg (fun row z => by rw [dist_eq_norm]; exact step row z) room ?_
    a₀ f.target κ ha₀ hA f.cv hk five lg scale ?_ two hx hx1 length fit.threshold
    f.g.holes m0 (f.centre_card R x tag S size) tube hole eps ?_ stop
    (blocks Ξ B stop m0 hole q)
  · intro u hu
    have h : ‖u‖ ≤ (cfg.sc.t-2*f.g.ξ)*R := range.centres u hu
    change ‖u‖ + f.Lh*rScale d R ≤ (cfg.sc.t-f.g.ξ)*R
    linarith only [h,width]
  · change 0 ≤ cfg.sc.t - f.g.ξ/2
    linarith
  · change κ ≤ tubeP d cfg.sc.t f.g.ξ/2
    linarith only [price,budget]

end OuterEntrance.Family
end ORRW.Theorem11.Coupling
