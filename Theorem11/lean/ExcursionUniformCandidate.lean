import ExcursionUniformBudget
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}

set_option maxHeartbeats 2400000 in
/-- Uniform candidate estimate for a fixed margin ξ. Choose the hole scale
above the common lower bound, then the smoothing scale, then the reinforcement
cutoff and the minimum parent radius. Only chronological block trials remain
as an occupation input. -/
theorem candidateBad_uniform_of_blocks [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (hd : 4 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e)
    (Jstar : ℕ) (Q Kmax Bmax Cmax ξ : ℝ) (hq : 1 ≤ Q) (hx : 0 < ξ) (hx1 : ξ ≤ 1)
    (Cv Kc Cg : ℝ) (hCv : 0 < Cv) (hK : 0 ≤ Kc+1) (hCg : 0 ≤ Cg)
    (R0 : ℕ) (a₀ A κ ε : ℝ) (ha₀ : 0 ≤ a₀) (hA : 0 ≤ A) (hk : 0 < κ) (he : 0 < ε)
    (budget : κ ≤ tubeP d 2 ξ/2) :
    ∃ Lmin : ℝ, 500 ≤ Lmin ∧ ∀ Lh ≥ Lmin, ∀ D : ℝ, 1 ≤ D → 1 ≤ a₀*D^2 →
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∃ Rmin : ℕ,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ (cfg : FineData d) (i : I) (N : ℕ) (c : Cell d) (count : ℕ) (lattice : Set (Cell d))
      (P : CoverPolicy T i cfg.sc.R N c (policyWindowTests cfg.sc.R c Cv Kc count lattice)),
    let R := cfg.sc.R
    let ν := tickLaw I L a ha
    let μ := words ν (N+1+(hScale (R:ℝ)+1))
    let Y := policyPath T i R N c (policyWindowTests R c Cv Kc count lattice) P
    let hist := fun s w => policyHist (N:=N) (I:=I) (L:=L) R w s
    let τ := clock P cfg
    Rmin ≤ R → RingRange cfg Jstar Q Kmax Lh D Bmax Cmax ξ →
    cfg.sc.ξ = ξ → cfg.sc.L = Lh → cfg.sc.D = D → 0 ≤ cfg.sc.t-ξ/2 → cfg.sc.t ≤ 2 →
    lemmaClog a₀ (blockCost d Cv A κ ξ) ≤ cfg.sc.Clog →
    (∀ x, (∃ v : Fin d → ℤ, e.symm x = latticePoint v) → x ∈ cfg.lattice) →
    (∀ j ≥ R0, j < R → ChildData T a ha Cv (Pstar d) Kc j) →
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤ (horizonForm T ν G.root (4*R^2) u : ℝ) ∧
      (horizonForm T ν G.root (4*R^2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
    (∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ),
      StoppedOccupationComparison μ hist Y τ (trialRegion cfg) cfg.sc.r R B →
      ∀ m0, HoleParams d Jstar Lh cfg.sc.r R m0 (tubeP d cfg.sc.t ξ) →
      qHole d Jstar Lh m0 ≤ ε →
      ∀ poles : Finset (Cell d), (∀ p ∈ poles, ‖p‖ ≤ (cfg.sc.t-ξ/2)*R) →
      Nonempty (ChronologicalBlocks cfg μ hist Y τ B a₀ κ poles)) →
    μ.real (candidateBad P cfg) ≤ (R:ℝ)^(-A) := by
  obtain ⟨Lmin,low,holes⟩ := annulus_hole_budget d Jstar hd hx he
  refine ⟨Lmin,low,?_⟩
  intro Lh hl D hD haD
  have lp : 0 ≤ Lh := by linarith
  have hd1 : 1 ≤ d := by omega
  obtain ⟨a₁,half,lt,R₁,cmp⟩ := comparison_uniform_ring hd1 G noLoop holdHalf step e lat
    Jstar Q Kmax Lh D Bmax Cmax ξ (Nat.cast_nonneg _) hq lp hx Cv Kc Cg hCv hK hCg R0
  obtain ⟨R₂,rings⟩ := eventually_atTop.mp (holes Lh hl)
  obtain ⟨R₃,fitL⟩ := eventually_atTop.mp (ring_radius_eventually hd1 Lh ξ lp hx)
  obtain ⟨R₄,fitD⟩ := eventually_atTop.mp (ring_radius_eventually hd1 D 1 (by linarith) one_pos)
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨R₅,lg⟩ := eventually_atTop.mp (logs.eventually_ge_atTop 1)
  obtain ⟨R₆,big⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 5 (6*G.step/ξ)))
  refine ⟨a₁,half,lt,max (max R₁ R₂) (max (max R₃ R₄) (max R₅ R₆)),?_⟩
  intro a ha near cfg i N c count lattice P R ν μ Y hist τ large range xi l dEq inner outer clog
    contains early stages spec supply
  have nonneg : 0 ≤ cfg.sc.t := by linarith
  obtain ⟨_,Ξ,inst,B,stop⟩ := cmp a ha near cfg i N c _ P (by omega) range contains early stages spec
  letI := inst
  have track : StoppedOccupationComparison μ hist Y τ (trialRegion cfg) cfg.sc.r R B := stop
  obtain ⟨eps,m0,q,par⟩ := rings R (by omega)
  obtain ⟨tube,hole⟩ := par cfg.sc.t nonneg outer
  have params : HoleParams d Jstar Lh cfg.sc.r R m0 (tubeP d cfg.sc.t ξ) := by
    rw [range.fine]; exact hole
  have b : max 5 (6*G.step/ξ) ≤ (R:ℝ) := big R (by omega)
  have five := (le_max_left ..).trans b
  have room : 6*G.step ≤ ξ*R := by
    rw [mul_comm ξ]; exact (div_le_iff₀ hx).mp ((le_max_right ..).trans b)
  have width : Lh*(cfg.sc.r:ℝ) ≤ ξ*R := by rw [range.fine]; exact fitL R (by omega)
  have rone : (1:ℝ) ≤ cfg.sc.r := by
    rw [range.fine]
    exact one_le_rScale hd1 (by change (1:ℝ) ≤ R; linarith)
  have scale : 1 ≤ D*cfg.sc.r ∧ D*cfg.sc.r ≤ (R:ℝ) := by
    refine ⟨one_le_mul_of_one_le_of_one_le hD rone,?_⟩
    rw [range.fine]
    simpa only [one_mul] using fitD R (by omega)
  have length : 1 ≤ a₀*(D*cfg.sc.r)^2 := by
    apply haD.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
      (le_mul_of_one_le_right (by linarith) rone) 2) ha₀
  have price := (tube_uniform_in_annulus d hx nonneg outer).1
  refine candidateBad_of_chronological cfg T i N c Cv Kc count lattice P μ B hd G.step
    G.step_nonneg (fun row z => by rw [dist_eq_norm]; exact step row z)
    (by rw [xi]; exact room) ?_ a₀ A κ ha₀ hA hCv.le hk five (lg R (by omega))
    (by rw [dEq]; exact scale) (by rwa [xi]) outer (by rwa [xi]) (by rwa [xi])
    (by rwa [dEq]) (by rwa [xi]) Jstar m0 (by exact_mod_cast range.card)
    (by rwa [xi]) (by rw [l,xi]; exact params) (by rw [xi]; exact eps)
    (by rw [xi]; linarith only [price,budget]) track ?_
  · intro u hu
    rw [l,xi]
    have centre := range.centres u hu
    rw [xi] at centre
    dsimp only [R] at width
    linarith only [centre,width]
  · intro poles polar
    rw [xi] at polar
    exact supply Ξ B track m0 params q poles polar

end OuterEntrance
end ORRW.Theorem11.Coupling
