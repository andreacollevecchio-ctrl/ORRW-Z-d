import OuterCertifiedRetry

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
namespace OuterEntrance
universe u v
variable {d : ℕ} {I : Type u} {L : Type v} {F : Type*}
local notation "Row" => Rows I L

/-- Exactly the marked-fresh input of comparison_at_fine_clock. The only new
marked analytic hypothesis is CertifiedPotentialBound. Earlier child data
and Green/splice stages give the fresh estimate. No parent-scale relaxation
or uncappedness assumption is used at retry starts. -/
theorem offsetRetryWeak_of_certified_potential [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e)
    (Bp Cv Kc Cg : ℝ) (hBp : 0 ≤ Bp) (hCv : 0 < Cv) (hK : 0 ≤ Kc+1) (hCg : 0 ≤ Cg)
    (R0 : ℕ) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∃ Rmin : ℕ,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ (cfg : FineData d) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
      (P : CoverPolicy T i cfg.sc.R N c C) (width : ℝ) (hOuter : ℕ),
    let R := cfg.sc.R
    let ν := tickLaw I L a ha
    Rmin ≤ R → (rScale d (R:ℝ))^2 ≤ cfg.sc.r^2 →
    (∀ j ≥ R0, j < R → ChildData T a ha Cv (Pstar d) Kc j) →
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    ((width = 4*cfg.δ ∧ hOuter = (cfg.test cfg.coarse c).S.h) ∨
      (width = 5*cfg.sc.ξ ∧ hOuter = (cfg.test cfg.coarse c).S.h')) →
    (∀ m, cfg.sc.r^2 ≤ m → m ≤ 4*R^2 → 15*max (hScale cfg.sc.r) hOuter ≤ freshH m) →
    0 < hScale cfg.sc.r → 0 < hOuter →
    (3/4:ℝ) ≤ relaxedFraction cfg.sc.r → (3/4:ℝ) ≤ relaxedFraction cfg.coarse →
    0 < (cfg.sc.r:ℝ) → 2*cfg.sc.ξ ≤ width → cfg.sc.ξ ≤ width →
    (hScale cfg.sc.r : ℝ)*G.step + (cfg.sc.r:ℝ)/100 ≤ 4*cfg.sc.r →
    (cfg.sc.t+cfg.sc.ξ)*R + G.step ≤ 4*(R:ℝ) →
    (∀ w j, absoluteCell P w j ∈ cfg.lattice) →
    CertifiedPotentialBound cfg P Bp width hOuter →
    PolicyOffsetRetryWeak T i R N c C P ν (clock P cfg)
      (excRegion cfg.centres cfg.sc.t cfg.sc.ξ cfg.sc.r R) cfg.sc.r := by
  obtain ⟨a₁, half, lt, retry⟩ := outer_potential_retry_suffix G noLoop holdHalf step Bp (Kc+1) Cg hBp hK hCg
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 retry
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 (readyAt_windows_of_child_estimates e lat hd G.step G.step_nonneg step
    (Kc+1) Cv hK hCv)
  obtain ⟨Rmin, scales⟩ := eventually_atTop.1 (controller_fresh_radius_range hd R0 (max m₁ (max 4 m₂)))
  refine ⟨a₁,half,lt,Rmin,?_⟩
  intro a ha hn cfg i N c C P width hOuter R ν large rlo earlier stages kind fit hInner hOut
    pr ps rpos lw rwid child parent lattice pot σ hs w active entry mass m low high
  obtain ⟨hm, earlierLo, earlierHi⟩ := scales R large m (rlo.trans low) high
  have m1 : m₁ ≤ m := (le_max_left ..).trans hm
  have m2 : m₂ ≤ m := (le_max_right ..).trans ((le_max_right ..).trans hm)
  have m4 : 4 ≤ m := (le_max_left ..).trans ((le_max_right ..).trans hm)
  have Gr := (stages (m-1) ((Nat.sub_le ..).trans high)).2
  let region := excRegion cfg.centres cfg.sc.t cfg.sc.ξ cfg.sc.r R
  let D : Set (Cell d) := {y | y-c ∈ region}
  let ρ := (cfg.sc.t+cfg.sc.ξ)*R
  let p := (List.ofFn w).take (σ w)
  have reg : ∀ y ∈ region, ‖y‖ ≤ ρ := fun y hy => by
    exact (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy.1)
  have sub : D ⊆ Metric.closedBall c (4*(R:ℝ)) := by
    intro y hy
    rw [Metric.mem_closedBall,dist_eq_norm]
    have norm := reg _ hy
    change ρ + G.step ≤ 4*(R:ℝ) at parent
    linarith [G.step_nonneg]
  have stepD : ∀ row z, dist (tick T row z).1 z.1 ≤ G.step := fun row z => by
    rw [dist_eq_norm]
    exact step row z
  have cb (z) : clock P cfg z ≤ N+1+(hScale (R:ℝ)+1) := by
    have h := (clock_le_policyHorizon P cfg z).trans (policyHorizon_le T i R N c C P z)
    omega
  have freshBad : (words ν m).real {x | ¬ policyFreshDense T i R N c C P p (Kc+1) x} ≤
      (m:ℝ)^(-1000:ℝ) := by
    have childData := spliceChildAt_of_childData T a ha Cv Kc m m4 (earlier _ earlierLo earlierHi)
    apply le_trans _ (hm₂ m m2 ν childData (policyAt P p).1.2.1)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x fail good
    exact fail (spliceWordGood_of_readyAt T _ _ _ x good)
  have suffixBound := hm₁ m m1 a ha hn Gr i R N c C P p D
    (suffixTerminal (clock P cfg) w (σ w) m) sub
    (suffixTerminal_stop (stoppingRule P cfg) w _ m) (suffixTerminal_le (clock P cfg) w _ m)
    (outer_suffix_certificates cfg P Bp width G.step hOuter m kind (fit m low high) hInner hOut pr ps
      rpos lw rwid G.step_nonneg stepD child parent lattice pot low high σ hs w active)
    freshBad
  exact outer_atom_of_suffix i R N c C P ν (clock P cfg) (stoppingRule P cfg) cb region ρ G.step reg
    stepD parent σ (stoppingRule_of_policyOccupationStop R σ hs) w active m mass suffixBound

end OuterEntrance
end ORRW.Theorem11.Coupling
