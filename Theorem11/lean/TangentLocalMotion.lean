import TangentAtomMotion
import TangentTraceSuffix
import FixedRateControllerInduction
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

open ORRW.InnerHitContinuation
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]


/-- An offset comparison on a later region can use the very same
Brownian realization. In particular, the continuation need not transport
a joint law between different Brownian sample spaces. -/
def CommonMotion (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (R : ℕ)
    (J : ℝ) (m₀ : ℕ) {Ξ : Type} [MeasurableSpace Ξ] (β : OccupationBrownian d Ξ) : Prop :=
  ∀ (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (τ : (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L) → ℕ),
    (∀ v, τ v ≤ N+1+(hScale (R:ℝ)+1)) →
  ∀ (region : Set (Cell d)) (ρ : ℝ) (r : ℕ), m₀ ≤ r^2 →
    (∀ y ∈ region, ‖y‖ ≤ ρ) → ρ+J ≤ 4*(R:ℝ) →
    PolicyOffsetRetryWeak T i R N c C P ν τ region r →
    StoppedOccupationComparison (words ν (N+1+(hScale (R:ℝ)+1)))
      (fun s w => policyHist R w s) (policyPath T i R N c C P) τ region r R β

/-- The same motion works at every eligible atom. The radial bound here is in
parent-centred coordinates. The trace uses absolute cells. -/
def TiledMotion (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (R : ℕ)
    (J Bp K : ℝ) (m₀ : ℕ) {Ξ : Type} [MeasurableSpace Ξ] (β : OccupationBrownian d Ξ) : Prop :=
  ∀ (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (τ : (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L) → ℕ), ProposalStoppingRule τ →
    (∀ v, τ v ≤ N+1+(hScale (R:ℝ)+1)) →
  ∀ (region : Set (Cell d)) (z : Cell d) (ρ r : ℝ) (h m : ℕ),
    m₀ ≤ m → m ≤ 4*R^2 → (∀ y ∈ region, ‖y‖ ≤ ρ) → ρ+J ≤ 4*(R:ℝ) →
    1 ≤ r → 1 ≤ Real.log R → (h:ℝ) ≤ r → 0 < h → 15*h ≤ freshH m →
    (K+40000*ballCost d K)*Real.log R ≤ Bp*Real.log m →
    (∀ y : Cell d, y-c ∈ region → dist y z ≤ 16*r) →
    (∀ v, TraceTiles (absoluteCell P v) {y | y-c ∈ region} (τ v) h r (K*Real.log R)) →
  ∀ σ, ProposalStoppingRule σ → ∀ w, σ w < τ w →
    words ν (N+1+(hScale (R:ℝ)+1)) (histAtom σ w) ≠ 0 →
    AtomRetry P ν τ region σ w m ∧ AtomTrack P ν τ region σ w m β

set_option maxHeartbeats 2200000 in
/-- Fix the retry price before the scale, reinforcement, stop and region.
Only the earlier child radius floor(√m/20) is used at a given horizon. -/
theorem motion_of_trace_tiles [Fintype F] (hd : 1 ≤ d) {T : Table (Cell d) I L}
    (G : Geometry F T) (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e)
    (Bp Cv K Cg : ℝ) (hBp : 0 ≤ Bp) (hCv : 0 < Cv) (hK : 0 ≤ K) (hCg : 0 ≤ Cg)
    (R0 : ℕ) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∃ m₀ : ℕ,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ R : ℕ, 0 < R → let ν := tickLaw I L a ha
    (∀ j ≥ R0, j < R → ChildData T a ha Cv (Pstar d) K j) →
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    RealizedRate (horizonForm T ν G.root (4*R^2)) →
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
      β.rate = horizonForm T ν G.root (4*R^2) ∧
      CommonMotion T ν R G.step m₀ β ∧ TiledMotion T ν R G.step Bp K m₀ β := by
  have hk : 0 ≤ K+1 := by linarith
  obtain ⟨a₁,half,lt,retry⟩ := outer_potential_retry_suffix G noLoop holdHalf step Bp (K+1) Cg hBp hk hCg
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp retry
  obtain ⟨m₂,hm₂⟩ := eventually_atTop.mp (readyAt_windows_of_child_estimates e lat hd G.step
    G.step_nonneg step (K+1) Cv hk hCv)
  obtain ⟨m₃,compare⟩ := motion_for_atoms G
  obtain ⟨m₄,childLo⟩ := eventually_atTop.mp (eventually_freshB_ge R0)
  refine ⟨a₁,half,lt,max (max m₁ m₂) (max m₃ (max m₄ 4)),?_⟩
  intro a ha low R pos ν earlier stages realized
  have weak : 2⁻¹ ≤ a := by
    apply (ENNReal.toReal_le_toReal (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top ha)).mp
    simpa using half.trans low
  obtain ⟨_,_,motion,eq⟩ := realized
  have spec := motion.spectrum
  rw [eq] at spec
  obtain ⟨Ξ,ms,β,rate,go⟩ := compare a ha weak R
    (splices_of_stages T ν _ (fun j hj => (stages j hj).1)) spec
  refine ⟨Ξ,ms,β,rate,?_,?_⟩
  · intro i N c C P τ cb region ρ r large reg fit weakRetry σ hs w active mem _ mass m lo hi
    exact go i N c C P τ cb region ρ G.step reg
      (fun row s => by rw [dist_eq_norm]; exact step row s) fit σ
      (stoppingRule_of_policyOccupationStop R σ hs) w active mass m (by omega) hi
      (weakRetry σ hs w active mem mass m lo hi)
  intro i N c C P τ stop cb region z ρ r h m big hi reg fit hr hv hw hp size price ball tiles
    σ rule w active mass
  have stepD : ∀ row s, dist (tick T row s).1 s.1 ≤ G.step := fun row s => by
    rw [dist_eq_norm]; exact step row s
  suffices bound : AtomRetry P ν τ region σ w m from
    ⟨bound,go i N c C P τ cb region ρ G.step reg stepD fit σ rule w active mass m (by omega) hi bound⟩
  have childHi : freshB m < R := by
    have hreal : (m:ℝ) ≤ (2*(R:ℝ))^2 := by
      have hh : (m:ℝ) ≤ 4*(R:ℝ)^2 := by exact_mod_cast hi
      nlinarith only [hh]
    have root := Real.sqrt_le_sqrt hreal
    rw [Real.sqrt_sq (by positivity)] at root
    have Rpos : (0:ℝ) < R := by exact_mod_cast pos
    exact_mod_cast (show (freshB m:ℝ) < R by linarith only [freshB_le_sqrt m,root,Rpos])
  let D : Set (Cell d) := {y | y-c ∈ region}
  let p := (List.ofFn w).take (σ w)
  have sub : D ⊆ Metric.closedBall c (4*(R:ℝ)) := by
    intro y hy
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (reg _ hy).trans (by linarith only [fit,G.step_nonneg])
  have freshBad : (words ν m).real {x | ¬ policyFreshDense T i R N c C P p (K+1) x} ≤
      (m:ℝ)^(-1000:ℝ) := by
    have childData := spliceChildAt_of_childData T a ha Cv K m (by omega)
      (earlier _ (childLo m (by omega)) childHi)
    apply le_trans _ (hm₂ m (by omega) ν childData (policyAt P p).1.2.1)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x fail good
    exact fail (spliceWordGood_of_readyAt T _ _ _ x good)
  have suffixBound := hm₁ m (by omega) a ha low (stages (m-1) (by omega)).2 i R N c C P p D
    (suffixTerminal τ w (σ w) m) sub
    (suffixTerminal_stop stop w _ m) (suffixTerminal_le τ w _ m)
    (trace_suffix_certificates P τ stop cb region z G.step ρ r K Bp h m reg stepD fit
      hr hK hv hw hp size price ball tiles w (σ w) active) freshBad
  exact outer_atom_of_suffix i R N c C P ν τ stop cb region ρ G.step reg stepD fit
    σ rule w active m mass suffixBound

end OuterEntrance
end ORRW.Theorem11.Coupling
