import CoarseHistorySuffix
import TangentLocalMotion

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
namespace OuterEntrance
universe u v
variable {d : ℕ} {I : Type u} {L : Type v} {F : Type*}
local notation "Row" => Rows I L

/-- The mesh-dependent coefficient is fixed before the reinforcement
cutoff. This comparison has the exact stopped history and unread rows of
PolicyOffsetRetryWeak, simultaneously for all horizons in [r²,4R²]. -/
theorem coarse_retry_of_tiles [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e)
    (Q : ℕ) (Cv Kc Cg : ℝ) (hCv : 0 < Cv) (hk : 0 ≤ Kc) (hCg : 0 ≤ Cg)
    (R0 : ℕ) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∃ Rmin : ℕ,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ R ≥ Rmin, let ν := tickLaw I L a ha
    (∀ j ≥ R0, j < R → ChildData T a ha Cv (Pstar d) Kc j) →
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    ∀ (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
      (τ : (Fin (N+1+(hScale (R:ℝ)+1)) → Row) → ℕ),
    ProposalStoppingRule τ → (∀ w, τ w ≤ N+1+(hScale (R:ℝ)+1)) →
    ∀ (region : Set (Cell d)) (r : ℕ), rScale d R ≤ r → 1 ≤ (r:ℝ) →
    (R:ℝ) ≤ (2*(Q:ℝ))*(r:ℝ) → G.step ≤ R → 1 ≤ Real.log R → (hScale r:ℝ) ≤ r →
    (∀ y ∈ region, ‖y‖ ≤ 1.9*R) →
    (∀ v, TraceTiles (absoluteCell P v) {y | y-c ∈ region} (τ v)
      (hScale r) r (Kc*Real.log R)) →
    PolicyOffsetRetryWeak T i R N c C P ν τ region r := by
  let Bp := (Kc+40000*coarseMassCost d Q Kc)/(2*eta d)
  have ep := eta_pos hd
  have hK : 0 ≤ Kc+1 := by linarith
  have hBp : 0 ≤ Bp := by
    have := coarseMassCost_nonneg d Q hk
    unfold Bp
    positivity
  obtain ⟨a₁,half,lt,retry⟩ := outer_potential_retry_suffix G noLoop holdHalf step Bp
    (Kc+1) Cg hBp hK hCg
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp retry
  obtain ⟨m₂,hm₂⟩ := eventually_atTop.mp (readyAt_windows_of_child_estimates e lat hd
    G.step G.step_nonneg step (Kc+1) Cv hK hCv)
  obtain ⟨m₃,widths⟩ := eventually_atTop.mp widths_fit
  obtain ⟨Rmin,scales⟩ := eventually_atTop.mp
    (controller_fresh_radius_range hd R0 (max (max m₁ m₂) (max m₃ 4)))
  refine ⟨a₁,half,lt,max Rmin 1,?_⟩
  intro a ha hn R large ν earlier stages i N c C P τ stop cb region r rlo one mesh
    parent logR short reg tiles σ hs w active _ mass m low high
  have lower := Nat.pow_le_pow_left rlo 2
  obtain ⟨hm,earlierLo,earlierHi⟩ := scales R (by omega) m (lower.trans low) high
  have rp := zero_lt_one.trans_le one
  have Rp : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have price : (Kc+40000*coarseMassCost d Q Kc)*Real.log R ≤ Bp*Real.log m := by
    apply transfer_log rp Rp lower low hBp _ (zero_le_one.trans logR)
    unfold Bp
    rw [div_mul_cancel₀ _ (by positivity)]
  have size : 15*hScale r ≤ freshH m := by
    have op : 1 ≤ r := by exact_mod_cast one
    have pw : (r:ℝ)^(1.5:ℝ) ≤ m := by
      have sq := Real.rpow_le_rpow_of_exponent_le one (show (1.5:ℝ) ≤ 2 by norm_num)
      rw [Real.rpow_two] at sq
      exact sq.trans (by exact_mod_cast low)
    simpa only [max_self] using widths m (by omega) r r op op pw pw
  let D : Set (Cell d) := {y | y-c ∈ region}
  let p := (List.ofFn w).take (σ w)
  have fit : 1.9*R+G.step ≤ 4*(R:ℝ) := by linarith only [parent,Rp]
  have sub : D ⊆ Metric.closedBall c (4*(R:ℝ)) := by
    intro y hy
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (reg _ hy).trans (by linarith only [Rp])
  have ball (y : Cell d) (hy : y-c ∈ region) : dist y c ≤ 4*Q*(r:ℝ) := by
    rw [dist_eq_norm]
    linarith only [mesh,reg _ hy,Rp]
  have stepD : ∀ row z, dist (tick T row z).1 z.1 ≤ G.step := fun row z => by
    rw [dist_eq_norm]
    exact step row z
  have freshBad : (words ν m).real {x | ¬ policyFreshDense T i R N c C P p (Kc+1) x} ≤
      (m:ℝ)^(-1000:ℝ) := by
    have childData := spliceChildAt_of_childData T a ha Cv Kc m (by omega)
      (earlier _ earlierLo earlierHi)
    apply le_trans _ (hm₂ m (by omega) ν childData (policyAt P p).1.2.1)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x fail good
    exact fail (spliceWordGood_of_readyAt T _ _ _ x good)
  have suffixBound := hm₁ m (by omega) a ha hn (stages (m-1) (by omega)).2 i R N c C P p D
    (suffixTerminal τ w (σ w) m) sub (suffixTerminal_stop stop w _ m)
    (suffixTerminal_le τ w _ m)
    (coarse_suffix_certificates P Q τ stop cb region c G.step (1.9*R) r Kc Bp (hScale r) m
      reg stepD fit one hk logR short (hScale_pos rp) size price ball tiles w (σ w) active)
    freshBad
  exact outer_atom_of_suffix i R N c C P ν τ stop cb region (1.9*R) G.step reg stepD fit
    σ (stoppingRule_of_policyOccupationStop R σ hs) w active m mass suffixBound

end OuterEntrance
end ORRW.Theorem11.Coupling
