import FineBandRetry
import FineSwitchScale
import TangentLocalMotion
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

namespace Family
variable {d : ℕ} {I L F : Type*} [MeasurableSpace L] (f : Family d)

/-- Both continuations use the motion selected for the gates. The comparison
clock is the catalogue clock, and its holes are the tracked slots. -/
def PairedMotion (T : Table (Cell d) I L) (ν : Measure (Rows I L))
    (R : ℕ) {Ξ : Type} [MeasurableSpace Ξ] (β : OccupationBrownian d Ξ) : Prop :=
  ∀ (i : I) (N : ℕ) (x : Cell d) (P : CoverPolicy T i R N x (f.tests R x))
    (tag : f.g.Tag) (S : Finset (Cell d)), S.card ≤ f.g.holes →
    let cfg := f.candidate R x tag S
    let cmp := StoppedOccupationComparison (iid ν (N+1+(hScale (R:ℝ)+1)))
      (fun s w => policyHist R w s) (policyPath T i R N x (f.tests R x) P) (clock P cfg)
    cmp (excRegion cfg.centres (f.g.theta tag) f.g.ξ (rScale d R) R) (rScale d R) R β ∧
    cmp (excRegion cfg.centres (f.g.theta tag) f.g.δ (rScale d R) R) (bandStart R) R β

variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSingletonClass L]

set_option maxHeartbeats 3600000 in
/-- Uniform in the tag, the list, the starting atom and the realization.
The fast annulus test starts at r² and the ordinary test at ⌈R^.75⌉². -/
theorem paired_motion (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (lat : TableInLattice T f.e) (hCv : 0 < f.Cv)
    (R0 : ℕ) (Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ≥0∞, a₁ < 1 ∧ ∀ᶠ R : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
    let ν := tickLaw I L a ha
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    (∀ j ≥ R0, j < R → ChildPolicyBounds T a ha (Pstar d) j (f.tests j)) →
    ∀ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
      CommonMotion T ν R G.step ((rScale d R)^2) β → f.PairedMotion T ν R β := by
  have q1 : (2:ℝ) ≤ f.g.Q := by exact_mod_cast f.g.q
  obtain ⟨Bp,bp,bud⟩ := ringBudget_eventually hd G.step f.g.holes (2*f.g.Q) f.K f.Lh f.D
    f.bandCost f.Clog f.g.ξ G.step_nonneg (Nat.cast_nonneg _) (by linarith)
    (zero_le_one.trans f.l) f.g.pos
  have hk : 0 ≤ f.K+1 := by linarith [f.k_nonneg]
  obtain ⟨u,half,lt,R₁,retry⟩ := offsetRetryWeak_of_certified_potential hd G noLoop holdHalf
    step f.e lat Bp f.Cv f.K Cg bp hCv hk hCg R0
  obtain ⟨v,_,lt',R₂,long⟩ := band_retry hd G noLoop holdHalf step f.e lat Bp f.Cv f.K Cg
    bp hCv hk hCg R0
  obtain ⟨m₁,narrow⟩ := eventually_atTop.mp (tile_budget 4 0.02 (by norm_num))
  obtain ⟨m₂,wide⟩ := eventually_atTop.mp (tile_budget 4 (2/75) (by norm_num))
  obtain ⟨R₃,_,sizes⟩ := rScale_between hd (max m₁ m₂)
  refine ⟨ENNReal.ofReal (max u v), ENNReal.ofReal_lt_one.mpr (max_lt lt lt'),?_⟩
  filter_upwards [bud,eventually_ge_atTop R₁,eventually_ge_atTop R₂,eventually_ge_atTop R₃,
    eventually_ge_atTop f.g.Q, tendsto_natCast_atTop_atTop.eventually_ge_atTop G.step]
      with R budget big₁ big₂ big₃ coarse large
  intro a ha near ν prior earlier Ξ ms β common i N x P tag S sz cfg cmp
  have rp : 1 ≤ R := by have := f.g.q; omega
  have threshold : max u v ≤ a.toReal := by
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ha) near
    rwa [ENNReal.toReal_ofReal (show 0 ≤ max u v by linarith [le_max_left u v])] at h
  have early (j) (hj : R0 ≤ j) (jr : j < R) : ChildData T a ha f.Cv (Pstar d) f.K j :=
    childData_of_windowTest_bounds T a ha f.Cv _ f.K j f.g.k₁ f.lattice (earlier j hj jr)
  have range := f.ring coarse (f.mem_catalogue R x S tag S (Finset.Subset.refl S) sz)
  obtain ⟨b,fit⟩ := budget cfg rfl range x
  have h := b.ring
  have one : 1 ≤ cfg.sc.r := Nat.cast_pos.mp h.rpos
  have huge : max m₁ m₂ ≤ cfg.sc.r^2 :=
    (sizes R big₃).1.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  have switch : cfg.sc.r^2 ≤ bandStart R^2 := Nat.pow_le_pow_left (bandStart_range hd rp).1 2
  have stepD : ∀ row z, dist (tick T row z).1 z.1 ≤ G.step := fun row z => by
    rw [dist_eq_norm]; exact step row z
  have lattice := absoluteCell_lattice P cfg f.e lat (fun _ h => h)
  have cb (w) : clock P cfg w ≤ N+1+(hScale (R:ℝ)+1) := by
    have z := (clock_le_policyHorizon P cfg w).trans
      (policyHorizon_le T i R N x _ P w)
    omega
  have room : (cfg.sc.t+cfg.δ)*R + G.step ≤ 4*(R:ℝ) := by
    have bound : cfg.sc.t+cfg.δ ≤ 3 := by
      change f.g.theta tag+f.g.δ ≤ 3
      linarith [(f.g.range tag).2,f.g.delta_le]
    linarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) R),
      show G.step ≤ (R:ℝ) from large]
  constructor
  · apply common i N x _ P _ cb _ ((cfg.sc.t+cfg.sc.ξ)*R) _ le_rfl
      (fun _ a => by simpa only [Metric.mem_closedBall,dist_zero_right] using a.1) fit
    have short (m : ℕ) (lo : cfg.sc.r^2 ≤ m) (_hi : m ≤ 4*R^2) :
        15*max (hScale cfg.sc.r) (cfg.test cfg.coarse x).S.h' ≤ freshH m := by
      rw [show max _ _ = hScale cfg.sc.r from ringWidth_eq cfg x b.lower range.upper]
      have up := hScale_le_of_sq_le one lo
      have tile := narrow m ((le_max_left ..).trans (huge.trans lo))
      exact_mod_cast (show (15:ℝ)*hScale cfg.sc.r ≤ (freshH m:ℝ) by linarith only [up,tile])
    exact retry a ha ((le_max_left ..).trans threshold) cfg i N x _ P (5*cfg.sc.ξ)
      (cfg.test cfg.coarse x).S.h' big₁ b.lower early prior (.inr ⟨rfl,rfl⟩) short
      h.hInner h.hOut h.pr h.ps h.rpos (by linarith [h.ξnn]) (by linarith [h.ξnn])
      h.childFit fit lattice (certifiedPotential_of_ring cfg P b bp stepD lattice _ _)
  · apply common i N x _ P _ cb _ ((cfg.sc.t+cfg.δ)*R) _ switch
      (fun _ a => by simpa only [Metric.mem_closedBall,dist_zero_right] using a.1) room
    have sg : 1 ≤ cfg.coarse := one.trans h.coarse_ge
    have tall (m : ℕ) (lo : bandStart R^2 ≤ m) (_hi : m ≤ 4*R^2) :
        15*max (hScale cfg.sc.r) (hScale cfg.coarse) ≤ freshH m := by
      rw [max_eq_right (hScale_mono (Nat.cast_nonneg _) (Nat.cast_le.mpr h.coarse_ge))]
      have up := hScale_le_wide (s:=cfg.coarse) (R:=R) (by exact_mod_cast sg)
        (Nat.cast_le.mpr range.upper) ((bandStart_lower R).trans (Nat.cast_le.mpr lo))
      have tile := wide m ((le_max_right ..).trans (huge.trans (switch.trans lo)))
      exact_mod_cast (show (15:ℝ)*hScale cfg.coarse ≤ (freshH m:ℝ) by linarith only [up,tile])
    exact long a ha ((le_max_right ..).trans threshold) cfg i N x _ P (4*cfg.δ)
      (hScale cfg.coarse) _ _ _ big₂ b.lower early prior (.inl ⟨rfl,rfl⟩) switch tall h.hInner
      (hScale_pos (by exact_mod_cast sg)) h.pr h.ps h.rpos
      (by change 2*f.g.ξ ≤ 4*f.g.δ; linarith [f.g.xi_le,f.g.pos])
      (by change f.g.δ ≤ 4*f.g.δ; linarith [f.g.delta_pos])
      h.childFit room lattice b

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
