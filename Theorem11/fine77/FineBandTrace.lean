import OuterRingScales
import OuterRetryExport

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d)
local notation "Row" => Rows I L
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "Y" => policyPath T i R N c C P

/-- The fine pole stays inside the original shell. The historical trace
may use the full ordinary band, independently of the fast test width. -/
theorem band_trace_bound {J Jstar Q Bp : ℝ}
    (budget : RingBudget F c J Jstar Q Bp) (eqR : F.sc.R = R)
    (hBp : 0 ≤ Bp) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (w : Word) (lat : ∀ j, absoluteCell P w j ∈ F.lattice)
    {width : ℝ} {hOuter first last n m : ℕ} (low : F.sc.r^2 ≤ m)
    (live : n < clock P F w) (cert : certified P F w width hOuter first last n)
    (A : Finset (Cell d)) (seen : ∀ u ∈ A, ∃ j ≤ n, Y w j = u)
    (region : ∀ u ∈ A, u ∈ excRegion F.centres F.sc.t F.δ F.sc.r F.sc.R) :
    potentialAt A (Y w n) ≤ Bp*Real.log m := by
  have hyp : RingHyp F c R J (F.K*Real.log F.sc.R) := eqR ▸ budget.ring
  have five := fun u hu => (region u hu).2
  have outer : ∀ u ∈ A, ‖u‖ ≤ (F.sc.t+4*F.δ)*F.sc.R := by
    intro u hu
    have h := (region u hu).1
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (add_le_add_left (show F.δ ≤ 4*F.δ by linarith [budget.shell,budget.gap]) _) (Nat.cast_nonneg _))
  have r1 : (1:ℝ) ≤ F.sc.r := by exact_mod_cast Nat.one_le_of_lt (Nat.cast_pos.mp hyp.rpos)
  have cost : holeMass F c (F.K*Real.log F.sc.R) ≤
      ringCoefficient F Jstar * (F.sc.r:ℝ)^2 * Real.log F.sc.R := by
    apply (holeMass_le F c budget.card hyp.Lnn hyp.Kb_nn (le_refl (F.K*Real.log F.sc.R))
      r1 budget.logR budget.width).trans
    exact le_of_eq (by unfold ringCoefficient; ring)
  have lg : 0 ≤ Real.log F.sc.R := by linarith [budget.logR]
  obtain ⟨a,_,an,inner|band⟩ := cert
  · obtain ⟨tracked,_,lastFine,rel⟩ := inner
    have gap := fine_certificate_gap P F hyp step w a n an lastFine tracked
    have g := mul_pos budget.gap budget.rp
    have pole : ‖Y w n‖ ≤ (F.sc.t-F.sc.ξ/2)*F.sc.R := by linarith only [gap,g]
    have loc := local_bound_of_certificate P F w _ n live rel A seen
      (b:=(F.sc.r:ℝ)/200) (by change (F.sc.r:ℝ)/200 < (1/100:ℝ)*F.sc.r; linarith [hyp.rpos])
    apply (fine_potential_live_hole P F hyp w n live step lat A seen five outer _ pole
      (div_pos hyp.rpos (by norm_num : (0:ℝ)<200)) g gap budget.smooth (F.K*Real.log F.sc.R) ?_).trans
    · exact (fineCost_bound hyp.rpos budget.rp budget.gap _ _ _ _ _ _ _ cost).trans
        (transfer_log hyp.rpos budget.rp budget.lower low hBp budget.fine lg)
    · refine le_trans (potentialAt_mono _ _ _ ?_) (loc.trans hyp.Kb_fine)
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1,hu.2.le⟩
  · obtain ⟨_,_,_,rel⟩ := band
    have rs : (F.sc.r:ℝ) ≤ F.coarse := by exact_mod_cast hyp.coarse_ge
    have sp := hyp.rpos.trans_le rs
    have loc := local_bound_of_certificate P F w _ n live rel A seen
      (b:=(F.coarse:ℝ)/200) (by change (F.coarse:ℝ)/200 < (1/100:ℝ)*F.coarse; linarith)
    have hn : 0 ≤ ringCoefficient F Jstar := by
      have := (Nat.cast_nonneg _).trans budget.card
      have := hyp.Lnn
      have := budget.k
      unfold ringCoefficient
      positivity
    apply (coarse_potential_live_hole P F hyp w n live step lat A seen five outer (Y w n)
      (div_pos sp (by norm_num : (0:ℝ)<200)) _ (loc.trans hyp.Kb_coarse)).trans
    exact (coarseCost_bound hyp.rpos.le rs sp _ _ _ _ _ _ _ cost hn lg budget.ratio
      budget.scale budget.rp.le budget.count budget.band).trans
      (transfer_log hyp.rpos budget.rp budget.lower low hBp budget.coarse lg)

/-- All completed physical windows have the certified count; translating the
certificate to suffix coordinates does not change it. -/
theorem band_suffix_certificates {T : Table (Cell d) I L} {i : I} {N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (cfg : FineData d)
    (P : CoverPolicy T i cfg.sc.R N c C) (Bp width J : ℝ) (hOuter m : ℕ)
    (kind : (width = 4*cfg.δ ∧ hOuter = (cfg.test cfg.coarse c).S.h) ∨
      (width = 5*cfg.sc.ξ ∧ hOuter = (cfg.test cfg.coarse c).S.h'))
    (fit : 15*max (hScale cfg.sc.r) hOuter ≤ freshH m)
    (hInner : 0 < hScale cfg.sc.r) (hOut : 0 < hOuter)
    (pr : (3/4:ℝ) ≤ relaxedFraction cfg.sc.r) (ps : (3/4:ℝ) ≤ relaxedFraction cfg.coarse)
    (rpos : 0 < (cfg.sc.r:ℝ)) (leftWidth : 2*cfg.sc.ξ ≤ width) (rightWidth : cfg.δ ≤ width)
    (Jpos : 0 ≤ J) (step : ∀ (row : Row) z, dist (tick T row z).1 z.1 ≤ J)
    (childFit : (hScale cfg.sc.r : ℝ)*J + (cfg.sc.r:ℝ)/100 ≤ 4*cfg.sc.r)
    (parentFit : (cfg.sc.t+cfg.δ)*cfg.sc.R + J ≤ 4*(cfg.sc.R:ℝ))
    (lat : ∀ w j, absoluteCell P w j ∈ cfg.lattice)
    {Jstar Q : ℝ} (budget : RingBudget cfg c J Jstar Q Bp) (hBp : 0 ≤ Bp)
    (lo : cfg.sc.r^2 ≤ m)
    (σ : (Fin (N+1+(hScale (cfg.sc.R:ℝ)+1)) → Row) → ℕ)
    (hs : occupationStop (fun s w => policyHist cfg.sc.R w s) σ)
    (w : Fin (N+1+(hScale (cfg.sc.R:ℝ)+1)) → Row)
    (active : σ w < clock P cfg w) :
    let R := cfg.sc.R
    let region := excRegion cfg.centres cfg.sc.t cfg.δ cfg.sc.r R
    let D : Set (Cell d) := {y | y-c ∈ region}
    let p := (List.ofFn w).take (σ w)
    let kill := policyRegionKill T (policyAt P p).1 D (suffixTerminal (clock P cfg) w (σ w) m)
    ∀ x j, j+freshH m ≤ kill x →
      ∃ cert : ℕ → Prop, (13:ℝ)/20 * freshH m ≤ rc cert j (freshH m) ∧
        ∀ t, j ≤ t → t < j+freshH m → cert t →
          outerMarkedPotential T i R N c C P p D Bp x t := by
  intro R region D p kill x j complete
  let k := σ w
  let v := suffixExtend w k m x
  let ρ := (cfg.sc.t+cfg.δ)*cfg.sc.R
  have reg : ∀ y ∈ region, ‖y‖ ≤ ρ := fun y hy => by
    exact (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy.1)
  have cb (z) : clock P cfg z ≤ N+1+(hScale (R:ℝ)+1) := by
    have h := (clock_le_policyHorizon P cfg z).trans (policyHorizon_le T i R N c C P z)
    omega
  have activeV : k < clock P cfg v := suffixExtend_active w k x _ (stoppingRule P cfg) active
  have same : σ v = k := (stoppingRule_of_policyOccupationStop R σ hs) w v (fun z hz => by
    change w z = suffixExtend w k m x z
    unfold suffixExtend
    rw [dif_neg (by omega)])
  have lim : kill x ≤ min m (clock P cfg v-k) := (firstRecordTick_spec _ _).1
  have pathEq (t : ℕ) (ht : t ≤ kill x) :
      policyPath T i R N c C P v (k+t) = (run T (policyAt P p).1 ((List.ofFn x).take t)).1-c :=
    outer_suffix_path i R N c C P J ρ step parentFit region reg w k (clock P cfg) cb x activeV.le t ht
  have stay (t : ℕ) (ht : t < j+freshH m) : policyPath T i R N c C P v (k+t) ∈ region := by
    rw [pathEq t (by omega)]
    exact not_not.mp ((firstRecordTick_spec _ _).2.1 t (show t < kill x by omega))
  have finished : σ v+(j+freshH m) ≤ regionalEnd P cfg σ m region v := by
    apply (through_regionalEnd_iff P cfg σ m region v (by rw [same]; exact activeV.le) _).2
    refine ⟨by omega, by rw [same]; omega, ?_⟩
    intro t ht
    rw [same]
    exact stay t ht
  have count := entrance_window_count P cfg σ v m j hOuter width cfg.δ J kind fit hInner hOut
    pr ps rpos leftWidth rightWidth Jpos step childFit parentFit (lat v)
    (by rw [same]; exact activeV) finished
  let cert := certified P cfg v width hOuter (σ v+j) (σ v+j+freshH m)
  refine ⟨fun t => cert (k+t), ?_, ?_⟩
  · rw [rc_shift, ← same]
    exact count
  · intro t lower upper ht
    have last : k+t < clock P cfg v := by omega
    have top := (clock_le_policyHorizon P cfg v).trans
      (policyHorizon_le T i cfg.sc.R N c C P v)
    have seen := policyCells_seen P v (k+t) (by omega)
    let z := policyAt P ((List.ofFn v).take (k+t))
    let U := (policyCells z).filter (· ∈ D)
    have hp : potentialAt U z.1.1 ≤ Bp*Real.log m := by
      rw [← potentialAt_image_sub U c z.1.1]
      apply band_trace_bound P cfg budget rfl hBp step v (lat v) lo last ht
      · intro u hu
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
        exact seen y (Finset.mem_filter.mp hy).1
      · intro u hu
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
        exact (Finset.mem_filter.mp hy).2
    have pre := suffixExtend_take_append w k t x (by omega : t ≤ m)
      (by have cv := cb v; change clock P cfg v ≤ N+1+(hScale (cfg.sc.R:ℝ)+1) at cv; change k < clock P cfg v at activeV; omega)
    change potentialAt ((policyCells (policyAt P (p++(List.ofFn x).take t))).filter (· ∈ D))
      (policyAt P (p++(List.ofFn x).take t)).1.1 ≤ Bp*Real.log m
    change potentialAt ((policyCells (policyAt P ((List.ofFn v).take (k+t)))).filter (· ∈ D))
      (policyAt P ((List.ofFn v).take (k+t))).1.1 ≤ Bp*Real.log m at hp
    rw [pre] at hp
    exact hp

end OuterEntrance
end ORRW.Theorem11.Coupling
