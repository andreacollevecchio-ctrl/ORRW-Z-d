import OuterRingBudget
import OuterRetryExport

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d)
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "Y" => policyPath T i R N c C P

/-- A certified controller tick controls the local sum on any subset of the
observed centred trace. Use half the tested radius to include the boundary. -/
theorem local_bound_of_certificate (w : Word) (V : Conc (Cell d)) (n : ℕ)
    (live : n < clock P F w) (pass : Relaxed V (through P w (clock P F w)) n)
    (A : Finset (Cell d)) (seen : ∀ u ∈ A, ∃ j ≤ n, Y w j = u)
    {b : ℝ} (fit : b < V.rho*V.S.R) :
    potentialAt (A.filter (fun u => ‖u - Y w n‖ ≤ b)) (Y w n) ≤ V.K*Real.log V.S.R := by
  have h := centred_potential_of_relaxed P F w V live pass le_rfl
  unfold potentialAt
  simp only [dist_eq_norm, inv_pow] at h ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) h
  intro u hu
  obtain ⟨huA,huB⟩ := Finset.mem_filter.mp hu
  obtain ⟨j,hj,eq⟩ := seen u huA
  simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_range]
  exact ⟨⟨j,by omega,eq⟩,huB.trans_lt fit⟩

/-- A fine certificate starts in the tracked ball and the full displacement
allowance is at most ξR. The pole and shell gap both follow. -/
theorem fine_certificate_gap {J Kb : ℝ} (hyp : RingHyp F c R J Kb)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (w : Word) (a n : ℕ) (an : a ≤ n) (last : n < a + hScale F.sc.r)
    (tracked : F.tracked c (absoluteCell P w a)) :
    ‖Y w n‖ + F.sc.ξ*F.sc.R ≤ F.sc.t * F.sc.R := by
  have start : ‖Y w a‖ ≤ (F.sc.t-2*F.sc.ξ)*F.sc.R := tracked.2
  have room : 0 ≤ F.sc.ξ*F.sc.R := mul_nonneg hyp.ξnn (Nat.cast_nonneg _)
  have move := path_move P w a (ringWidth F c) J (F.sc.t*F.sc.R) hyp.Jpos step hyp.parentFit
    (by linarith only [start,room,hyp.windowFit])
  have h : hScale F.sc.r ≤ ringWidth F c := Nat.le_max_left ..
  have k : n-a ≤ ringWidth F c := by omega
  have m := (move _ k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) hyp.Jpos)
  rw [Nat.add_sub_of_le an] at m
  have diff := norm_sub_norm_le (Y w n) (Y w a)
  rw [← dist_eq_norm] at diff
  linarith only [m,diff,start,hyp.windowFit]

noncomputable def ringCoefficient (F : FineData d) (Jstar : ℝ) :=
  Jstar*(1+1600*F.sc.L)^d*(4*F.K+1)

/-- Explicit scale conditions. The final two inequalities concern constants
only, so a common Bp can be used across the catalogue. -/
structure RingBudget (c : Cell d) (J Jstar Q Bp : ℝ) : Prop where
  ring : RingHyp F c F.sc.R J (F.K*Real.log F.sc.R)
  card : (F.centres.card:ℝ) ≤ Jstar
  k : 0 ≤ F.K
  band : 0 ≤ F.bandConstant
  count : 0 ≤ F.sc.Clog
  logR : 1 ≤ Real.log F.sc.R
  rp : 0 < (F.sc.R:ℝ)
  smooth : 0 < F.sc.D*(F.sc.r:ℝ)
  gap : 0 < F.sc.ξ
  shell : F.sc.ξ ≤ 4*F.δ
  width : (ringWidth F c:ℝ) ≤ F.sc.r
  ratio : 1 ≤ Q
  scale : (F.sc.R:ℝ) ≤ Q*F.coarse
  lower : (rScale d F.sc.R)^2 ≤ F.sc.r^2
  fine : fineCost F.K (ringCoefficient F Jstar) F.sc.D F.sc.Clog F.bandConstant F.sc.ξ ≤ Bp*(2*eta d)
  coarse : coarseCost F.K (ringCoefficient F Jstar) F.sc.Clog F.bandConstant Q ≤ Bp*(2*eta d)

theorem certified_trace_bound {J Jstar Q Bp : ℝ}
    (budget : RingBudget F c J Jstar Q Bp) (eqR : F.sc.R = R)
    (hBp : 0 ≤ Bp) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (w : Word) (lat : ∀ j, absoluteCell P w j ∈ F.lattice)
    {width : ℝ} {hOuter first last n m : ℕ} (low : F.sc.r^2 ≤ m)
    (live : n < clock P F w) (cert : certified P F w width hOuter first last n)
    (A : Finset (Cell d)) (seen : ∀ u ∈ A, ∃ j ≤ n, Y w j = u)
    (region : ∀ u ∈ A, u ∈ excRegion F.centres F.sc.t F.sc.ξ F.sc.r F.sc.R) :
    potentialAt A (Y w n) ≤ Bp*Real.log m := by
  have hyp : RingHyp F c R J (F.K*Real.log F.sc.R) := eqR ▸ budget.ring
  have five := fun u hu => (region u hu).2
  have outer : ∀ u ∈ A, ‖u‖ ≤ (F.sc.t+4*F.δ)*F.sc.R := by
    intro u hu
    have h := (region u hu).1
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (add_le_add_left budget.shell _) (Nat.cast_nonneg _))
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


/-- The certified potential input for the actual absolute policy cells.
The certificate is used for a deterministic implication and never as a stopping rule. -/
theorem certifiedPotential_of_ring {d : ℕ} {I L : Type*} {T : Table (Cell d) I L}
    {i : I} {N : ℕ} {c : Cell d} {C : Conc (Cell d)} (cfg : FineData d)
    (policy : CoverPolicy T i cfg.sc.R N c C)
    {J Jstar Q Bp : ℝ} (budget : RingBudget cfg c J Jstar Q Bp)
    (hBp : 0 ≤ Bp) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (lattice : ∀ w j, absoluteCell policy w j ∈ cfg.lattice)
    (width : ℝ) (hOuter : ℕ) : CertifiedPotentialBound cfg policy Bp width hOuter := by
  unfold CertifiedPotentialBound
  intro R' region D σ _ w active m low _ offset complete j _ last cert x
  have bound := ((through_regionalEnd_iff policy cfg σ m region w active.le _).mp complete).2.1
  have live : j < clock policy cfg w := by omega
  have endLe := (clock_le_policyHorizon policy cfg w).trans
    (policyHorizon_le T i cfg.sc.R N c C policy w)
  have seen := policyCells_seen policy w j (by omega)
  let U := (policyCells x).filter (· ∈ D)
  change potentialAt U x.1.1 ≤ _
  rw [← potentialAt_image_sub U c x.1.1]
  apply certified_trace_bound policy cfg budget rfl hBp step w (lattice w) low live cert
  · intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    exact seen y (Finset.mem_filter.mp hy).1
  · intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hy).2

end OuterEntrance
end ORRW.Theorem11.Coupling
