import InitialPolicyMismatch
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
open OuterEntrance JumpClock
namespace OuterEntrance
section
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C)
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "Y" => policyPath T i R N c C P

/-- Every subsequent real entrance has norm strictly greater than tR−J.
This remains true when the policy omits intermediate exterior ticks. -/
theorem later_entrance_boundary_any (τ : Word → ℕ) (F : FineData d) (J : ℝ) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (hr : 0 < (R:ℝ)) (hx : 0 < F.sc.ξ) (ht : F.sc.t ≤ 2)
    (small : J ≤ F.sc.ξ*R)
    (rings : ∀ u ∈ F.centres, ‖u‖+F.sc.L*F.sc.r ≤ (F.sc.t-F.sc.ξ)*R)
    (w : Word) (k : ℕ) :
    let reg := excEntry F.centres F.sc.t F.sc.L F.sc.r R
    let rad := (F.sc.t+F.sc.ξ/2)*R
    let s := excStart reg rad Y τ (k+1) w
    s < τ w → F.sc.t*R-J < ‖Y w s‖ := by
  intro reg rad s live
  let e := excEnd reg rad Y τ k w
  have es : e ≤ s := excEnd_le_start_succ reg rad Y τ k w
  have out : F.sc.t*R < ‖Y w e‖ := by
    have he : exitQ rad Y τ w e := excEnd_exit reg rad Y τ k w
    rcases he with h|h
    · omega
    · unfold rad at h
      linarith only [h,mul_pos hx hr]
  have before (j : ℕ) (ej : e ≤ j) (js : j < s) : Y w j ∉ reg := by
    intro h
    have le : s ≤ j := firstAfter_le (a:=excEnd reg rad Y τ k)
      (Q:=entryQ reg Y τ) (w:=w) ej (Or.inl ⟨js.trans live,h⟩)
    omega
  have b4 : F.sc.t*R ≤ 4*(R:ℝ) := by nlinarith
  have aux (j : ℕ) (ej : e ≤ j) (js : j ≤ s) : F.sc.t*R-J < ‖Y w j‖ := by
    induction j,ej using Nat.le_induction with
    | base => linarith
    | succ j ej ih =>
      refine policy_inward P J _ hj b4 step w j ?_
      by_contra! h
      apply before j ej js
      refine ⟨by rwa [Metric.mem_closedBall, dist_zero_right], ?_⟩
      intro u hu
      have d1 := dist_triangle (Y w j) u 0
      rw [dist_zero_right,dist_zero_right] at d1
      linarith only [rings u hu,d1,ih (by omega),small]
  exact aux s es le_rfl

end
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] {Ξ : Type*} [MeasurableSpace Ξ]

set_option maxHeartbeats 1600000 in
/-- For a fixed candidate all remaining block information is local to the
chronological trials. No global bound on restarts or visits is assumed. -/
theorem fullClock_occupation (F : FineData d)
    (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d)
    (Cv Kc : ℝ) (count : ℕ) (lat : Set (Cell d))
    (policy : CoverPolicy T i F.sc.R N c (policyWindowTests F.sc.R c Cv Kc count lat))
    (μ : Measure (Fin (N+1+(hScale (F.sc.R:ℝ)+1)) → Rows I L)) [IsProbabilityMeasure μ]
    (B : OccupationBrownian d Ξ)
    (hd : 4 ≤ d) (J : ℝ) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (room : 6*J ≤ F.sc.ξ*F.sc.R)
    (rings : ∀ u ∈ F.centres, ‖u‖+F.sc.L*F.sc.r ≤ (F.sc.t-F.sc.ξ)*F.sc.R)
    (a A κ : ℝ) (ha : 0 ≤ a) (hA : 0 ≤ A) (hv : 0 ≤ Cv) (hk : 0 < κ)
    (large : (5:ℝ) ≤ F.sc.R) (lg : 1 ≤ Real.log F.sc.R)
    (scale : 1 ≤ F.sc.D*F.sc.r ∧ F.sc.D*F.sc.r ≤ F.sc.R)
    (inner : 0 ≤ F.sc.t-F.sc.ξ/2) (outer : F.sc.t ≤ 2)
    (hx : 0 < F.sc.ξ) (hx1 : F.sc.ξ ≤ 1) (hab : 1 ≤ a*(F.sc.D*F.sc.r)^2)
    (threshold : lemmaClog a (blockCost d Cv A κ F.sc.ξ) ≤ F.sc.Clog)
    (Jstar m0 : ℕ) (bound : F.centres.card ≤ Jstar)
    (hR0 : tubeR0 d F.sc.t F.sc.ξ ≤ F.sc.R)
    (hP : HoleParams d Jstar F.sc.L F.sc.r F.sc.R m0 (tubeP d F.sc.t F.sc.ξ))
    (hε : ((2 * F.sc.R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ F.sc.ξ * F.sc.R / 8)
    (budget : κ ≤ tubeP d F.sc.t F.sc.ξ / 2) :
    let R := F.sc.R
    let Y := policyPath T i R N c (policyWindowTests R c Cv Kc count lat) policy
    let hist := fun s w => policyHist (N:=N) (I:=I) (L:=L) R w s
    let τ := violationStop F.sc Y (policyHorizon T i R N c _ policy) F.centres
    StoppedOccupationComparison μ hist Y τ (trialRegion F) F.sc.r R B →
    (∀ poles : Finset (Cell d), (∀ p ∈ poles, ‖p‖ ≤ (F.sc.t-F.sc.ξ/2)*R) →
      Nonempty (ChronologicalBlocks F μ hist Y τ B a κ poles)) →
    μ.real (occBadSet F.sc F.centres Y τ) ≤ (R:ℝ)^(-A) := by
  intro R Y hist τ cmp supply
  obtain ⟨poles,near,S⟩ := calibrated_poles F a A Cv κ ha hA hv hk large lg scale inner outer hx hx1 hab
  obtain ⟨blocks⟩ := supply poles near
  have cap (w) : (occBall Y τ R w : ℝ) ≤ (R:ℝ)^2*((Cv+1)*Real.log R) := by
    let C := policyWindowTests R c Cv Kc count lat
    have v : occBall Y τ R w ≤ C.M + 1 :=
      (card_filter_mono _ (Finset.range_subset.2 (violationStop_le F.sc Y (policyHorizon T i R N c _ policy) F.centres w))).trans
        (policy_occBall_le T i R N c C policy rfl rfl w)
    exact (show (occBall Y τ R w : ℝ) ≤ (C.M:ℝ)+1 by exact_mod_cast v).trans
      (policyWindowTests_excursion_cap R c Cv Kc count lat hv S.Rtwo)
  have far (p) (hp : p ∈ poles) (w s) (h : returnsAt (entrySet F) (exitRadius F) Y τ w s) :
      F.sc.ξ*R/3 ≤ dist (Y w s) p := by
    obtain ⟨live,k,rfl⟩ := h
    have enter := later_entrance_boundary_any policy τ F J hj step (by linarith) hx outer
      (by linarith) rings w k live
    have tr := dist_triangle (Y w (excStart (entrySet F) (exitRadius F) Y τ (k+1) w)) p 0
    rw [dist_zero_right,dist_zero_right] at tr
    change F.sc.t*R-J < ‖Y w (excStart (entrySet F) (exitRadius F) Y τ (k+1) w)‖ at enter
    dsimp only [R] at enter ⊢
    linarith only [tr,near p hp,enter,room]
  exact occupation_of_chronological F μ hist Y τ B (policyHistData T i R N c _ policy F.sc F.centres) hd Jstar m0 bound
    hx hx1 hR0 hP hε a A (Cv+1) κ _ _ _ _ poles threshold S near budget cmp cap far blocks

end OuterEntrance
end ORRW.Theorem11.Coupling
