import ExcursionResetGeometry
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
namespace OuterEntrance
variable {d : ℕ} {Ω H Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

noncomputable def entrySet (F : FineData d) :=
  excEntry F.centres F.sc.t F.sc.L F.sc.r F.sc.R

noncomputable def exitRadius (F : FineData d) := (F.sc.t+F.sc.ξ/2)*(F.sc.R:ℝ)

noncomputable def trialRegion (F : FineData d) :=
  excRegion F.centres F.sc.t F.sc.ξ F.sc.r F.sc.R

/-- The occupation decomposition may be supplied by a chronological construction.
Only the ordinary (within excursion) score inequality is required. -/
structure ChronologicalBlocks (F : FineData d) (μ : Measure Ω) (hist : ℕ → Ω → H)
    (Y : Ω → ℕ → Cell d) (T : Ω → ℕ) (B : OccupationBrownian d Ξ)
    (a κ : ℝ) (poles : Finset (Cell d)) where
  trials : Cell d → OccupationTrials μ hist Y T (trialRegion F) F.sc.r F.sc.R B κ
  pieces : ∀ p w, RunningPieces (Y w) (retainedTicks (Y w) (T w) (entrySet F))
    p (F.sc.D*F.sc.r) a
  centre : ∀ p ∈ poles, ∀ w j, j < (pieces p w).count →
    (pieces p w).centre j = Y w ((trials p).start j w)
  inside : ∀ p ∈ poles, ∀ w j, j < (pieces p w).count →
    ‖(pieces p w).centre j‖ ≤ exitRadius F
  strict : ∀ p ∈ poles, ∀ w j, j+1 < (pieces p w).count →
    (trials p).start j w < (trials p).start (j+1) w
  ordinary : ∀ p ∈ poles, ∀ w j, j+1 < (pieces p w).count →
    ¬ returnsAt (entrySet F) (exitRadius F) Y T w ((trials p).start (j+1) w) →
    (trials p).score j w ≤
      Real.log (smoothRadius (F.sc.D*F.sc.r) p ((pieces p w).centre (j+1))) -
      Real.log (smoothRadius (F.sc.D*F.sc.r) p ((pieces p w).centre j))

set_option maxHeartbeats 800000 in
/-- Keep the actual starts and scores in the conclusion. The common drift
parameter may be smaller than the tube success budget. -/
theorem exact_excursions [Fintype Ω] [MeasurableSingletonClass Ω]
    (F : FineData d) (μ : Measure Ω) (hist : ℕ → Ω → H)
    (Y : Ω → ℕ → Cell d) (T : Ω → ℕ) (B : OccupationBrownian d Ξ)
    (hd : HistData hist Y T) (hd4 : 4 ≤ d) (J m0 : ℕ) (bound : F.centres.card ≤ J)
    (hξ : 0 < F.sc.ξ) (hξ1 : F.sc.ξ ≤ 1) (hR0 : tubeR0 d F.sc.t F.sc.ξ ≤ F.sc.R)
    (hP : HoleParams d J F.sc.L F.sc.r F.sc.R m0 (tubeP d F.sc.t F.sc.ξ))
    (hε : ((2 * F.sc.R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ F.sc.ξ * F.sc.R / 8)
    (κ : ℝ) (budget : κ ≤ tubeP d F.sc.t F.sc.ξ / 2)
    (cmp : StoppedOccupationComparison μ hist Y T (trialRegion F) F.sc.r F.sc.R B) :
    ∃ exc : OccupationTrials μ hist Y T (trialRegion F) F.sc.r F.sc.R B κ,
      exc.start = excStart (entrySet F) (exitRadius F) Y T ∧
      exc.score = excScore (entrySet F) (exitRadius F) Y T F.sc.R := by
  have one : 1 ≤ F.sc.R := by have := hP.dr; have := hP.rR; omega
  have holes : HoleMassFirst μ hist Y T F.centres F.sc.r F.sc.R (trialRegion F)
      (entrySet F) (exitRadius F) (tubeP d F.sc.t F.sc.ξ / 16) := by
    intro j w pos active
    exact (holeMassFirst_of_comparison hall_of_countable hd B F.centres F.sc.t F.sc.ξ
      F.sc.L (exitRadius F) F.sc.r F.sc.R hξ.le cmp hd4 J bound hP.Lh500 hP.dr m0
      hP.lo hP.hi hP.m0R hP.eps hP.big j w pos active).trans hP.hole
  exact ⟨excursionTrialsFirst μ hist Y T B F.centres F.sc.t F.sc.ξ F.sc.L κ F.sc.r F.sc.R
    hd one hP.rR hξ hξ1 (by linarith [hP.Lh500]) (by linarith [tubeP_le_one d F.sc.t F.sc.ξ])
    hε (tubeP d F.sc.t F.sc.ξ) (tubeP d F.sc.t F.sc.ξ / 16)
    (tubeMass_uniform (by omega : 1 ≤ d) hξ B hR0) holes (by linarith only [budget,hP.tail]),rfl,rfl⟩

end OuterEntrance
end ORRW.Theorem11.Coupling
