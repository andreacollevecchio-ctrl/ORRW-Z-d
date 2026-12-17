import BlockReturnAlignment
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowTiling
namespace OuterEntrance
variable {d : ℕ} {Ω H Ξ : Type*} {I L : Type*}

/-- A large outside jump on the erased path still has a controlled landing. -/
theorem policy_farStay {T : Table (Cell d) I L} {i : I} {R N : ℕ} {c : Cell d}
    {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d) {J ρJ : ℝ}
    (hJ : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (bound : ρJ ≤ 4*(R:ℝ)) (room : F.sc.t*F.sc.R + J ≤ ρJ) :
    ∀ w j, j+1 < clock P F w → ρJ < ‖policyPath T i R N c C P w j‖ →
      F.sc.t*F.sc.R < ‖policyPath T i R N c C P w (j+1)‖ := by
  intro w j _ far
  exact lt_of_le_of_lt (by linarith only [room]) (policy_inward P J ρJ hJ bound step w j far)

variable [MeasurableSpace Ω] [MeasurableSpace Ξ]

set_option maxHeartbeats 1500000 in
/-- Canonical trials and pieces on the same path. Points outside the tested
ball use the zero pole for the trial fields indexed by the whole space. -/
theorem chronological_of_drift (hd : 4 ≤ d) (hall : ∀ A : Set Ω, MeasurableSet A)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : ℕ → Ω → H) (B : OccupationBrownian d Ξ)
    (F : FineData d) (Y : Ω → ℕ → Cell d) (T : Ω → ℕ) (a : ℝ)
    {Jn m0 : ℕ} {J ρJ ζ κ : ℝ} (data : HistData hist Y T)
    (hyp : BlockDriftHyp (blockSetup F a) Jn m0 J ρJ ζ κ)
    (step : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j+1)) ≤ J)
    (cmp : StoppedOccupationComparison μ hist Y T (trialRegion F) F.sc.r F.sc.R B)
    (lo : 0 ≤ F.sc.t-F.sc.ξ/2) (poles : Finset (Cell d))
    (test : ∀ p ∈ poles, ‖p‖ ≤ (F.sc.t-F.sc.ξ/2)*F.sc.R) :
    Nonempty (ChronologicalBlocks F μ hist Y T B a κ poles) := by
  let S := blockSetup F a
  let q := fun p : Cell d => if p ∈ poles then p else 0
  have good (p : Cell d) : ‖q p‖ ≤ (S.t-S.ξ/2)*S.R := by
    unfold q
    split
    · exact test _ ‹_›
    · rw [norm_zero]; exact mul_nonneg lo (Nat.cast_nonneg _)
  have eq (p) (hp : p ∈ poles) : q p = p := if_pos hp
  have ha := hyp.a_pos.le
  have hab := hyp.hab
  refine ⟨⟨fun p => blockTrials hd hall μ hist B S Y T (q p) data hyp step (good p) cmp,
    fun p => blkPieces S Y T p ha hab,?_,?_,?_,?_⟩⟩
  · intro p hp w j _
    change Y w (blkStart S Y T p j w) = Y w (blkStart S Y T (q p) j w)
    rw [eq p hp]
  · intro p _ w j hj
    exact (blkStart_loc S Y T p ha hab hyp.xi (lt_blkCount S Y T p hj)).2
  · intro p hp w j hj
    change blkStart S Y T (q p) j w < blkStart S Y T (q p) (j+1) w
    rw [eq p hp]
    exact blkStart_lt_succ S Y T p ha hab (lt_blkCount S Y T p (Nat.lt_of_succ_lt hj))
  · intro p hp w j hj ordinary
    change ¬ returnsAt S.entry S.rho Y T w (blkStart S Y T (q p) (j+1) w) at ordinary
    change blkScore S Y T (q p) j w ≤ _
    rw [eq p hp] at ordinary ⊢
    exact blkScore_ordinary S Y T p ha hab hyp.xi (lt_blkCount S Y T p hj) ordinary
end OuterEntrance
end ORRW.Theorem11.Coupling
