import TangentSchedule
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace Tangent
variable {A J : Type*} {N : ℕ}
local notation "W" => Fin N → A
namespace Plan
variable (p : Plan A J N) (L M : ℕ) (ell H : ℝ)
    (cap : ∀ u, ((Finset.range (p.kill u)).filter (p.parent u)).card ≤ M)
    (pos : 0 < p.limit) (budget : (p.limit:ℝ) ≤ H*ell^2)
local notation "X" => p.process L M ell H cap pos budget

theorem cut_ge {u : W} {t : ℕ} (h : t ≤ p.kill u) : t ≤ p.cut u t := by
  rcases (p.cut_le u t).lt_or_eq with lt|eq
  · exact ((firstRecordTick_spec (p.ended u t) _).2.2 lt).1.le
  · rwa [eq]

theorem cut_at_start (j : ℕ) (u : W) :
    (X).start j u ≤ p.cut u ((X).start j u) :=
  p.cut_ge (weightedStart_le j)

theorem cut_rule (j : ℕ) : ProposalStoppingRule (fun u => p.cut u ((X).start j u)) := by
  intro u v h
  have e := ((X).clockRules j).1 u v (shorten h (p.cut_at_start L M ell H cap pos budget j u))
  simp only [e]
  exact p.cut_stop _ u v h

def reached (u : W) (t : ℕ) : Prop :=
  t < p.cut u t ∧ (p.kill u ≤ p.cut u t ∨ p.inner u t (p.cut u t))

def won (u : W) (t : ℕ) : Prop :=
  p.kill u ≤ p.finish u t ∨ p.gain u (p.cut u t) (p.finish u t)

theorem reached_known (t : ℕ) (u v : W) (h : sameProposalPrefix u v (p.cut u t)) :
    p.reached u t ↔ p.reached v t := by
  unfold reached
  have eq : p.cut v t = p.cut u t := p.cut_stop t u v h
  rw [eq,stop_iff p.stop h]
  exact and_congr_right (fun lt => or_congr Iff.rfl (p.stage t _ lt u v h).2)

/-- The first-stage event includes interruption, which already wins the report. -/
noncomputable def hitData (j : ℕ) : InnerHit (X) j where
  hit u := p.cut u ((X).start j u)
  stop := p.cut_rule L M ell H cap pos budget j
  le u := (p.cut_le u _).trans (p.bound u)
  after := p.cut_at_start L M ell H cap pos budget j
  occurred := {u | p.reached u ((X).start j u)}
  occurred_det := by
    intro u v hv
    have h := prefix_of_hist (p.cut_rule L M ell H cap pos budget j)
      (fun w => (p.cut_le w _).trans (p.bound w)) hv
    have h' : sameProposalPrefix u v (p.cut u ((X).start j u)) :=
      fun i hi => (h i hi).symm
    have e := ((X).clockRules j).1 u v (shorten h' (p.cut_at_start L M ell H cap pos budget j u))
    simp only [Set.mem_setOf_eq,e]
    exact (p.reached_known _ _ _ h').symm
  cont := {u | p.won u ((X).start j u)}
  success_of := by
    intro u event good
    have live := lt_of_lt_of_le event.1 (p.cut_le u _)
    change (weightedReportAt (p.report u) (p.kill u) ((X).start j u)).success = true
    rw [weightedReportAt,if_pos live]
    exact decide_eq_true good

theorem interrupt_wins (u : W) (t : ℕ) (h : p.kill u ≤ p.cut u t) : p.won u t :=
  Or.inl (h.trans (p.cut_finish u t))

/-- Interruption wins even at the first return or at the deadline. -/
theorem win_by (u : W) (t n : ℕ) (hit : p.reached u t)
    (fits : n ≤ p.cut u t + p.long)
    (clear : ∀ k, p.cut u t ≤ k → k < n → k < p.kill u → p.label u k = none)
    (pay : n ≤ p.kill u → p.gain u (p.cut u t) n) : p.won u t := by
  rcases (p.finish_le u t).lt_or_eq with early|eq
  · right
    by_cases le : n ≤ p.finish u t
    · exact (pay (le.trans early.le)).trans (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl le))))
    have h : p.done u t (p.finish u t) := (firstRecordTick_spec (p.done u t) _).2.2 early
    rcases h.2 with fail|ret|late|paid
    · exact (fail ⟨hit.1,hit.2.resolve_left (not_le.mpr ((p.cut_finish u t).trans_lt early))⟩).elim
    · exact (ret (clear _ h.1 (lt_of_not_ge le) early)).elim
    · exact (le (fits.trans late)).elim
    · exact paid
  · exact Or.inl eq.ge
end Plan
end Tangent
end ORRW.Theorem11.Coupling.OuterEntrance

