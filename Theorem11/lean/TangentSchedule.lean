import CatalogueObservedStop
import InnerHitContinuation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace Tangent
variable {A J : Type*} {N : ℕ}
local notation "W" => Fin N → A

theorem shorten {u v : W} {t s : ℕ} (h : sameProposalPrefix u v t) (le : s ≤ t) :
    sameProposalPrefix u v s := fun i hi => h i (hi.trans_le le)

theorem stop_iff {σ : (W) → ℕ} (rule : ProposalStoppingRule σ)
    {u v : W} {t : ℕ} (h : sameProposalPrefix u v t) : σ u ≤ t ↔ σ v ≤ t := by
  constructor
  · intro le; rwa [rule u v (shorten h le)]
  · intro le; rwa [rule v u (fun i hi => (h i (hi.trans_le le)).symm)]

structure Plan (A J : Type*) (N : ℕ) where
  kill : (Fin N → A) → ℕ
  label : (Fin N → A) → ℕ → Option J
  parent : (Fin N → A) → ℕ → Prop
  abort : (Fin N → A) → ℕ → ℕ → Prop
  inner : (Fin N → A) → ℕ → ℕ → Prop
  limit : ℕ
  long : ℕ
  reward : ℝ
  stop : ProposalStoppingRule kill
  bound : ∀ u, kill u ≤ N
  labels : ∀ t u v, sameProposalPrefix u v t → label u t = label v t
  visits : ∀ t u v, sameProposalPrefix u v t → (parent u t ↔ parent v t)
  stage : ∀ t s, t < s → ∀ u v, sameProposalPrefix u v s →
    (abort u t s ↔ abort v t s) ∧ (inner u t s ↔ inner v t s)

namespace Plan
variable (p : Plan A J N)
def ended (u : W) (t s : ℕ) : Prop :=
  t < s ∧ (t+p.limit ≤ s ∨ p.abort u t s ∨ p.inner u t s ∨
    ∃ i, p.label u s = some i ∧ p.label u t ≠ some i)
noncomputable def cut (u : W) (t : ℕ) := firstRecordTick (p.ended u t) (p.kill u)
def gain (u : W) (s n : ℕ) : Prop :=
  p.reward ≤ (((Finset.Ico s n).filter (p.parent u)).card:ℝ)
def done (u : W) (t n : ℕ) : Prop :=
  let s := p.cut u t
  s ≤ n ∧ (¬ (t < s ∧ p.inner u t s) ∨ p.label u n ≠ none ∨ s+p.long ≤ n ∨ p.gain u s n)
noncomputable def finish (u : W) (t : ℕ) := firstRecordTick (p.done u t) (p.kill u)
noncomputable def report (u : W) (t : ℕ) : WeightedTrialReport :=
  ⟨p.cut u t,p.finish u t,decide (p.kill u ≤ p.finish u t ∨ p.gain u (p.cut u t) (p.finish u t))⟩

theorem cut_le (u : W) (t : ℕ) : p.cut u t ≤ p.kill u := (firstRecordTick_spec ..).1
theorem finish_le (u : W) (t : ℕ) : p.finish u t ≤ p.kill u := (firstRecordTick_spec ..).1
theorem cut_finish (u : W) (t : ℕ) : p.cut u t ≤ p.finish u t := by
  rcases (p.finish_le u t).lt_or_eq with h|h
  · exact ((firstRecordTick_spec (p.done u t) _).2.2 h).1
  · exact h.symm ▸ p.cut_le u t
theorem cut_gt {u : W} {t : ℕ} (h : t < p.kill u) : t < p.cut u t := by
  rcases (p.cut_le u t).lt_or_eq with q|q
  · exact ((firstRecordTick_spec (p.ended u t) _).2.2 q).1
  · rwa [q]
theorem bounded (u : W) (t : ℕ) (pos : 0 < p.limit) : p.cut u t ≤ t+p.limit := by
  by_contra! lt
  exact (firstRecordTick_spec (p.ended u t) _).2.1 _ lt
    ⟨by omega,Or.inl le_rfl⟩
theorem cut_stop (t : ℕ) : ProposalStoppingRule (fun u => p.cut u t) := by
  apply firstRecordTick_stop _ _ p.stop
  intro s u v h
  apply and_congr_right
  intro lt
  obtain ⟨a,b⟩ := p.stage t s lt u v h
  rw [a,b,p.labels _ _ _ h,p.labels _ _ _ (shorten h lt.le)]

theorem gain_known {u v : W} {n : ℕ} (h : sameProposalPrefix u v n) (s : ℕ) :
    p.gain u s n ↔ p.gain v s n := by
  have e : (Finset.Ico s n).filter (p.parent u) = (Finset.Ico s n).filter (p.parent v) := by
    apply Finset.filter_congr
    intro i hi
    exact p.visits _ u v (shorten h (Finset.mem_Ico.mp hi).2.le)
  unfold gain
  rw [e]

theorem finish_stop (t : ℕ) : ProposalStoppingRule (fun u => p.finish u t) := by
  apply firstRecordTick_stop _ _ p.stop
  intro n u v h
  have le : p.cut u t ≤ n ↔ p.cut v t ≤ n := stop_iff (p.cut_stop t) h
  by_cases hn : p.cut u t ≤ n
  · have eq : p.cut v t = p.cut u t := p.cut_stop t u v (shorten h hn)
    have ev : (t < p.cut u t ∧ p.inner u t (p.cut u t)) ↔
        (t < p.cut u t ∧ p.inner v t (p.cut u t)) :=
      and_congr_right (fun lt => (p.stage _ _ lt u v (shorten h hn)).2)
    unfold done
    simp only [eq,ev,p.labels _ _ _ h,p.gain_known h]
  · simp only [done,← le,hn,false_and]

theorem report_known (t : ℕ) (u v : W) (h : sameProposalPrefix u v (p.finish u t)) :
    p.report u t = p.report v t := by
  have ef : p.finish v t = p.finish u t := p.finish_stop t u v h
  have ec : p.cut v t = p.cut u t := p.cut_stop t u v (shorten h (p.cut_finish u t))
  simp only [report,ef,ec,stop_iff p.stop h,p.gain_known h]

theorem path (u : W) (L : ℕ) :
    WeightedTrialPath (p.label u) (p.parent u) (p.kill u) L (p.report u) p.reward := by
  constructor
  · exact fun t h _ => ⟨p.cut_gt h,p.cut_finish u t,p.finish_le u t⟩
  · intro t _ _ s hs i hi
    obtain ⟨le,lt⟩ := Finset.mem_Ico.mp hs
    rcases le.lt_or_eq with h|rfl
    · exact by_contradiction fun ne => (firstRecordTick_spec (p.ended u t) _).2.1 s lt
        ⟨h,Or.inr (Or.inr (Or.inr ⟨i,hi,ne⟩))⟩
    · exact hi
  · intro t _ _ s hs
    obtain ⟨le,lt⟩ := Finset.mem_Ico.mp hs
    exact by_contradiction fun ne => (firstRecordTick_spec (p.done u t) _).2.1 s lt
      ⟨le,Or.inr (Or.inl ne)⟩
  · intro t _ _ h lt
    exact (of_decide_eq_true h).resolve_left (not_le.mpr lt)

noncomputable def process (L M : ℕ) (ell H : ℝ)
    (cap : ∀ u, ((Finset.range (p.kill u)).filter (p.parent u)).card ≤ M)
    (pos : 0 < p.limit) (budget : (p.limit:ℝ) ≤ H*ell^2) :
    ObservedWeightedTrials A J N L M ell H p.reward :=
  ⟨p.label,p.parent,p.kill,p.report,p.stop,p.bound,p.labels,
   fun t u v _ _ h => p.report_known t u v h, fun u => p.path u L,cap,
   fun u t _ _ => le_trans (Nat.cast_le.mpr (show p.cut u t - t ≤ p.limit by
     have := p.bounded u t pos; omega)) budget⟩

end Plan
end Tangent
end ORRW.Theorem11.Coupling.OuterEntrance

