import TangentObserved
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace Family
open Tangent
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ} {x : Cell d}
    (f : Family d) (P : CoverPolicy T i R N x (f.tests R x))
    {U : Finset (Cell d)} {n : ℕ} (point : Cell d → Fin n → Cell d)
    (l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2))
local notation "W" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "D" => f.test P U (Prod.fst l)
local notation "E" => f.scale R (Prod.fst l)
local notation "valU" => (fun j : U => (Subtype.val j))
local notation "ptU" => (fun j : U => point (Subtype.val j))
local notation "Y" => absoluteCell P
local notation "r" => (↑(E) : ℝ)
local notation "B" => (Real.rpow (r) (0.999:ℝ))
local notation "mB" => (⌈(B)^2⌉₊)
variable (A₀ : ℝ) (b : f.WeightConstants)
local notation "q" => f.schedule P point l A₀ (WeightConstants.c₀ b)
local notation "L₀" => (ORRW.ControllerTriggers.Test.spend (D))
local notation "M₀" => (visitCap f.Cv R)

def atEnd (w : W) (t s : ℕ) := ∃ k ≤ s, f.restartAt P l w t k ∧ k+mB ≤ s

noncomputable def gate (w : W) (t : ℕ) :=
  firstRecordTick (f.atEnd P l w t) ((q).cut w t)

local notation "g" => f.gate P point l A₀ b

theorem gate_stop (t : ℕ) : ProposalStoppingRule (fun w => (g) w t) := by
  apply firstRecordTick_stop (fun w => f.atEnd P l w t) _ ((q).cut_stop t)
  intro s u v h
  exact exists_congr fun k => and_congr_right fun hk =>
    and_congr (f.restart_known P l h t k hk) Iff.rfl

theorem gate_cut (w : W) (t : ℕ) : (g) w t ≤ (q).cut w t := (firstRecordTick_spec ..).1

theorem gate_ge (w : W) (t : ℕ) (ht : t ≤ (q).kill w) : t ≤ (g) w t := by
  rcases (f.gate_cut P point l A₀ b w t).lt_or_eq with h|h
  · obtain ⟨k,hk,st,_⟩ := (firstRecordTick_spec (f.atEnd P l w t) _).2.2 h
    exact st.1.trans hk
  · rw [h]; exact (q).cut_ge ht

theorem gate_ready (w : W) (t : ℕ) (live : (g) w t < (q).cut w t) :
    ∃ k, f.restartAt P l w t k ∧ (g) w t = k+mB := by
  obtain ⟨k,_,st,le⟩ := (firstRecordTick_spec (f.atEnd P l w t) _).2.2 live
  refine ⟨k,st,le_antisymm ?_ le⟩
  exact le_of_not_gt fun gt => (firstRecordTick_spec (f.atEnd P l w t) _).2.1 _ gt
    ⟨k,Nat.le_add_right ..,st,le_rfl⟩

theorem gate_bound (ep : 0 < r) (w : W) (t : ℕ) : (g) w t ≤ t + (hScale r + mB) := by
  by_contra! lt
  have s := lt.trans_le (f.gate_cut P point l A₀ b w t)
  have before : t+hScale r < (q).cut w t := by omega
  by_cases rel : ∃ k ≤ t+hScale r, f.restartAt P l w t k
  · obtain ⟨k,hk,st⟩ := rel
    exact (firstRecordTick_spec (f.atEnd P l w t) _).2.1 _ lt ⟨k,by omega,st,by omega⟩
  · by_cases h : 0 < hScale r
    · exact (firstRecordTick_spec ((q).ended w t) _).2.1 _ before
        ⟨by omega,Or.inr (Or.inl (Or.inl ⟨le_rfl,rel⟩))⟩
    · have h0 : 0 < hScale r := by
        unfold hScale
        exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ep _)
      exact (h h0).elim

variable (tm : f.Timing P point l A₀ b)
local notation "X" => f.observedList P point l A₀ b tm
local notation "Z" => f.observedInner P point l A₀ b tm

noncomputable def gateTime (j : ℕ) (w : W) :=
  (g) w ((X).start j w)
local notation "G" => f.gateTime P point l A₀ b tm
theorem gate_order (j : ℕ) (w : W) :
    (X).start j w ≤ (G) j w ∧ (G) j w ≤ ((Z) j).hit w ∧ ((Z) j).hit w ≤ (X).kill w :=
  ⟨f.gate_ge P point l A₀ b w _ (weightedStart_le j),f.gate_cut P point l A₀ b w _,
    (q).cut_le w _⟩

theorem gate_rule (j : ℕ) : ProposalStoppingRule ((G) j) := by
  intro u v h
  have e := ((X).clockRules j).1 u v
    (shorten h (f.gate_order P point l A₀ b tm j u).1)
  unfold gateTime
  rw [e]
  exact f.gate_stop P point l A₀ b _ u v h
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

