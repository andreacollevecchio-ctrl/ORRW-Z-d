import TangentGate
import TangentMix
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
variable (tm : f.Timing P point l A₀ b)
local notation "X" => f.observedList P point l A₀ b tm
local notation "Z" => f.observedInner P point l A₀ b tm
local notation "G" => f.gateTime P point l A₀ b tm


def entrancePass (j : ℕ) : Set (W) :=
  {u | (G) j u < ((Z) j).hit u ∨ (X).kill u ≤ (G) j u}

noncomputable def remainder (j : ℕ) (u : W) : ℝ :=
  ((((Z) j).hit u - (G) j u : ℕ):ℝ)/r^2

theorem gate_facts (j : ℕ) (u v : W) (hv : v ∈ histAtom ((G) j) u) :
    (X).history j v = (X).history j u ∧
    ((G) j v < ((Z) j).hit v ↔ (G) j u < ((Z) j).hit u) ∧
    ((X).kill v ≤ (G) j v ↔ (X).kill u ≤ (G) j u) := by
  have bound (w) : (G) j w ≤ _ := (f.gate_order P point l A₀ b tm j w).2.1.trans (((Z) j).le w)
  have rule := f.gate_rule P point l A₀ b tm j
  have eq : (G) j v = (G) j u := congrArg Prod.fst
    (show stoppedProposalHistory ((G) j) v = stoppedProposalHistory ((G) j) u from hv)
  have pref := prefix_of_hist rule bound hv
  refine ⟨history_eq_of_hit (X) j rule bound
    (fun w => (f.gate_order P point l A₀ b tm j w).1) hv,?_⟩
  rw [eq,← not_le,← not_le]
  exact ⟨not_congr (stop_iff ((Z) j).stop pref),stop_iff (X).killStop pref⟩

theorem live_on (j : ℕ) (u v : W) (live : (X).start j u < (X).kill u)
    (hv : (X).history j v = (X).history j u) : (X).start j v < (X).kill v := by
  have rule := ((X).clockRules j).1
  have eq : (X).start j v = (X).start j u := congrArg Prod.fst hv
  have bound (w) : (X).start j w ≤ _ :=
    (show (X).start j w ≤ (X).kill w from weightedStart_le j).trans ((X).killBound w)
  have pref := prefix_of_hist rule bound (v:=u) (w:=v) hv
  rw [eq,← not_le,stop_iff (X).killStop pref]
  exact not_le.mpr live

theorem reward_if_interrupted (j : ℕ) (u : W) (dead : (X).kill u ≤ ((Z) j).hit u)
    (v : W) (hv : v ∈ histAtom ((Z) j).hit u) : v ∈ ((Z) j).cont := by
  have h := prefix_of_hist ((Z) j).stop ((Z) j).le hv
  have eq : ((Z) j).hit v = ((Z) j).hit u := congrArg Prod.fst
    (show stoppedProposalHistory ((Z) j).hit v = stoppedProposalHistory ((Z) j).hit u from hv)
  have late : (X).kill v ≤ ((Z) j).hit v := by
    rw [eq,stop_iff (X).killStop h]; exact dead
  exact (q).interrupt_wins v ((X).start j v) late

theorem duration_split (j : ℕ) (u : W) (live : (X).start j u < (X).kill u) :
    (X).duration j u / r^2 ≤ (((hScale r + mB : ℕ):ℝ)/r^2) +
      f.remainder P point l A₀ b tm j u := by
  have bound := f.gate_bound P point l A₀ b (zero_lt_one.trans_le tm.scale) u ((X).start j u)
  have eq : (X).duration j u = ((((Z) j).hit u - (X).start j u : ℕ):ℝ) := by
    unfold ObservedWeightedTrials.duration ObservedWeightedTrials.result
    rw [weightedReportAt,if_pos live]
    rfl
  change (G) j u ≤ (X).start j u + (hScale r + mB) at bound
  rw [eq]
  unfold remainder
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (show ((Z) j).hit u - (X).start j u ≤
    (hScale r + mB) + (((Z) j).hit u - (G) j u) by omega)
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

