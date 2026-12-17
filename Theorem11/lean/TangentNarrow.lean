import TangentFirstLeg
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
local notation "B" => ((r)^(0.999:ℝ))
local notation "mB" => (⌈(B)^2⌉₊)
variable (A₀ : ℝ) (b : f.WeightConstants)
local notation "q" => f.schedule P point l A₀ (WeightConstants.c₀ b)
local notation "L₀" => (ORRW.ControllerTriggers.Test.spend (D))
local notation "M₀" => (visitCap f.Cv R)
variable (tm : f.Timing P point l A₀ b)
local notation "X" => f.observedList P point l A₀ b tm
local notation "Z" => f.observedInner P point l A₀ b tm
local notation "G" => f.gateTime P point l A₀ b tm
variable {supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop}
    (ready : f.listReady P point l b supports)
local notation "pathY" => policyPath T i R N x (f.tests R x) P
local notation "holes" => (Finset.image (fun z => z-x) (slotSet U (Prod.fst (Prod.snd l))))
local notation "kill" => (ObservedWeightedTrials.kill (X))
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {Ξ : Type*} [MeasurableSpace Ξ]

set_option maxHeartbeats 1000000 in
theorem narrow_leg (μ : Measure (W)) [IsProbabilityMeasure μ]
    (j : ℕ) (v : W) (live : ((Z) j).hit v < kill v)
    (pos : μ (histAtom ((Z) j).hit v) ≠ 0)
    (β : OccupationBrownian d Ξ) (region target : Set (Cell d)) (τ : (W) → ℕ)
    (later : ∀ w, kill w ≤ τ w)
    (cmp : StoppedOccupationComparison μ (fun s w => policyHist R w s) (pathY) τ region E R β)
    (start : (pathY) v (((Z) j).hit v) ∈ region)
    (m : ℕ) (low : (E)^2 ≤ m) (high : m ≤ 4*R^2)
    (S : Set Ξ) (ms : MeasurableSet S) (a : ℝ)
    (prob : a + (m:ℝ)^(-6:ℝ) ≤ β.law.real S)
    (tube : ∀ w ∈ S, ∀ k ≤ m, ∀ y,
      dist y ((pathY) v (((Z) j).hit v) + β.path k w) ≤ (m:ℝ)^(0.492:ℝ) →
      y ∈ region ∧ avoidsAt holes (5*r) y ∧ (k = m → y ∈ target)) :
    a ≤ (cond μ (histAtom ((Z) j).hit v)).real
      (f.clearLeg P point l A₀ b tm (((Z) j).hit v) m target) := by
  let s := ((Z) j).hit v
  let F := histAtom ((Z) j).hit v
  let good := {u : W | u ∈ F → u ∈ f.clearLeg P point l A₀ b tm s m target}
  have mg := (Set.to_countable good).measurableSet
  have mf := (Set.to_countable F).measurableSet
  obtain ⟨π,pr,walk,bm,bad,_,cost,tracking⟩ :=
    cmp _ (f.hit_occStop P point l A₀ b tm j) v (live.trans_le (later v)) start pos m low high
  haveI : IsProbabilityMeasure π := pr
  have key (p : (W) × Ξ) (ok : p ∉ bad) (_ : p.2 ∉ (∅ : Set Ξ)) (event : p.2 ∈ S) :
      p.1 ∈ good := by
    intro hu
    obtain ⟨_,pref⟩ := atom_take_eq ((Z) j).hit hu
    have same : (pathY) p.1 s = (pathY) v s := by unfold s policyPath; rw [pref]
    have stage (k) (hk : k ≤ m) (al : s+k < kill p.1) :
        (pathY) p.1 (s+k) ∈ region ∧ avoidsAt holes (5*r) ((pathY) p.1 (s+k)) ∧
          (k=m → (pathY) p.1 (s+k) ∈ target) := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        apply tube _ event k hk
        change dist _ ((pathY) v s + _) ≤ _
        rw [← same]
        exact tracking p ok k hk (al.le.trans (later p.1))
          (fun i hi => (ih i hi (hi.le.trans hk) (by omega)).1)
    exact ⟨fun k hk h => (stage k hk h).2.1,fun h => (stage m le_rfl h).2.2 rfl⟩
  have est := coupling_lower walk bm good mg S ∅ ms MeasurableSet.empty bad key
  rw [measureReal_empty,add_zero] at est
  apply le_trans _ (cond_real_mono_on μ (S:=good) mf pos (fun w hw => hw.2 hw.1))
  exact le_trans (by linarith) est
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

