import TangentPayment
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
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {Ξ : Type*} [MeasurableSpace Ξ]

set_option maxHeartbeats 1200000 in
include ready in
theorem continuation_of_shadow (μ : Measure (W)) [IsProbabilityMeasure μ]
    (j : ℕ) (v : W) (hit : v ∈ ((Z) j).occurred) (live : ((Z) j).hit v < (X).kill v)
    (pos : μ (histAtom ((Z) j).hit v) ≠ 0)
    (β : OccupationBrownian d Ξ) (region : Set (Cell d)) (τ : (W) → ℕ)
    (later : ∀ w, (X).kill w ≤ τ w)
    (cmp : StoppedOccupationComparison μ (fun s w => policyHist R w s) (pathY) τ region E R β)
    (start : (pathY) v (((Z) j).hit v) ∈ region)
    (m len : ℕ) (low : (E)^2 ≤ m) (high : m ≤ 4*R^2) (fit : len ≤ m)
    (S O : Set Ξ) (ms : MeasurableSet S) (mo : MeasurableSet O)
    (a : ℝ) (prob : a + ((m:ℝ)^(-6:ℝ) + β.law.real O) ≤ β.law.real S)
    (tube : ∀ w ∈ S, w ∉ O →
      Shadow region holes r R ((m:ℝ)^(0.492:ℝ)) (b.c₀*(R:ℝ)^2/2)
        (fun k => (pathY) v (((Z) j).hit v) + β.path k w) len) :
    a ≤ (cond μ (histAtom ((Z) j).hit v)).real ((Z) j).cont := by
  let F := histAtom ((Z) j).hit v
  let good := {u : W | u ∈ F → u ∈ ((Z) j).cont}
  have mg := (Set.to_countable good).measurableSet
  have mf := (Set.to_countable F).measurableSet
  obtain ⟨π,pr,walk,bm,bad,_,cost,tracking⟩ :=
    cmp _ (f.hit_occStop P point l A₀ b tm j) v (live.trans_le (later v)) start pos m low high
  haveI : IsProbabilityMeasure π := pr
  have key (p : (W) × Ξ) (ok : p ∉ bad) (osc : p.2 ∉ O) (event : p.2 ∈ S) :
      p.1 ∈ good := by
    intro hu
    obtain ⟨eq,pref⟩ := atom_take_eq ((Z) j).hit hu
    have same : (pathY) p.1 (((Z) j).hit v) = (pathY) v (((Z) j).hit v) := by
      unfold policyPath; rw [pref]
    have path := tube _ event osc
    rw [← same] at path
    obtain ⟨clear,gain⟩ := shadow_transfer fit β (pathY) τ p.1 p.2 (tracking p ok) path
    have occurred := (((Z) j).occurred_det v p.1 hu).mpr hit
    refine f.earn_after_hit P point l A₀ b tm ready j p.1 occurred (((Z) j).hit v)
      len eq.le (by omega) (by intro k hk lt; omega) ?_ ?_
    · exact fun k hk h => clear k hk (h.trans_le (later _))
    · exact fun h => gain (h.trans (later _))
  have est := coupling_lower walk bm good mg S O ms mo bad key
  apply le_trans _ (cond_real_mono_on μ (S:=good) mf pos (fun w hw => hw.2 hw.1))
  apply le_trans _ est
  linarith

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem kill_le_fine_clock (tag : f.g.Tag) (eq : l.1 = some tag) (w : W) :
    f.listKill P point l w ≤ clock P (f.candidate R x tag (slotSet U l.2.1)) w := by
  by_contra! lt
  have h := (firstRecordTick_spec (listInterrupt valU ptU (D) l (f.extra P l w) w)
    ((D).stop valU w)).2.1 _ lt
  apply h
  left
  unfold extra
  rw [eq]
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

