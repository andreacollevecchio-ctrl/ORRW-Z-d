import ManuscriptContinuationReduction
import ExcHoleFirst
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

set_option maxHeartbeats 1400000 in
include ready in
/-- The Brownian tube keeps the tracked walk inside the outer region.
Only a hole hit with every earlier tick in the comparison region can
break tracking. No return after an earlier exit needs to be charged. -/
theorem wide_return_first (μ : Measure (W)) [IsProbabilityMeasure μ]
    (j : ℕ) (s m : ℕ) (target : Set (Cell d)) (v : W)
    (vhit : ((Z) j).hit v = s) (occ : v ∈ ((Z) j).occurred)
    (pass : v ∈ f.clearLeg P point l A₀ b tm s m target) (live : s+m < kill v)
    (pos : μ (histAtom (fun _ => s+m) v) ≠ 0)
    (β : OccupationBrownian d Ξ) (outer : Set (Cell d)) (τ : (W) → ℕ)
    (later : ∀ w, kill w ≤ τ w)
    (hmin len : ℕ) (low : hmin^2 ≤ len) (fit : m+len ≤ 4*R^2)
    (cmp : StoppedOccupationComparison μ (fun t w => policyHist R w t) (pathY) τ
      (outer ∩ outsideHoles holes (5*r)) hmin R β)
    (inside : target ⊆ outer)
    (S : Set Ξ) (ms : MeasurableSet S) (price : ℝ) (loss : ℝ)
    (prob : price + loss + (len:ℝ)^(-6:ℝ) ≤ β.law.real S)
    (tube : ∀ w ∈ S, Shadow outer ∅ r R ((len:ℝ)^(0.492:ℝ)) (b.c₀*(R:ℝ)^2/2)
      (fun k => (pathY) v (s+m) + β.path k w) len)
    (hole : (cond μ (histAtom (fun _ => s+m) v)).real
      (excHoleFirst holes E (pathY) (X).kill (outer ∩ outsideHoles holes (5*r)) (s+m) len) ≤ loss) :
    price ≤ (cond μ (histAtom (fun _ => s+m) v)).real ((Z) j).cont := by
  let A := histAtom (fun _ => s+m) v
  let H := excHoleFirst holes E (pathY) (X).kill (outer ∩ outsideHoles holes (5*r)) (s+m) len
  let good := {u : W | u ∈ A → u ∉ H → u ∈ ((Z) j).cont}
  have mg := (Set.to_countable good).measurableSet
  have mf := (Set.to_countable A).measurableSet
  have st : (pathY) v (s+m) ∈ outer ∩ outsideHoles holes (5*r) :=
    ⟨inside (pass.2 live),pass.1 m le_rfl live⟩
  obtain ⟨π,pr,walk,bm,bad,_,cost,tracking⟩ :=
    cmp (fun _ => s+m) (fun _ _ _ => rfl) v (live.trans_le (later v)) st pos len low (by omega)
  haveI : IsProbabilityMeasure π := pr
  have key (p : (W) × Ξ) (ok : p ∉ bad) (_ : p.2 ∉ (∅ : Set Ξ)) (event : p.2 ∈ S) :
      p.1 ∈ good := by
    intro hu avoid
    have le : s+m ≤ N+1+(hScale (R:ℝ)+1) := live.le.trans ((X).killBound v)
    have pref : sameProposalPrefix p.1 v (s+m) :=
      prefix_of_hist (τ:=fun _ => s+m) (fun _ _ _ => rfl) (fun _ => le) hu
    have eq : ((Z) j).hit p.1 = s := by
      rw [← vhit]
      exact ((Z) j).stop v p.1 (fun i hi => (pref i (by omega)).symm)
    have old : p.1 ∈ histAtom ((Z) j).hit v := by
      change stoppedProposalHistory _ _ = _
      unfold stoppedProposalHistory
      rw [eq,vhit,take_eq_of_prefix (shorten pref (Nat.le_add_right s m))]
    have hit := (((Z) j).occurred_det _ _ old).mpr occ
    have pass' := (f.leg_known P point l A₀ b tm s m target _ _ pref).mpr pass
    have same : (pathY) p.1 (s+m) = (pathY) v (s+m) := by
      unfold policyPath; rw [take_eq_of_prefix pref]
    have sh := tube _ event
    rw [← same] at sh
    have insideRegion (k : ℕ) (hk : k < len) (al : s+m+k < kill p.1) :
        (pathY) p.1 (s+m+k) ∈ outer ∩ outsideHoles holes (5*r) := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        have earlier : ∀ i < k, (pathY) p.1 (s+m+i) ∈ outer ∩ outsideHoles holes (5*r) :=
          fun i hi => ih i hi (hi.trans hk) (by omega)
        have close := tracking p ok k hk.le (al.le.trans (later _)) earlier
        refine ⟨(sh.clear k hk _ close).1,?_⟩
        intro z hz
        exact lt_of_not_ge (fun near => avoid ⟨k,hk.le,al,earlier,z,hz,near⟩)
    have tr : tracksUntil β (pathY) (X).kill outer (s+m) len p.1 p.2 := by
      intro k hk alive _
      exact tracking p ok k hk (alive.trans (later _)) fun i hi =>
        insideRegion i (hi.trans_le hk) (by omega)
    apply f.earn_after_hit P point l A₀ b tm ready j p.1 hit (s+m) len (by omega) (by omega)
    · intro k hk lt al
      have h := pass'.1 (k-s) (by omega) (by rw [Nat.add_sub_of_le (by omega : s ≤ k)]; exact al)
      rwa [Nat.add_sub_of_le (by omega : s ≤ k)] at h
    · exact fun k hk al => (insideRegion k hk al).2
    · exact (shadow_transfer le_rfl β (pathY) (X).kill p.1 p.2 tr sh).2
  have est := coupling_lower walk bm good mg S ∅ ms MeasurableSet.empty bad key
  rw [measureReal_empty,add_zero] at est
  have ch : A ∩ good ⊆ ((Z) j).cont ∪ H := by
    intro u hu
    by_cases h : u ∈ H
    · exact Or.inr h
    · exact Or.inl (hu.2 hu.1 h)
  have sum := (est.trans (cond_real_mono_on μ mf pos ch)).trans (measureReal_union_le _ _)
  change (cond μ A).real H ≤ loss at hole
  change price ≤ (cond μ A).real ((Z) j).cont
  change β.law.real S - π.real bad ≤ (cond μ A).real ((Z) j).cont + (cond μ A).real H at sum
  linarith only [sum,prob,cost,hole]
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

