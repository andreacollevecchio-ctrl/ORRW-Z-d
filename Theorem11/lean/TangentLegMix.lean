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

set_option maxHeartbeats 900000 in
include ready in
theorem combine_legs (μ : Measure (W)) [IsProbabilityMeasure μ]
    (j : ℕ) (v : W) (occ : v ∈ ((Z) j).occurred) (pos : μ (histAtom ((Z) j).hit v) ≠ 0)
    (target : Set (Cell d)) (m : ℕ) (fit : m ≤ 4*R^2) (a p : ℝ)
    (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (first : a ≤ (cond μ (histAtom ((Z) j).hit v)).real
      (f.clearLeg P point l A₀ b tm (((Z) j).hit v) m target))
    (second : ∀ u ∈ histAtom ((Z) j).hit v,
      u ∈ f.clearLeg P point l A₀ b tm (((Z) j).hit v) m target →
      ((Z) j).hit v + m < kill u →
      μ (histAtom (fun _ => ((Z) j).hit v + m) u) ≠ 0 →
      p ≤ (cond μ (histAtom (fun _ => ((Z) j).hit v + m) u)).real ((Z) j).cont) :
    p*a ≤ (cond μ (histAtom ((Z) j).hit v)).real ((Z) j).cont := by
  let s := ((Z) j).hit v
  let F := histAtom ((Z) j).hit v
  let H : (W) → ℕ × List (Rows I L) := stoppedProposalHistory (fun _ => s+m)
  let good := f.clearLeg P point l A₀ b tm s m target
  let win := ((Z) j).cont
  have pref (u w : W) (hw : w ∈ H ⁻¹' {H u}) : sameProposalPrefix w u (s+m) := by
    have eq : (List.ofFn w).take (s+m) = (List.ofFn u).take (s+m) :=
      congrArg Prod.snd (show H w = H u from hw)
    intro k hk
    have bnd : k.val < ((List.ofFn w).take (s+m)).length := by
      rw [List.length_take,List.length_ofFn]; exact lt_min hk k.isLt
    simpa only [List.getElem_take,List.getElem_ofFn,Fin.eta] using List.getElem_of_eq eq bnd
  have time (u) (hu : u ∈ F) : ((Z) j).hit u = s := (atom_take_eq _ hu).1
  have sub (u) (hu : u ∈ F) : H ⁻¹' {H u} ⊆ F := by
    intro w hw
    have h := shorten (pref u w hw) (Nat.le_add_right s m)
    have eq : ((Z) j).hit w = s := by
      rw [← time u hu]
      exact ((Z) j).stop u w fun i hi => (h i (by rwa [time u hu] at hi)).symm
    change stoppedProposalHistory _ _ = _
    exact Eq.trans (b:=stoppedProposalHistory ((Z) j).hit u)
      (by unfold stoppedProposalHistory; rw [eq,time u hu,take_eq_of_prefix h]) hu
  have mix := mix_integrals μ F pos H sub (good.indicator (fun _ => p))
    (win.indicator (fun _ => (1:ℝ))) (by
      intro u hu C nz
      have iff (w) (hw : w ∈ C) : w ∈ good ↔ u ∈ good :=
        f.leg_known P point l A₀ b tm s m target w u (pref u w hw)
      by_cases ok : u ∈ good
      · have inc : C ⊆ good := fun w hw => (iff w hw).mpr ok
        rw [event_on_atom μ nz inc]
        rcases lt_or_ge (s+m) (kill u) with al|dead
        · rw [indicator_mean,mul_one]
          exact second u hu ok al nz
        · have all : C ⊆ win := by
            intro w hw
            have mem := sub u hu hw
            have hit := (((Z) j).occurred_det _ _ mem).mpr occ
            apply f.leg_interrupted P point l A₀ b tm ready j w hit m fit target
            · rw [time w mem]
              exact inc hw
            · rw [time w mem,stop_iff (X).killStop (pref u w hw)]
              exact dead
          rw [event_on_atom μ nz all]
          exact p1
      · have no : ∀ w ∈ C, w ∉ good := fun w hw => mt (iff w hw).mp ok
        rw [event_off_atom μ no,indicator_mean,mul_one]
        exact measureReal_nonneg)
  rw [indicator_mean,indicator_mean,mul_one,mul_comm] at mix
  exact (mul_le_mul_of_nonneg_left first p0).trans mix
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

