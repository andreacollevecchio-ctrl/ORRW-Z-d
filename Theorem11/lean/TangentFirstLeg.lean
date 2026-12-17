import TangentContinuation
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

def clearLeg (s m : ℕ) (target : Set (Cell d)) : Set (W) :=
  {u | (∀ k ≤ m, s+k < kill u → avoidsAt holes (5*r) ((pathY) u (s+k))) ∧
    (s+m < kill u → (pathY) u (s+m) ∈ target)}

theorem leg_known (s m : ℕ) (target : Set (Cell d)) (u v : W)
    (h : sameProposalPrefix u v (s+m)) :
    u ∈ f.clearLeg P point l A₀ b tm s m target ↔ v ∈ f.clearLeg P point l A₀ b tm s m target := by
  have live (k) (le : k ≤ m) : s+k < kill u ↔ s+k < kill v :=
    by rw [← not_le,← not_le]; exact not_congr (stop_iff (X).killStop (shorten h (by omega)))
  have eq (k) (le : k ≤ m) : (pathY) u (s+k) = (pathY) v (s+k) := by
    unfold policyPath
    rw [take_eq_of_prefix (shorten h (show s+k ≤ s+m by omega))]
  unfold clearLeg
  simp only [Set.mem_setOf_eq]
  refine and_congr (forall_congr' (fun k => forall_congr' (fun le => ?_))) ?_
  · rw [live k le,eq k le]
  · rw [live m le_rfl,eq m le_rfl]

include ready in
theorem leg_interrupted (j : ℕ) (v : W) (occ : v ∈ ((Z) j).occurred)
    (m : ℕ) (fit : m ≤ 4*R^2) (target : Set (Cell d))
    (clear : v ∈ f.clearLeg P point l A₀ b tm (((Z) j).hit v) m target)
    (dead : kill v ≤ ((Z) j).hit v + m) :
    v ∈ ((Z) j).cont := by
  let s := ((Z) j).hit v
  let t := (X).start j v
  let n := (q).finish v t
  have st : s ≤ n := (q).cut_finish v t
  rcases lt_or_ge n (kill v) with ltn|late
  · have endNow : (q).done v t n := (firstRecordTick_spec ((q).done v t) _).2.2 ltn
    change kill v ≤ s + m at dead
    have near := clear.1 (n-s) (by omega) (by rw [Nat.add_sub_of_le st]; exact ltn)
    rw [Nat.add_sub_of_le st] at near
    rcases endNow.2 with bad|ret|late|pay
    · exact (bad ⟨occ.1,occ.2.resolve_left (not_le.mpr (st.trans_lt ltn))⟩).elim
    · exact (ret (f.outside_no_label P point l b ready v n near (zero_lt_one.trans_le tm.scale))).elim
    · change s + 4*R^2 ≤ n at late
      omega
    · exact Or.inr pay
  · exact Or.inl late
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

