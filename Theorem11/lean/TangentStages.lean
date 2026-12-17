import TangentRecord
import TangentHit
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

def restartAt (u : W) (t k : ℕ) : Prop :=
  t ≤ k ∧ k < t+hScale r ∧
  Relaxed (f.tests E x) (through P u k) k ∧
  ∀ j, t ≤ j → j < k → ¬Relaxed (f.tests E x) (through P u j) j

noncomputable def direction (j : Terms l) : Cell d :=
  (16*r)⁻¹ • (termPoint ptU l j - (termCentre l j).val)

noncomputable def tangentCentre (u : W) (t : ℕ) (j : Terms l) : Cell d :=
  (Y) u t + (63*r/4) • f.direction (R:=R) point l j

def failedStage (A₀ : ℝ) (u : W) (t s : ℕ) : Prop :=
  (t+hScale r ≤ s ∧ ¬∃ k ≤ s, f.restartAt P l u t k) ∨
  ∃ k ≤ s, f.restartAt P l u t k ∧
    ((s ≤ k+mB ∧ 2*B ≤ dist ((Y) u s) ((Y) u t)) ∨
     (s = k+mB ∧ ∃ j, f.visitLabel P l u t = some j ∧
       B/8 < dist ((Y) u s) ((Y) u t + B • f.direction (R:=R) point l j)) ∨
     (k+mB ≤ s ∧
       (k+mB+⌈A₀*r^2⌉₊ ≤ s ∨ ∃ j, f.visitLabel P l u t = some j ∧
        63*r/4-2*r^(0.992:ℝ) ≤ dist ((Y) u s) (f.tangentCentre P point l u t j))))

def innerStage (u : W) (t s : ℕ) : Prop :=
  (∃ k ≤ s, f.restartAt P l u t k ∧ k+mB ≤ s) ∧
  ∃ j, f.visitLabel P l u t = some j ∧
    dist ((Y) u s) (f.tangentCentre P point l u t j) ≤ r/2

theorem restart_known {s : ℕ} {u v : W} (h : sameProposalPrefix u v s) (t k : ℕ) (le : k ≤ s) :
    f.restartAt P l u t k ↔ f.restartAt P l v t k := by
  have eq (j : ℕ) (hj : j ≤ s) : through P u j = through P v j := by
    unfold through
    rw [proposalReadPrefix_eq j u v (shorten h hj)]
  unfold restartAt
  rw [eq k le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact forall_congr' (fun j => forall_congr' (fun _ => forall_congr'
    (fun lt => by rw [eq j (lt.le.trans le)])))

theorem stages_known (A₀ : ℝ) (t s : ℕ) (lt : t < s) (u v : W)
    (h : sameProposalPrefix u v s) :
    (f.failedStage P point l A₀ u t s ↔ f.failedStage P point l A₀ v t s) ∧
    (f.innerStage P point l u t s ↔ f.innerStage P point l v t s) := by
  have e (j : ℕ) (le : j ≤ s) : (Y) u j = (Y) v j := by
    unfold absoluteCell
    rw [proposalReadPrefix_eq j u v (shorten h le)]
  have a : (∃ k ≤ s, f.restartAt P l u t k) ↔ ∃ k ≤ s, f.restartAt P l v t k :=
    exists_congr fun k => and_congr_right (f.restart_known P l h t k)
  simp only [failedStage,innerStage,tangentCentre,a,e t lt.le,e s le_rfl,
    f.label_known P l t u v (shorten h lt.le)]
  constructor
  · exact or_congr Iff.rfl (exists_congr fun k => and_congr_right fun hk =>
      and_congr (f.restart_known P l h t k hk) Iff.rfl)
  · exact and_congr (exists_congr fun k => and_congr_right fun hk =>
      and_congr (f.restart_known P l h t k hk) Iff.rfl) Iff.rfl

noncomputable def schedule (A₀ c₀ : ℝ) : Plan (Rows I L) (Terms l) (N+1+(hScale (R:ℝ)+1)) where
  kill := f.listKill P point l
  label := f.visitLabel P l
  parent := f.pays P
  abort := f.failedStage P point l A₀
  inner := f.innerStage P point l
  limit := hScale r + mB + ⌈A₀*r^2⌉₊
  long := 4*R^2
  reward := c₀*(R:ℝ)^2/2
  stop := f.list_observed P U ptU l
  bound := fun w => (f.kill_bound P point l w).trans (Nat.le_add_right ..)
  labels := f.label_known P l
  visits := by
    intro t u v h
    unfold pays absoluteCell
    rw [proposalReadPrefix_eq t u v h]
  stage := f.stages_known P point l A₀
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

