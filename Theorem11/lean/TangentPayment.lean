import TangentShadow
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

theorem hit_occStop (j : ℕ) :
    occupationStop (fun t w => policyHist R w t) ((Z) j).hit := by
  intro u v eq
  apply ((Z) j).stop u v
  intro a ha
  have m : a.val < ((List.ofFn u).take (((Z) j).hit u)).length := by
    rw [List.length_take,List.length_ofFn]
    exact lt_min ha a.isLt
  have same := List.getElem_of_eq eq m
  simpa only [policyHist,List.getElem_take,List.getElem_ofFn,Fin.eta] using same

theorem shifted_gain (u : W) (s len t : ℕ) (le : t ≤ s)
    (gain : b.c₀*(R:ℝ)^2/2 ≤ (((Finset.range len).filter
      (fun k => ‖(pathY) u (s+k)‖ < R)).card:ℝ)) :
    (q).gain u t (s+len) := by
  apply gain.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun k => s+k)
  · intro k hk
    obtain ⟨mem,paid⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,
      Nat.add_lt_add_left (Finset.mem_range.mp mem) _⟩,?_⟩
    change (Y) u (s+k) ∈ Metric.ball x R
    rw [Metric.mem_ball,dist_eq_norm]
    exact paid
  · intro k _ k' _ eq
    exact Nat.add_left_cancel eq

set_option maxHeartbeats 650000 in
include ready in
theorem earn_after_hit (j : ℕ) (u : W) (hit : u ∈ ((Z) j).occurred)
    (s len : ℕ) (le : ((Z) j).hit u ≤ s)
    (fit : s+len ≤ ((Z) j).hit u + 4*R^2)
    (before : ∀ k, ((Z) j).hit u ≤ k → k < s → k < (X).kill u →
      avoidsAt holes (5*r) ((pathY) u k))
    (clear : ∀ k < len, s+k < (X).kill u → avoidsAt holes (5*r) ((pathY) u (s+k)))
    (gain : s+len ≤ (X).kill u → b.c₀*(R:ℝ)^2/2 ≤
      (((Finset.range len).filter (fun k => ‖(pathY) u (s+k)‖ < R)).card:ℝ)) :
    u ∈ ((Z) j).cont := by
  apply (q).win_by u ((X).start j u) (s+len) hit fit
  · intro k hk last alive
    apply f.outside_no_label P point l b ready u k ?_ (zero_lt_one.trans_le tm.scale)
    rcases lt_or_ge k s with h|h
    · exact before k hk h alive
    · have a := clear (k-s) (by omega) (by rw [Nat.add_sub_of_le h]; exact alive)
      rwa [Nat.add_sub_of_le h] at a
  · intro hk
    exact f.shifted_gain P point l A₀ b u s len _ le (gain hk)

include ready in
theorem hit_clear (j : ℕ) (v : W) (occ : v ∈ ((Z) j).occurred)
    (alive : ((Z) j).hit v < (X).kill v) :
    avoidsAt holes (5*r) ((pathY) v (((Z) j).hit v)) := by
  have hit : f.innerStage P point l v ((X).start j v) (((Z) j).hit v) :=
    occ.2.resolve_left (not_le.mpr alive)
  obtain ⟨a,lab,_⟩ := hit.2
  obtain ⟨_,z,_,near,far⟩ := f.inner_location P point l A₀ b tm ready j v occ alive lab
  intro y hy
  have h := dist_triangle (z-x) ((pathY) v (((Z) j).hit v)) y
  have eq : dist (z-x) ((pathY) v (((Z) j).hit v)) = dist ((Y) v (((Z) j).hit v)) z := by
    unfold policyPath
    rw [dist_sub_right,dist_comm]; rfl
  rw [eq] at h
  linarith [far y hy,tm.scale]
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

