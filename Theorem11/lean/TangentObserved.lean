import TangentStages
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

structure Timing : Prop where
  scale : 1 ≤ r
  pos : 0 < (q).limit
  size : ((q).limit:ℝ) ≤ b.H*r^2

theorem timing (one : 1 ≤ r) (ha : 0 ≤ A₀) (hb : A₀+5 ≤ b.H) :
    f.Timing P point l A₀ b := by
  have ep : 0 < r := by linarith
  have he : 0 < hScale r := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ep _)
  have h1 : (hScale r:ℝ) ≤ 2*r^2 := by
    rw [← Real.rpow_natCast]
    exact (ceil_rpow_le one (by norm_num : (0:ℝ) ≤ 0.04)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) (by norm_num))
  have ba : B ≤ r := by
    exact (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (0.999:ℝ) ≤ 1)).trans
      (Real.rpow_one _).le
  have h2 : (mB:ℝ) ≤ 2*r^2 := by
    exact (ceil_le_two (one_le_pow₀ (Real.one_le_rpow one (by norm_num : (0:ℝ) ≤ 0.999)))).trans
      (by gcongr; exact ba)
  have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ A₀*r^2)).le
  refine ⟨one,?_,?_⟩
  · change 0 < hScale r + mB + ⌈A₀*r^2⌉₊
    omega
  · change ((hScale r + mB + ⌈A₀*r^2⌉₊ : ℕ):ℝ) ≤ _
    push_cast
    linarith only [h1,h2,h3,one_le_pow₀ one (n:=2),mul_le_mul_of_nonneg_right hb (sq_nonneg r)]

variable (tm : f.Timing P point l A₀ b)
noncomputable def observedList (tm : f.Timing P point l A₀ b) :
    ObservedWeightedTrials (Rows I L) (Terms l) (N+1+(hScale (R:ℝ)+1)) L₀ M₀
      (D).ell b.H (b.c₀*(R:ℝ)^2/2) :=
  (q).process L₀ M₀ r b.H (f.parent_cap P point l) tm.pos tm.size

local notation "X" => f.observedList P point l A₀ b tm

noncomputable def observedInner (tm : f.Timing P point l A₀ b) (j : ℕ) :
    InnerHit (f.observedList P point l A₀ b tm) j :=
  (q).hitData L₀ M₀ r b.H (f.parent_cap P point l) tm.pos tm.size j

theorem record_identity (supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop)
    (ready : f.listReady P point l b supports) :
    (∀ u, (X).kill u = listStop valU ptU (D) l (f.extra P l u) u) ∧
    ∀ u t j, (X).label u t = some j ↔ ((D).record u).visits t (termCentre l j) :=
  ⟨fun _ => rfl, f.same_visits P point l ready (zero_lt_one.trans_le tm.scale)⟩

theorem padded_report (j : ℕ) (u : W) (dead : ¬ (X).start j u < (X).kill u) :
    (X).duration j u = 0 ∧ (X).success j u = 0 := by
  have eq : (X).start j u = (X).kill u := (weightedStart_le j).antisymm (not_lt.mp dead)
  change (((X).result j u).shortEnd - (X).start j u : ℕ) = (0:ℝ) ∧
    (if ((X).result j u).success then (1:ℝ) else 0) = 0
  simp [ObservedWeightedTrials.result,weightedReportAt,eq]
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

