import TangentLiveWindows
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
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
variable (A₀ : ℝ) (b : f.WeightConstants)
variable (tm : f.Timing P point l A₀ b)
local notation "X" => f.observedList P point l A₀ b tm
local notation "Z" => f.observedInner P point l A₀ b tm
variable {supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop}
    (ready : f.listReady P point l b supports)
local notation "pathY" => policyPath T i R N x (f.tests R x) P
local notation "holes" => (Finset.image (fun z => z-x) (slotSet U (Prod.fst (Prod.snd l))))
local notation "kill" => (ObservedWeightedTrials.kill (X))

/-- Parent coordinates. The outer boundary is allowed and each closed
hole is removed. All listed slots are used, including those not yet flagged. -/
def coarseRegion (R : ℕ) (r₀ : ℝ) (H : Finset (Cell d)) : Set (Cell d) :=
  {y | ‖y‖ ≤ 1.9*R ∧ avoidsAt H (5*r₀) y}

/-- At the coarse tag every enumerated cell is tracked. A flag at a live
tick would put this cell within ℓ/10 of a slot, contrary to clearance. -/
theorem coarse_live_clear (tag : l.1 = none) (w : W) (s : ℕ)
    (live : s < f.listKill P point l w) (z : U)
    (clear : avoidsAt holes (5*r) (z.val-x)) :
    ¬(f.traceTest E).flagged (through P w s) z.val := by
  intro flag
  have no := (firstRecordTick_spec
    (listInterrupt valU ptU (D) l (f.extra P l w) w) ((D).stop valU w)).2.1 s live
  have tr : z ∈ (D).tracked := by
    rw [tag]
    exact Finset.mem_univ _
  have marked : ((D).record w).flagged (D).spend s z := by
    rcases flag with fail|spent
    · exact .inl ⟨s,le_rfl,fail⟩
    · right
      change visitCap f.Cv E / 2 ≤ (f.monitor P U E w).visitsThrough s z
      rw [monitor_visits]
      exact spent
  have net : NetCovers valU l r z :=
    Classical.byContradiction fun bad => no (.inr (.inl ⟨z,Finset.mem_filter.mpr ⟨tr,marked⟩,bad⟩))
  obtain ⟨k,u,e,near⟩ := net
  have mm : u.val-x ∈ holes :=
    Finset.mem_image.mpr ⟨_,slot_mem l.2.1 k u e,rfl⟩
  have far := clear _ mm
  rw [dist_sub_right] at far
  change dist z.val u.val < r/10 at near
  linarith only [near,far,Nat.cast_nonneg (α:=ℝ) E]

set_option maxHeartbeats 1200000 in
/-- Full history on every word. A tile starting at s finishes testing
at s+h-1, strictly before the kill even when s+h equals the kill. -/
theorem coarse_trace_tiles (tag : l.1 = none)
    (enum : f.Enumerates R x U) (lat : TableInLattice T f.e)
    (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (fit : f.TileFit R l.1 J) (w : W) :
    TraceTiles ((Y) w) {y | y-x ∈ coarseRegion R r holes}
      (kill w) (hScale r) r (f.K*Real.log R) := by
  intro s complete mem
  have parent : dist ((Y) w s) x ≤ 2*R := by
    rw [dist_eq_norm]
    exact mem.1.trans (by linarith only [Nat.cast_nonneg (α:=ℝ) R])
  let z : U := ⟨(Y) w s,(enum _).mpr ⟨parent,f.trial_cell_lattice P lat w s⟩⟩
  have move := f.trial_window_move P l J hj step fit w s parent
  have one := tm.scale
  have hp := hScale_pos (zero_lt_one.trans_le one)
  have upper := fit.upper.trans (Nat.div_le_self ..)
  change s+hScale r ≤ f.listKill P point l w at complete
  let last := s+hScale r-1
  have endeq : s+hScale r = last+1 := by unfold last; omega
  have nf := f.coarse_live_clear P point l tag w last (by omega) z mem.2
  have near : dist ((Y) w s) z.val < r := by
    rw [show z.val = (Y) w s from rfl,dist_self]
    exact zero_lt_one.trans_le one
  exact ⟨hScale r,hp,le_rfl,f.trace_count_unflagged P w z.val one upper near endeq move nf,move⟩

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
