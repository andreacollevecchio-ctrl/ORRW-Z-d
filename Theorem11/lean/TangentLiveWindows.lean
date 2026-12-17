import TangentTranslatedBall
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
variable {supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop}
    (ready : f.listReady P point l b supports)
local notation "pathY" => policyPath T i R N x (f.tests R x) P
local notation "holes" => (Finset.image (fun z => z-x) (slotSet U (Prod.fst (Prod.snd l))))
local notation "kill" => (ObservedWeightedTrials.kill (X))

local notation "mT" => (⌈A₀*r^2⌉₊)
local notation "outerRad" => (63*r/4-2*r^(0.992:ℝ))
local notation "center" => (fun j w a => f.tangentCentre P point l w (ObservedWeightedTrials.start (X) j w) a)

local notation "gap" => (fun j w => InnerHit.hit ((Z) j) w - (G) j w)
local notation "rad" => (fun j v a => center j v a - x)


/-- A tracked centre in the forbidden ball is neither failed nor spent
at any earlier tick. No assumption on the terminal flag set is used. -/
theorem list_live_unflagged (w : W) (s : ℕ) (live : s < f.listKill P point l w)
    (a : Terms l) (z : U) (tr : z ∈ (D).tracked)
    (clear : dist z.val (termPoint ptU l a) < 16*r-1/r^2) :
    ¬(f.traceTest E).flagged (through P w s) z.val := by
  intro flag
  have no := (firstRecordTick_spec
    (listInterrupt valU ptU (D) l (f.extra P l w) w) ((D).stop valU w)).2.1 s live
  have marked : ((D).record w).flagged (D).spend s z := by
    rcases flag with fail|spent
    · exact .inl ⟨s,le_rfl,fail⟩
    · right
      change visitCap f.Cv E / 2 ≤ (f.monitor P U E w).visitsThrough s z
      rw [monitor_visits]
      exact spent
  exact no (.inr (.inr (.inr ⟨z,Finset.mem_filter.mpr ⟨tr,marked⟩,a,clear⟩)))

theorem list_live_prior (w : W) (s : ℕ) (live : s < f.listKill P point l w) :
    ¬ f.priorBad R x (f.tests R x) l.1 (through P w s) :=
  (firstRecordTick_spec (fun t => f.priorBad R x (f.tests R x) l.1 (through P w t))
    (endpoint P w)).2.1 s (live.trans_le (f.kill_before P point l w).1)

/-- Conditions for the historical tiles at one of the two scales. -/
structure TileFit (R : ℕ) (tag : Option f.g.Tag) (J : ℝ) : Prop where
  parent : J ≤ R
  small : 33*(f.scale R tag:ℝ) ≤ 0.2*R
  fine : 33*(rScale d R:ℝ) ≤ f.g.ξ*R
  upper : f.scale R tag ≤ R/f.g.Q
  fastPos : 0 < hScale (rScale d (R/f.g.Q:ℕ))
  fastLe : hScale (rScale d (R/f.g.Q:ℕ)) ≤ hScale (f.scale R tag)
  move : (hScale (f.scale R tag):ℝ)*J ≤ (f.scale R tag:ℝ)/400

theorem trial_window_move (J : ℝ) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (fit : f.TileFit R l.1 J) (w : W) (s : ℕ) (loc : dist ((Y) w s) x ≤ 2*R)
    (t : ℕ) (st : s ≤ t) (lt : t < s+hScale r) :
    dist ((Y) w t) ((Y) w s) ≤ r/400 := by
  have inside : ‖(pathY) w s‖ ≤ 2*R := by rwa [dist_eq_norm] at loc
  have room : ‖(pathY) w s‖ + (hScale r:ℝ)*J ≤ 3*R := by
    linarith only [inside,fit.move,fit.small,Nat.cast_nonneg (α:=ℝ) R]
  have bound := path_move P w s (hScale r) J (3*R) hj step
    (by linarith only [fit.parent]) room (t-s) (by omega)
  rw [Nat.add_sub_of_le st] at bound
  change dist ((Y) w t-x) ((Y) w s-x) ≤ _ at bound
  rw [dist_sub_right] at bound
  exact bound.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show t-s ≤ hScale r by omega)) hj).trans fit.move)

variable (rateQ : Cell d → ℝ≥0) (par : FineEscapeParams)
    (ok : f.listReady P point l b (f.escapeSupportAt rateQ R x par))

set_option maxHeartbeats 1900000 in
include ok in
/-- The translated region is frozen at the observed trial start on v.
All complete historical tiles on any word w are available before its own
list kill. This includes visits before the chosen gate and trial start. -/
theorem tangent_trace_tiles (enum : f.Enumerates R x U) (lat : TableInLattice T f.e)
    (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (fit : f.TileFit R l.1 J)
    (ρ : ℝ) (mode : ρ ≤ outerRad ∨
      (ρ ≤ 63*r/4 ∧ 2016*‖f.e.symm.toContinuousLinearMap‖^2 ≤ r))
    (j : ℕ) (v : W) (a : Terms l) (lab : (X).label v ((X).start j v) = some a) (w : W) :
    TraceTiles ((Y) w) {y | y-x ∈ Metric.ball (rad j v a) ρ}
      (kill w) (hScale r) r (f.K*Real.log R) := by
  intro s complete mem
  have inside : dist ((Y) w s) (center j v a) < ρ := by
    change dist ((Y) w s-x) (center j v a-x) < ρ at mem
    rwa [dist_sub_right] at mem
  have parent := (f.tangent_location P point l A₀ b tm rateQ par ok lat ρ mode fit.small
    j v a lab _ (f.trial_cell_lattice P lat w s) inside).2.2.2.1
  have move := f.trial_window_move P l J hj step fit w s parent
  have one := tm.scale
  have hp := hScale_pos (zero_lt_one.trans_le one)
  have upper := fit.upper.trans (Nat.div_le_self ..)
  change s+hScale r ≤ f.listKill P point l w at complete
  rcases f.tangent_window_choice P point l A₀ b tm rateQ par ok enum lat ρ mode fit.small
      fit.fine j v a lab _ (f.trial_cell_lattice P lat w s) inside with
    ⟨z,tr,near,clear⟩|⟨tag,eq,band⟩
  · let last := s+hScale r-1
    have endeq : s+hScale r = last+1 := by unfold last; omega
    have nf := f.list_live_unflagged P point l w last (by omega) a z tr clear
    exact ⟨hScale r,hp,le_rfl,f.trace_count_unflagged P w z.val one upper near endeq move nf,move⟩
  · let h := hScale (rScale d (R/f.g.Q:ℕ))
    have positive : 0 < h := fit.fastPos
    have short : h ≤ hScale r := fit.fastLe
    let last := s+h-1
    have endeq : s+h = last+1 := by unfold last; omega
    have prior := f.list_live_prior P point l w last (by omega)
    rw [eq] at prior
    exact ⟨h,positive,short,f.trace_count_band P w tag one (Nat.cast_le.mpr fit.upper)
      endeq (by omega) band prior,fun u hu lt => move u hu (by omega)⟩

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
