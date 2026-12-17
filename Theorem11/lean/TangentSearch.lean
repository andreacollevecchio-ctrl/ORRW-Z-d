import TangentCrossing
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

noncomputable def searchTime (j : ℕ) (w : W) :=
  firstRecordTick (f.restartAt P l w ((X).start j w)) (kill w)
local notation "S₀" => f.searchTime P point l A₀ b tm
local notation "passEvt" => f.entrancePass P point l A₀ b tm

theorem search_bounds (j : ℕ) (w : W) :
    (X).start j w ≤ (S₀) j w ∧ (S₀) j w ≤ kill w ∧
    ((S₀) j w < kill w → f.restartAt P l w ((X).start j w) ((S₀) j w)) := by
  obtain ⟨bd,_,yes⟩ := firstRecordTick_spec (f.restartAt P l w ((X).start j w)) (kill w)
  refine ⟨?_,bd,yes⟩
  rcases bd.lt_or_eq with lt|eq
  · exact (yes lt).1
  · unfold searchTime; rw [eq]; exact weightedStart_le j

theorem search_rule (j : ℕ) : ProposalStoppingRule ((S₀) j) := by
  intro u v h
  have eq := ((X).clockRules j).1 u v
    (shorten h (f.search_bounds P point l A₀ b tm j u).1)
  unfold searchTime
  rw [eq]
  exact firstRecordTick_stop (fun w => f.restartAt P l w ((X).start j u))
    _ (X).killStop (fun s a c p => f.restart_known P l p _ _ le_rfl) u v h

include ready in
theorem same_near (w : W) (t s : ℕ) (a : Terms l) (lab : (X).label w t = some a)
    (near : dist ((Y) w s) ((Y) w t) ≤ 32*r) :
    ¬ ∃ c, (X).label w s = some c ∧ (X).label w t ≠ some c := by
  rintro ⟨c,lc,ne⟩
  have ep := zero_lt_one.trans_le tm.scale
  have start := (f.same_visits P point l ready ep w t a).mp lab
  have later := (f.same_visits P point l ready ep w s c).mp lc
  obtain ⟨_,_,_,_,_,_,geo,_⟩ := ready
  have eq : c = a := weightedShort_sameBall (fun k : Terms l => (termCentre l k).val)
    _ ep geo.apart (Metric.mem_ball.mp later).le (Metric.mem_ball.mp start).le near
  exact ne (by rwa [eq])

set_option maxHeartbeats 1200000 in
include ready in
theorem no_early_cut (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (sr : E ≤ R) (move : (hScale r:ℝ)*J ≤ r) (spare : 2*hScale r ≤ visitCap f.Cv E)
    (j : ℕ) (w : W) (live : (X).start j w < kill w)
    (parent : dist ((Y) w ((X).start j w)) x ≤ 2*R) :
    (S₀) j w ≤ ((Z) j).hit w := by
  let t := (X).start j w
  let s := ((Z) j).hit w
  let k := t+hScale r-1
  have ep := zero_lt_one.trans_le tm.scale
  have hp : 0 < hScale r := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ep _)
  have ends : t+hScale r = k+1 := by omega
  have elig : weightedEligible ((X).label w) L₀ t := weightedStart_eligible j live
  by_contra! lt
  have before := (firstRecordTick_spec (f.restartAt P l w t) (kill w)).2.1
  change ∀ z < (S₀) j w, _ at before
  have al : s < kill w := lt.trans_le (f.search_bounds P point l A₀ b tm j w).2.1
  have early : s < t+hScale r := by
    by_contra! out
    obtain ⟨z,hz⟩ := f.live_restart P point l A₀ b tm ready J hj step sr move spare
      w t k ends (by omega) parent elig
    exact before z (hz.2.1.trans_le (out.trans lt.le)) hz
  obtain ⟨a,lab,_⟩ := elig
  obtain ⟨later,timeout|fail|hit|other⟩ :=
    (firstRecordTick_spec ((q).ended w t) ((q).kill w)).2.2 al
  all_goals change t < s at later
  · change t+(hScale r+mB+mT) ≤ s at timeout
    omega
  · change f.failedStage P point l A₀ w t s at fail
    rcases fail with ⟨late,_⟩|⟨z,le,hz,_⟩
    · omega
    · exact before z (le.trans_lt lt) hz
  · obtain ⟨⟨z,le,hz,_⟩,_⟩ := hit
    exact before z (le.trans_lt lt) hz
  · have mem : (policyAt P ((List.ofFn w).take s)).1 ∈ (through P w k).drop t := by
      apply List.mem_of_getElem? (i:=s-t)
      rw [List.getElem?_drop,Nat.add_sub_of_le later.le]
      exact through_get P w (by omega)
    have close : dist ((Y) w s) ((Y) w t) ≤ r :=
      band_displacement P w E (hScale r) t k J hj step sr move ends parent _ mem
    exact f.same_near P point l A₀ b tm ready w t s a lab (by linarith) other
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

