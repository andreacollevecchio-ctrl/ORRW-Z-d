import TangentSearch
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

local notation "S₀" => f.searchTime P point l A₀ b tm
local notation "passEvt" => f.entrancePass P point l A₀ b tm


/-- A directed entrance tube on live ticks only. The objective point and
initial location are fixed by the starting history. -/
def directed (j : ℕ) : Set (W) :=
  {w | let t := (X).start j w
       let k := (S₀) j w
       (∀ s, k ≤ s → s ≤ k+mB → s < kill w → dist ((Y) w s) ((Y) w t) < 2*B) ∧
       (k+mB < kill w → ∀ a, (X).label w t = some a →
         dist ((Y) w (k+mB)) ((Y) w t + B • f.direction (R:=R) point l a) ≤ B/8)}

include ready in
theorem directed_radius (w : W) (t s : ℕ) (a : Terms l)
    (one : 1 ≤ r)
    (near : dist ((Y) w s) ((Y) w t + B • f.direction (R:=R) point l a) ≤ B/8)
    (sep : 2*r^(0.992:ℝ) < 7*B/8) :
    r/2 < dist ((Y) w s) (f.tangentCentre P point l w t a) ∧
      dist ((Y) w s) (f.tangentCentre P point l w t a) < outerRad := by
  obtain ⟨_,_,_,_,_,_,geo,_⟩ := ready
  have ep := zero_lt_one.trans_le one
  have sm : B ≤ r := (Real.rpow_le_rpow_of_exponent_le one
      (by norm_num : (0.999:ℝ) ≤ 1)).trans (Real.rpow_one _).le
  let y := (Y) w t + B • f.direction (R:=R) point l a
  let z := f.tangentCentre P point l w t a
  have unit : ‖f.direction (R:=R) point l a‖ = 1 := by
    unfold direction
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm]
    have rad : dist (termPoint ptU l a) (termCentre l a).val = 16*r := geo.sphere a
    rw [rad,inv_mul_cancel₀ (by positivity)]
  have eq : dist z y = 63*r/4-B := by
    unfold z y tangentCentre
    rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,unit,mul_one,
      Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  change dist ((Y) w s) y ≤ B/8 at near
  change r/2 < dist ((Y) w s) z ∧ dist ((Y) w s) z < outerRad
  constructor
  · linarith only [eq,near,ep,sm,dist_triangle_left z y ((Y) w s),dist_comm ((Y) w s) z,
      dist_comm y ((Y) w s)]
  · linarith only [eq,near,sep,dist_triangle_right ((Y) w s) z y]

set_option maxHeartbeats 1600000 in
include ready in
theorem directed_pass (sep : 2*r^(0.992:ℝ) < 7*B/8) (time : 0 < mT)
    (j : ℕ) (w : W) (live : (X).start j w < kill w)
    (bound : (S₀) j w ≤ ((Z) j).hit w) (good : w ∈ f.directed P point l A₀ b tm j) :
    w ∈ (passEvt) j := by
  let t := (X).start j w
  let s := ((Z) j).hit w
  let k := (S₀) j w
  have spec := f.search_bounds P point l A₀ b tm j w
  obtain ⟨a,lab,_⟩ := (show weightedEligible ((X).label w) L₀ t from weightedStart_eligible j live)
  by_contra miss
  have late : s ≤ (G) j w := not_lt.mp (fun h => miss (Or.inl h))
  have alive : s < kill w := late.trans_lt (lt_of_not_ge (fun h => miss (Or.inr h)))
  have st : f.restartAt P l w t k := spec.2.2 (bound.trans_lt alive)
  have straight : s ≤ k+mB := by
    by_contra! lt
    exact (firstRecordTick_spec (f.atEnd P l w t) ((q).cut w t)).2.1 (k+mB)
      (lt.trans_le late) ⟨k,by omega,st,le_rfl⟩
  have small : dist ((Y) w s) ((Y) w t) < 2*B := good.1 s bound straight alive
  have endpoint (e : s = k+mB) :
      dist ((Y) w s) ((Y) w t + B • f.direction (R:=R) point l a) ≤ B/8 := by
    rw [e]; exact good.2 (e ▸ alive) _ lab
  have kh := st.2.1
  obtain ⟨_,timeout|fail|hit|other⟩ :=
    (firstRecordTick_spec ((q).ended w t) ((q).kill w)).2.2 alive
  · change t+(hScale r+mB+mT) ≤ s at timeout
    omega
  · change f.failedStage P point l A₀ w t s at fail
    rcases fail with ⟨_,none⟩|⟨p,_,st',bad⟩
    · exact none ⟨k,bound,st⟩
    have e := f.restart_unique P l w t p k st' st
    subst p
    rcases bad with ⟨_,ge⟩|⟨eq,c,lc,far⟩|⟨_,out|⟨c,lc,far⟩⟩
    · exact absurd ge (not_le.mpr small)
    · have es := Option.some.inj (lc.symm.trans lab)
      subst c
      exact absurd far (not_lt.mpr (endpoint eq))
    · omega
    · have es := Option.some.inj (lc.symm.trans lab)
      subst c
      exact absurd far (not_le.mpr (f.directed_radius P point l b ready w t s a tm.scale
        (endpoint (by omega)) sep).2)
  · change f.innerStage P point l w t s at hit
    obtain ⟨⟨p,_,st',le⟩,c,lc,tiny⟩ := hit
    have e := f.restart_unique P l w t p k st' st
    have es := Option.some.inj (lc.symm.trans lab)
    subst c
    exact absurd tiny (not_le.mpr (f.directed_radius P point l b ready w t s a tm.scale
      (endpoint (by omega)) sep).1)
  · have sm : B ≤ r := (Real.rpow_le_rpow_of_exponent_le tm.scale
      (by norm_num : (0.999:ℝ) ≤ 1)).trans (Real.rpow_one _).le
    exact f.same_near P point l A₀ b tm ready w t s a lab
      (by linarith only [sm,small,tm.scale]) other
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

