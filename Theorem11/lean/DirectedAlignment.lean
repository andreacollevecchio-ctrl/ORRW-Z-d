import DirectedUniformLaw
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

local notation "gap" => (fun j w => InnerHit.hit ((Z) j) w - (G) j w)
local notation "rad" => (fun j v a => center j v a - x)

local notation "S₀" => f.searchTime P point l A₀ b tm

theorem search_displacement (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (sr : E ≤ R) (move : (hScale r:ℝ)*J ≤ B/32)
    (j : ℕ) (u : W) (restart : f.restartAt P l u ((X).start j u) ((S₀) j u))
    (parent : dist ((Y) u ((X).start j u)) x ≤ 2*R) :
    dist ((Y) u ((S₀) j u)) ((Y) u ((X).start j u)) ≤ B/32 ∧
      dist ((Y) u ((S₀) j u)) x ≤ 3*R := by
  let t := (X).start j u
  let k := (S₀) j u
  have kt : t ≤ k := restart.1
  have kh : k-t ≤ hScale r := by have a : k < t+hScale r := restart.2.1; omega
  have le : r ≤ R := Nat.cast_le.mpr sr
  have br : B ≤ r := (Real.rpow_le_rpow_of_exponent_le tm.scale
    (by norm_num : (0.999:ℝ) ≤ 1)).trans (Real.rpow_one _).le
  have small : B/32 ≤ (R:ℝ) := by linarith only [br,le,tm.scale]
  have inside (v : St (Cell d) I) (hv : v.1 ∈ Metric.closedBall x (2*(R:ℝ)))
      (rows : List (Rows I L)) (hl : rows.length ≤ hScale r) :
      (run T v rows).1 ∈ Metric.closedBall x (4*(R:ℝ)) := by
    rw [Metric.mem_closedBall] at hv ⊢
    have len : (rows.length:ℝ) ≤ hScale r := by exact_mod_cast hl
    linarith only [hv,small,move,dist_triangle (run T v rows).1 v.1 x,
      ORRW.ChildRestriction.run_dist T J step rows v,mul_le_mul_of_nonneg_right len hj,
      Nat.cast_nonneg (α:=ℝ) R]
  have disp := policy_window_disp T J hj step (fun p => (policyAt P p).1)
    (Metric.closedBall x (4*(R:ℝ))) (Metric.closedBall x (2*(R:ℝ))) (hScale r)
    (fun p row land => policyAt_step (freshSetup T _) _ _ P p row land) inside
    (List.ofFn u) t (Metric.mem_closedBall.mpr parent) (k-t) kh
  rw [Nat.add_sub_of_le kt] at disp
  have near : dist ((Y) u k) ((Y) u t) ≤ B/32 :=
    disp.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kh) hj).trans move)
  exact ⟨near,(dist_triangle _ ((Y) u t) _).trans
    ((add_le_add (near.trans small) parent).trans (by linarith))⟩

set_option maxHeartbeats 1200000 in
theorem flight_directed (j : ℕ) (u : W) (a : Terms l)
    (lab : (X).label u ((X).start j u) = some a)
    (near : dist ((Y) u ((S₀) j u)) ((Y) u ((X).start j u)) ≤ B/32) :
    histAtom ((S₀) j) u ∩
      entranceFlight P ((S₀) j u) mB B (B • f.direction (R:=R) point l a) ⊆
        f.directed P point l A₀ b tm j := by
  rintro w ⟨atom,flight⟩
  let t := (X).start j u
  let k := (S₀) j u
  have bound (v) := (f.search_bounds P point l A₀ b tm j v).2.1.trans ((X).killBound v)
  have rule := f.search_rule P point l A₀ b tm j
  have hes := history_eq_of_hit (X) j rule bound
    (fun v => (f.search_bounds P point l A₀ b tm j v).1) atom
  obtain ⟨ek,pk⟩ := atom_take_eq ((S₀) j) atom
  obtain ⟨et,pt⟩ := atom_take_eq ((X).start j) (w:=u) (v:=w) hes
  have pref := shorten (prefix_of_hist rule bound atom) (f.search_bounds P point l A₀ b tm j u).1
  have same : (X).label w t = some a := (f.label_known P l t w u pref).trans lab
  have close : dist ((Y) w k) ((Y) w t) ≤ B/32 := by
    unfold absoluteCell t k
    rw [pk,pt]; exact near
  have bp : 0 < B := Real.rpow_pos_of_pos (zero_lt_one.trans_le tm.scale) _
  have last := (X).killBound w
  change (∀ s, (S₀) j w ≤ s → s ≤ (S₀) j w+mB → s < kill w →
      dist ((Y) w s) ((Y) w ((X).start j w)) < 2*B) ∧
    ((S₀) j w+mB < kill w → ∀ a', (X).label w ((X).start j w) = some a' →
      dist ((Y) w ((S₀) j w+mB)) ((Y) w ((X).start j w) + B • f.direction (R:=R) point l a') ≤ B/8)
  rw [ek,et]
  constructor
  · intro s hs hi live
    have eq : k+(s-k) = s := Nat.add_sub_of_le hs
    have h := flight.1 (s-k) (Nat.sub_le_iff_le_add'.mpr hi)
      (eq.le.trans (live.le.trans last))
    change dist ((Y) w (k+(s-k))) ((Y) w k) ≤ _ at h
    rw [eq] at h
    exact (dist_triangle _ ((Y) w k) _).trans_lt (by linarith only [close,h,bp])
  · intro live a' label
    have aa : a' = a := Option.some.inj (label.symm.trans same)
    subst a'
    have h := flight.2 (live.le.trans last)
    apply (dist_triangle _ ((Y) w k + B • f.direction (R:=R) point l a) _).trans
    rw [dist_add_right]
    exact (add_le_add h close).trans (by linarith only [bp])

set_option maxHeartbeats 1000000 in
include ready in
theorem directed_mass [MeasurableSpace L] [Fintype L] [Fintype I] [MeasurableSingletonClass L]
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (law : FlightLaw f T ν R E)
    (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (sr : E ≤ R) (move : (hScale r:ℝ)*J ≤ B/32)
    (j : ℕ) (u : W) (live : (S₀) j u < kill u)
    (restart : f.restartAt P l u ((X).start j u) ((S₀) j u))
    (parent : dist ((Y) u ((X).start j u)) x ≤ 2*R)
    (positive : (words ν (N+1+(hScale (R:ℝ)+1))) (histAtom ((S₀) j) u) ≠ 0) :
    r^(-0.0001:ℝ) ≤ (cond (words ν (N+1+(hScale (R:ℝ)+1))) (histAtom ((S₀) j) u)).real
      (f.directed P point l A₀ b tm j) := by
  have al := restart.1.trans_lt live
  obtain ⟨a,lab,_⟩ := (show weightedEligible ((X).label u) L₀ ((X).start j u) from
    weightedStart_eligible j al)
  obtain ⟨close,inside⟩ := f.search_displacement P point l A₀ b tm J hj step sr move j u restart parent
  obtain ⟨_,_,_,_,_,_,geo,_⟩ := ready
  have ep := zero_lt_one.trans_le tm.scale
  have unit : ‖f.direction (R:=R) point l a‖ = 1 := by
    unfold direction
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm]
    have sph : dist (termPoint ptU l a) (termCentre l a).val = 16*r := geo.sphere a
    rw [sph,inv_mul_cancel₀ (by positivity)]
  have target : ‖B • f.direction (R:=R) point l a‖ = B := by
    rw [norm_smul,unit,mul_one,Real.norm_eq_abs]
    exact abs_of_nonneg (Real.rpow_nonneg ep.le _)
  have mass := law i N x P _ (f.search_rule P point l A₀ b tm j) u
    (live.le.trans ((X).killBound u)) restart.2.2.1 inside positive _ target
  exact mass.trans (cond_real_mono_on _ (Set.to_countable _).measurableSet positive
    (f.flight_directed P point l A₀ b tm j u a lab close))
end Family
end ORRW.Theorem11.Coupling.OuterEntrance
