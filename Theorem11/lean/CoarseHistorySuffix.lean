import CoarseHistoryPrice
import OuterRetryExport
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C)
local notation "W" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "Y" => policyPath T i R N c C P

set_option maxHeartbeats 1300000 in
/-- Pass from physical historical tiles to the marked retry predicate on
every padded suffix. Membership is used strictly before the exit or kill. -/
theorem coarse_suffix_certificates (Q : ℕ) (τ : (W) → ℕ)
    (stop : ProposalStoppingRule τ) (cb : ∀ v, τ v ≤ N+1+(hScale (R:ℝ)+1))
    (region : Set (Cell d)) (z : Cell d) (J ρ r K Bp : ℝ) (h m : ℕ)
    (reg : ∀ y ∈ region, ‖y‖ ≤ ρ) (step : ∀ row s, dist (tick T row s).1 s.1 ≤ J)
    (fit : ρ+J ≤ 4*(R:ℝ)) (hr : 1 ≤ r) (hk : 0 ≤ K) (hv : 1 ≤ Real.log R)
    (hw : (h:ℝ) ≤ r) (hp : 0 < h) (size : 15*h ≤ freshH m)
    (price : (K+40000*coarseMassCost d Q K)*Real.log R ≤ Bp*Real.log m)
    (ball : ∀ y : Cell d, y-c ∈ region → dist y z ≤ 4*Q*r)
    (tiles : ∀ v : W, TraceTiles (absoluteCell P v) {y | y-c ∈ region} (τ v) h r (K*Real.log R))
    (w : W) (k : ℕ) (active : k < τ w) :
    let p := (List.ofFn w).take k
    let D : Set (Cell d) := {y | y-c ∈ region}
    let kill := policyRegionKill T (policyAt P p).1 D (suffixTerminal τ w k m)
    ∀ x j, j+freshH m ≤ kill x →
      ∃ cert : ℕ → Prop, (13:ℝ)/20 * freshH m ≤ rc cert j (freshH m) ∧
        ∀ t, j ≤ t → t < j+freshH m → cert t →
          outerMarkedPotential T i R N c C P p D Bp x t := by
  intro p D kill x j complete
  let v := suffixExtend w k m x
  have activeV : k < τ v := suffixExtend_active w k x _ stop active
  have lim : kill x ≤ min m (τ v-k) := (firstRecordTick_spec _ _).1
  have stay (t : ℕ) (ht : t < j+freshH m) : absoluteCell P v (k+t) ∈ D := by
    change (Y) v (k+t) ∈ region
    rw [show (Y) v (k+t) = (run T (policyAt P p).1 ((List.ofFn x).take t)).1-c from
      outer_suffix_path i R N c C P J ρ step fit region reg w k τ cb x activeV.le t
        (show t ≤ kill x by omega)]
    exact not_not.mp ((firstRecordTick_spec _ _).2.1 t (show t < kill x by omega))
  let cert := TraceSmall (absoluteCell P v) r (K*Real.log R)
  refine ⟨fun t => cert (k+t), ?_, ?_⟩
  · rw [rc_shift]
    apply marked_local_density_of_tiles _ _ _ _ size
    intro a ba ah
    have mem : absoluteCell P v a ∈ D := by
      simpa only [Nat.add_sub_of_le (show k ≤ a by omega)] using stay (a-k) (by omega)
    obtain ⟨l,lp,le,density,_⟩ := tiles v a (by omega) mem
    exact ⟨l,lp,le,density⟩
  · intro t _ upper good
    have fit' : k+t ≤ N+1+(hScale (R:ℝ)+1) := by have := cb v; omega
    have pre := suffixExtend_take_append w k t x (by omega : t ≤ m) fit'
    change potentialAt ((policyCells (policyAt P (p++(List.ofFn x).take t))).filter (· ∈ D))
      (policyAt P (p++(List.ofFn x).take t)).1.1 ≤ Bp*Real.log m
    unfold p
    rw [← pre]
    apply le_trans _ price
    apply coarse_trace_potential (Q:=Q) hr hk hv hw (show k+t < τ v by omega)
      (z:=z) (fun y hy => ball y hy) (tiles v) _ _ (fun _ hu => (Finset.mem_filter.mp hu).2) good
    intro y hy
    obtain ⟨a,ha,eq⟩ := policyCells_seen P v (k+t) fit' y (Finset.mem_filter.mp hy).1
    exact ⟨a,ha,sub_left_inj.mp eq⟩

end OuterEntrance
end ORRW.Theorem11.Coupling
