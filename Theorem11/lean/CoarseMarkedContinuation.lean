import CoarseHistoryRetry
import CoarseVisitTransfer
import SplitContinuationWork
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

open ORRW.ControllerTriggers ORRW.InnerHitContinuation
namespace Family
variable {d : ℕ} {I L F : Type*} [MeasurableSpace L] (f : Family d)

variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSingletonClass L]

set_option maxHeartbeats 2200000 in
/-- Coarse continuation on every observed live inner-hit atom. The earlier
child bounds supply the fresh side, and the actual list clock supplies the
marked tiles. GateSupply fixes the motion before any list is examined. -/
theorem coarse_continuation (hd : 1 ≤ d) {T : Table (Cell d) I L}
    (G : Geometry F T) (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (lat : TableInLattice T f.e)
    (R0 : ℕ) (b : f.WeightConstants) (A₀ : ℝ) (par : FineEscapeParams)
    (c₀ : b.c₀ = 1/50) (half : b.factor none = 1/2) :
    f.CoarseContinuation T G.root R0 b A₀ G.step par := by
  intro C cp
  obtain ⟨a₁,low,lt,M,retry⟩ := coarse_retry_of_tiles hd G noLoop holdHalf step f.e lat
    f.g.Q f.Cv f.K C b.cv f.trace_K_nonneg cp.le R0
  obtain ⟨M',sizes⟩ := eventually_atTop.mp (f.coarse_fit hd G.step G.step_nonneg)
  refine ⟨ENNReal.ofReal a₁,max M M',ENNReal.ofReal_lt_one.mpr lt,?_⟩
  intro a ha _ near ν R big q prior earlier entry _ Ξ ms β supply
    n point _ m _ i x M₀ _ N P U enum supports l tag ready tm
  have threshold : a₁ ≤ a.toReal := by
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ha) near
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ a₁)] at h
  have fit : f.CoarseFit R l.1 G.step := by rw [tag]; exact sizes R (by omega)
  let e := f.scale R l.1
  let τ := (f.observedList P point l A₀ b tm).kill
  let holes := Finset.image (fun z => z-x) (slotSet U l.2.1)
  let region := coarseRegion R e holes
  have rule : ProposalStoppingRule τ :=
    f.list_observed P U (fun j : U => point j.val) l
  have cb : ∀ w, τ w ≤ N+1+(hScale (R:ℝ)+1) :=
    fun w => (f.kill_bound P point l w).trans (Nat.le_add_right ..)
  have short : (hScale e:ℝ) ≤ e := by
    have le : 1 ≤ (e:ℝ) := tm.scale
    exact_mod_cast (show hScale e ≤ e by
      apply Nat.ceil_le.mpr
      exact (Real.rpow_le_rpow_of_exponent_le le (by norm_num : (0.04:ℝ) ≤ 1)).trans
        (Real.rpow_one _).le)
  have reg : ∀ y ∈ region, ‖y‖ ≤ 1.9*R := fun _ h => h.1
  have offset : PolicyOffsetRetryWeak T i R N x (f.tests R x) P ν τ region e :=
    retry a ha threshold R (by omega)
      (fun j lo hi => childData_of_windowTest_bounds T a ha f.Cv _ f.K j f.g.k₁ f.lattice
        (earlier j lo hi))
      prior i N x _ P τ rule cb region e fit.lower tm.scale fit.mesh fit.tiles.parent
      fit.logR short reg
      (f.coarse_trace_tiles P point l A₀ b tm tag enum lat G.step entry.hj entry.step fit.tiles)
  have cmp := supply.2.1 i N x _ P τ cb region (1.9*R) e (Nat.pow_le_pow_left fit.lower 2)
    reg (by linarith only [fit.tiles.parent,Nat.cast_nonneg (α:=ℝ) R]) offset
  exact f.coarse_remaining_of_comparison P point l A₀ b tm ν β par supply.1 tag half c₀
    ready fit cmp

end Family
end OuterEntrance
end ORRW.Theorem11.Coupling
