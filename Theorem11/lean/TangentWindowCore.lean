import TangentTraceBound
import CatalogueTriggers
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

open ORRW.ControllerTriggers
namespace Family
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {x : Cell d} {C : Conc (Cell d)} (f : Family d) (P : CoverPolicy T i R N x C)
local notation "W" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "Y" => absoluteCell P

theorem trace_K_nonneg : 0 ≤ f.K := by
  have h := f.clog
  exact le_trans (by positivity) f.budget.le

/-- Only a test on a prefix through n is needed, and only the first j rows
enter its contribution at tick j. -/
theorem trace_small_of_relaxed (w : W) {a n j : ℕ} (y : Cell d)
    (hj : j ≤ n) (rel : Relaxed (f.tests a y) (through P w n) j)
    {r : ℝ} (lo : 0 < r) (le : r ≤ a) (hi : a ≤ R) :
    TraceSmall ((Y) w) r (f.K*Real.log R) j := by
  obtain ⟨z,hz,pot⟩ := rel
  have eq := Option.some.inj (hz.symm.trans (through_get P w hj))
  have ez : z.1 = (Y) w j := congrArg Prod.fst eq
  change ORRW.ControllerWindowPredicates.pot
    ((cellsThrough (through P w n) j).filter (fun u => u ∈ Metric.ball z.1 ((1/100:ℝ)*a)))
    z.1 ≤ f.K*Real.log a at pot
  rw [ez] at pot
  apply le_trans _ (pot.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (lo.trans_le le) (Nat.cast_le.mpr hi)) f.trace_K_nonneg))
  unfold ORRW.ControllerWindowPredicates.pot
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro u hu
  obtain ⟨mem,near⟩ := Finset.mem_filter.mp hu
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp mem
  have kj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine Finset.mem_filter.mpr ⟨?_,Metric.mem_ball.mpr (by linarith only [near,le])⟩
  unfold cellsThrough
  rw [through_take P w hj]
  simp only [List.mem_toFinset,List.mem_map]
  exact ⟨_,List.mem_of_getElem? (through_get P w kj),rfl⟩

theorem trace_count_of_test (w : W) {a s h n : ℕ} (y : Cell d)
    (ends : s+h = n+1)
    (pass : relaxedFraction a*h ≤ rc (Relaxed (f.tests a y) (through P w n)) s h)
    {r : ℝ} (one : 1 ≤ r) (le : r ≤ a) (hi : a ≤ R) :
    3*h ≤ 4*rc (TraceSmall ((Y) w) r (f.K*Real.log R)) s h := by
  have frac : (3/4:ℝ) ≤ relaxedFraction a := by
    unfold relaxedFraction
    linarith [div_nonneg zero_le_one (Real.log_nonneg (one.trans le))]
  have low := (mul_le_mul_of_nonneg_right frac (Nat.cast_nonneg h)).trans pass
  have inc := rc_mono_pred (Relaxed (f.tests a y) (through P w n))
    (TraceSmall ((Y) w) r (f.K*Real.log R)) s h
    (fun j _ lt rel => f.trace_small_of_relaxed P w y (by omega) rel
      (zero_lt_one.trans_le one) le hi)
  have count := low.trans (Nat.cast_le.mpr inc)
  exact_mod_cast (show (3:ℝ)*h ≤ 4*(rc (TraceSmall ((Y) w) r (f.K*Real.log R)) s h:ℝ)
    by linarith only [count])

/-- The centre may be a translated lattice point different from the
current cell. We use the same child test at both catalogue scales. -/
noncomputable def traceTest (e : ℕ) : FineData d :=
  ⟨⟨0,0,f.Lh,f.D,f.Clog,e,0⟩,∅,e,f.g.δ,f.bandCost,f.Cv,f.K,f.g.k₁,f.lattice⟩

set_option maxHeartbeats 1000000 in
theorem trace_count_unflagged (w : W) {e s n : ℕ} (y : Cell d)
    (one : 1 ≤ (e:ℝ)) (hi : e ≤ R)
    (start : dist ((Y) w s) y < e) (ends : s+hScale e = n+1)
    (move : ∀ j, s ≤ j → j < s+hScale e → dist ((Y) w j) ((Y) w s) ≤ (e:ℝ)/400)
    (nf : ¬(f.traceTest e).flagged (through P w n) y) :
    3*hScale e ≤ 4*rc (TraceSmall ((Y) w) e (f.K*Real.log R)) s (hScale e) := by
  have hp := hScale_pos (zero_lt_one.trans_le one)
  have near (z) (hz : z ∈ (through P w n).drop s) : dist z.1 y ≤ (e:ℝ)/400 + e := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hz
    have idx : (through P w n)[s+j]? = some z := by
      simpa only [List.getElem?_drop] using
        ((List.getElem?_eq_getElem hj).trans (congrArg some eq))
    rw [List.length_drop,through_length] at hj
    rw [Option.some.inj (idx.symm.trans (through_get P w (by omega)))]
    exact (dist_triangle ((Y) w (s+j)) ((Y) w s) y).trans
      (add_le_add (move _ (by omega) (by omega)) start.le)
  have passed := fine_window_unflagged P (f.traceTest e) (b:=s) le_rfl nf ends
    ⟨_,through_get P w (by omega),Metric.mem_ball.mpr start⟩
    (fun z hz => Metric.mem_closedBall.mpr (show dist z.1 y ≤ 4*(e:ℝ) by linarith [near z hz]))
    (by
      intro z hz u hu
      change dist u z.1 < (1/100:ℝ)*e at hu
      change dist u y ≤ 4*(e:ℝ)
      linarith [near z hz,dist_triangle u z.1 y])
  exact f.trace_count_of_test P w (a:=e) y ends passed one le_rfl hi

theorem trace_count_band (w : W) (t : f.g.Tag) {s n : ℕ} {r : ℝ}
    (one : 1 ≤ r) (le : r ≤ (R/f.g.Q:ℕ))
    (ends : s+hScale (rScale d (R/f.g.Q:ℕ)) = n+1) (sn : s ≤ n)
    (band : (f.frame R t).band x (5*f.g.ξ) ((Y) w s))
    (ok : ¬ f.priorBad R x C (some t) (through P w n)) :
    let h := hScale (rScale d (R/f.g.Q:ℕ))
    3*h ≤ 4*rc (TraceSmall ((Y) w) r (f.K*Real.log R)) s h := by
  intro h
  let V := f.tests (R/f.g.Q) x
  have pass : ¬ FailsAt V (through P w n) V.S.p s h := by
    intro fail
    exact ok (.inr (.inr (.inl ⟨s,by rw [through_length]; exact ends,_,
      through_get P w sn,band,fail⟩)))
  unfold FailsAt at pass
  rw [not_lt,relaxed_sum_eq_rc] at pass
  exact f.trace_count_of_test P w (a:=R/f.g.Q) x ends pass one le (Nat.div_le_self ..)
end Family

end OuterEntrance
end ORRW.Theorem11.Coupling
