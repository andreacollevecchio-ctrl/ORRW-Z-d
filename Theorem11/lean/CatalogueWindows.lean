import PolicyOuterWindowSupply
import PolicyLocalCover

open Set
open scoped Classical
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open private ORRW.Theorem11.Coupling.relaxed_child_iffW from RecordedContinuationWindows
namespace OuterEntrance
variable {d : ℕ} {I L : Type*}
local notation "State" => St (Cell d) I

/-- Transfer a failing completed window to the final restricted record, retaining
the very same start state. This covers both lengths and permits a trailing record. -/
theorem transfer_bad_window (V : Conc (Cell d)) (D : Set (Cell d))
    (p q tail : List State) (z : State) (h : ℕ) (len : q.length = h)
    (inside : ∀ y ∈ q, y.1 ∈ D)
    (near : ∀ y ∈ q, Metric.ball y.1 (V.rho*V.S.R) ⊆ D)
    (idx : (p++q)[p.length]? = some z)
    (bad : FailsAt V (p++q) V.S.p p.length h) :
    let s := (childTrace D p).length
    let record := childTrace D (p++q++tail)
    s+h ≤ record.length ∧ record[s]? = some z ∧ FailsAt V record V.S.p s h := by
  let p' := childTrace D p
  have eq : childTrace D (p++q++tail) = (p'++q)++childTrace D tail := by
    simp only [childTrace,List.filter_append,p']
    rw [List.filter_eq_self.mpr (fun y hy => decide_eq_true (inside y hy))]
  have bad' : FailsAt V (p'++q) V.S.p p'.length h := by
    unfold FailsAt at bad ⊢
    simp only [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at bad ⊢
    convert bad using 1
    exact Finset.sum_congr rfl (fun k _ => by
      rw [show Relaxed V (p'++q) (p'.length+k) ↔ _ from ORRW.Theorem11.Coupling.relaxed_child_iffW V D p q k near])
  dsimp only
  rw [eq]
  refine ⟨by simp [p',len],?_,?_⟩
  · have hh := failsAt_pos V (p++q) bad
    rw [List.getElem?_append_left (by simp only [List.length_append,len,p']; omega)]
    simpa [p',List.getElem?_append_right] using idx
  · have trunc := failsAt_take V ((p'++q)++childTrace D tail) V.S.p
      (show p'.length+h ≤ (p'++q).length by simp [len])
    rw [List.take_left] at trunc
    exact trunc.mp bad'

/-- A coarse centre unflagged through the final tick provides one list for
every fast window, plus the ordinary test and a visit bound. -/
theorem coarse_record {s : ℕ} (x : Cell d) (V : Conc (Cell d))
    (hu : V.S.u = x) (hr : V.S.R = s)
    (full : List State)
    (nf : ¬ (BeforeCapFail (flConc V) (cpConc V)
      (childTrace (Metric.closedBall x (4*(s:ℝ))) full) ∨ V.M / 2 ≤
      ((childTrace (Metric.closedBall x (4*(s:ℝ))) full).filter
        (fun z => z.1 ∈ Metric.ball x s)).length)) :
    let recd := childTrace (Metric.closedBall x (4*(s:ℝ))) full
    (full.filter (fun z => z.1 ∈ Metric.ball x s)).length ≤ V.M ∧
    ¬ ordFail V recd ∧ ∃ E : Finset (Cell d), E.card ≤ V.S.k₁ ∧
      ∀ j, FailStart V recd j → Covered V recd E j := by
  intro recd
  have half : (recd.filter (fun z => z.1 ∈ Metric.ball x s)).length < V.M / 2 :=
    lt_of_not_ge (fun h => nf (.inr h))
  have nc : ¬ cpConc V recd := by
    unfold cpConc
    rw [hu,hr]
    omega
  have ok : ¬ flConc V recd := by
    intro fail
    apply nf
    left
    refine ⟨recd.length,le_rfl,by rwa [List.take_length],?_⟩
    intro j le hj
    apply nc
    simpa only [List.take_length] using cpConc_mono V recd le hj
  obtain ⟨E,_,sz,cover⟩ := exists_cover_of_not_fastFail V recd (fun h => ok (.inr h))
  refine ⟨?_,fun h => ok (.inl h),E,sz,cover⟩
  have eq : recd.filter (fun z => z.1 ∈ Metric.ball x s) =
      full.filter (fun z => z.1 ∈ Metric.ball x s) := by
    unfold recd childTrace
    rw [List.filter_filter]
    apply congrArg (fun f => List.filter f full)
    funext z
    by_cases h : z.1 ∈ Metric.ball x s
    · have h' : z.1 ∈ Metric.closedBall x (4*(s:ℝ)) := by
        rw [Metric.mem_ball] at h
        rw [Metric.mem_closedBall]
        linarith [dist_nonneg (x:=z.1) (y:=x)]
      simp [h,h']
    · simp [h]
  rw [← eq]
  omega

variable {T : Table (Cell d) I L} {i : I} {R N : ℕ} {c : Cell d}
    {C : Conc (Cell d)} (P : CoverPolicy T i R N c C)
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L

/-- Ordinary ticks stay near a band start, even though a re-entry elsewhere
on the retained record need not have bounded displacement. -/
theorem band_displacement (w : Word) (s h b k : ℕ) (J : ℝ) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (sr : s ≤ R) (small : (h:ℝ)*J ≤ s) (ends : b+h=k+1)
    (start : dist (absoluteCell P w b) c ≤ 2*R) :
    ∀ z ∈ (through P w k).drop b, dist z.1 (absoluteCell P w b) ≤ s := by
  intro z hz
  obtain ⟨j,hj',he⟩ := List.mem_iff_getElem.mp hz
  have idx : (through P w k)[b+j]? = some z := by
    simpa only [List.getElem?_drop] using
      ((List.getElem?_eq_getElem hj').trans (congrArg some he))
  rw [List.length_drop, through_length] at hj'
  rw [Option.some.inj (idx.symm.trans (through_get P w (by omega)))]
  have inside (v : State) (hv : v.1 ∈ Metric.closedBall c (2*(R:ℝ)))
      (q : List (Rows I L)) (hl : q.length ≤ h) :
      (run T v q).1 ∈ Metric.closedBall c (4*(R:ℝ)) := by
    rw [Metric.mem_closedBall] at hv ⊢
    have le : (s:ℝ) ≤ R := by exact_mod_cast sr
    have len : (q.length:ℝ) ≤ h := by exact_mod_cast hl
    linarith only [le,hv,small,dist_triangle (run T v q).1 v.1 c,
      ORRW.ChildRestriction.run_dist T J step q v,mul_le_mul_of_nonneg_right len hj, Nat.cast_nonneg (α:=ℝ) R]
  have disp := policy_window_disp T J hj step (fun p => (policyAt P p).1)
    (Metric.closedBall c (4*(R:ℝ))) (Metric.closedBall c (2*(R:ℝ))) h
    (fun p row land => policyAt_step (freshSetup T _) _ _ P p row land) inside
    (List.ofFn w) b (Metric.mem_closedBall.mpr start) j (by omega)
  exact disp.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ h by omega)) hj).trans small)

end OuterEntrance
end ORRW.Theorem11.Coupling
