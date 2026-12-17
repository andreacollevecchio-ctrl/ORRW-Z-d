import RecordedRetryBridge

open MeasureTheory Filter ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L
local notation "State" => Cell d × I × Marks (Cell d) I

/-- The restricted trace up to the present tick includes the pre-cut history. -/
def contUsable (T : Table (Cell d) I L) (i : I) (b : ℕ) (B : ℝ)
    (p q : List Row) : Prop :=
  let rows := p++q
  let trace := (traceSet (pos T i rows) rows.length).filter
    (fun y => ‖y - pos T i p p.length‖ ≤ (b:ℝ)/2)
  potentialAt trace (pos T i rows rows.length) ≤ B*Real.log (b^2:ℕ)

def freshUsable (T : Table (Cell d) I L) (i : I) (b : ℕ) (K : ℝ) (q : List Row) : Prop :=
  ReadyAt (pos T i q) K (b^2) q.length

/-- The concrete per-centre fresh ordinary-window exception on a finite word. -/
def freshCentreBad (T : Table (Cell d) I L) (i : I) (K : ℝ) (m : ℕ) (u : Cell d) :
    Set (Fin m → Row) :=
  {v | let Y := pos T i (List.ofFn v)
       ¬ OrdinaryTest (RelaxedAt Y K (freshB m))
         (fun s => ‖Y s-u‖ ≤ (freshB m:ℝ)) (m+1) (freshh (freshB m)) (3/4)}

theorem freshUsable_take (T : Table (Cell d) I L) (i : I) (b : ℕ) (K : ℝ)
    (p : List Row) (t : ℕ) (fit : t ≤ p.length) :
    freshUsable T i b K (p.take t) ↔ ReadyAt (pos T i p) K (b^2) t := by
  have tr : traceSet (pos T i (p.take t)) t = traceSet (pos T i p) t := by
    classical
    unfold traceSet
    ext z
    simp only [Finset.mem_image,Finset.mem_range]
    constructor <;> rintro ⟨u,hu,e⟩ <;> refine ⟨u,hu,?_⟩
    · rwa [pos_take T i p u t (by omega)] at e
    · rwa [pos_take T i p u t (by omega)]
  simp only [freshUsable, ReadyAt, List.length_take, min_eq_left fit,tr,pos_take T i p t t le_rfl]

/-- A real synchronization attempt uses the prescribed forcing rows, then checks the
relative cell displacement and the current types. -/
def recordedAttempt (T : Table (Cell d) I L) (s : State) (lab : I → L) (L₀ : ℕ) {m : ℕ}
    (w : Fin m → Row) (a t : ℕ) : Prop :=
  retryObservedFailure
    (fun v start => ∀ j : Fin m, start ≤ j.val → j.val < start + L₀ → v j ∈ forcingRows lab)
    (fun v u => recordedOffset T s (List.ofFn v) u)
    (fun v u => (run T s ((List.ofFn v).take u)).2.1 =
      (run T (0,s.2.1,∅) ((List.ofFn v).take u)).2.1) L₀ w a t

theorem recordedAttempt_known (T : Table (Cell d) I L) (s : State) (lab : I → L) (L₀ m : ℕ) :
    ∀ a t (w v : Fin m → Row), (∀ j : Fin m, j.val<t → w j=v j) →
        (recordedAttempt T s lab L₀ w a t ↔ recordedAttempt T s lab L₀ v a t) := by
  apply retryObservedFailure_known
  · intro a w v same
    exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hj => by rw [same j hj]
  · intro t w v same
    simp only [recordedOffset,pos,proposalReadPrefix_eq t w v same]
  · intro t w v same
    rw [proposalReadPrefix_eq t w v same]

theorem recordedOffset_step (T : Table (Cell d) I L) (s : State) (J : ℝ)
    (hJ : ∀ (r : Row) (z : State), ‖(tick T r z).1-z.1‖ ≤ J)
    {m : ℕ} (w : Fin m → Row) (t : ℕ) (ht : t<m) :
    ‖recordedOffset T s (List.ofFn w) (t+1)-recordedOffset T s (List.ofFn w) t‖ ≤ 2*J := by
  let p := (List.ofFn w).take t
  let z := run T s p
  let y := run T (0,s.2.1,∅) p
  have rows : (List.ofFn w).take (t+1) = p ++ [w ⟨t,ht⟩] := by
    rw [List.take_succ_eq_append_getElem (by simpa using ht)]
    simp [p]
  have next (v : State) : run T v ((List.ofFn w).take (t+1)) =
      tick T (w ⟨t,ht⟩) (run T v p) := by simp [rows,run,List.foldl_append]
  simp only [recordedOffset,pos,next]
  change ‖(tick T _ z).1-s.1-(tick T _ y).1-(z.1-s.1-y.1)‖ ≤ _
  rw [show (tick T (w ⟨t,ht⟩) z).1-s.1-(tick T (w ⟨t,ht⟩) y).1-(z.1-s.1-y.1) =
      ((tick T _ z).1-z.1)-((tick T _ y).1-y.1) by abel]
  exact (norm_sub_le _ _).trans (by linarith [hJ (w ⟨t,ht⟩) z,hJ (w ⟨t,ht⟩) y])

/-- All full H-windows of the continuation, strictly before its stopping tick,
have the required .65 density. This event may depend on the future of the cut. -/
def contWindows (T : Table (Cell d) I L) (i : I) (x : Cell d) (b cap : ℕ) (B : ℝ)
    (p : List Row) : Set (Fin (b^2) → Row) :=
  {v | ∀ s, s + freshH (b^2) ≤ recordedKill T i x cap b p v →
    (13:ℝ)/20 * freshH (b^2) ≤ rc (fun t => contUsable T i b B p ((List.ofFn v).take t)) s (freshH (b^2))}

theorem recorded_fresh_windows (T : Table (Cell d) I L) (i : I) (b : ℕ) (K : ℝ)
    (v : Fin (b^2) → Row) (U : Finset (Cell d))
    (hb : 0 < freshB (b^2)) (hh : 0 < freshh (freshB (b^2)))
    (tile : 15*freshh (freshB (b^2)) ≤ freshH (b^2))
    (logBound : K * Real.log (freshB (b^2)) + (((b^2:ℕ):ℝ)+1) /
      ((1/100)*(freshB (b^2):ℝ))^2 ≤ (K+1)*Real.log (b^2:ℕ))
    (sites : ∀ t ≤ b^2, pos T i (List.ofFn v) t ∈ U)
    (ok : v ∉ ⋃ u ∈ U, freshCentreBad T i K (b^2) u) :
    ∀ s, s+freshH (b^2) ≤ b^2 → (7:ℝ)/10 * freshH (b^2) ≤
      rc (fun t => freshUsable T i b K ((List.ofFn v).take t)) s (freshH (b^2)) := by
  intro s fit
  let Y := pos T i (List.ofFn v)
  have tests : ∀ u ∈ (↑U : Set (Cell d)), OrdinaryTest (RelaxedAt Y K (freshB (b^2)))
      (fun s => Y s ∈ Metric.ball u (freshB (b^2):ℝ)) (b^2+1) (freshh (freshB (b^2))) (3/4) := by
    intro u hu t ht ht'
    have hnot : v ∉ freshCentreBad T i K (b^2) u := fun bad => ok
      (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu,bad⟩⟩)
    have htest := Classical.not_not.mp hnot
    apply htest t _ ht'
    exact le_of_lt (by simpa [Metric.mem_ball,dist_eq_norm] using ht)
  have density := fresh_window_ready Y U K (b^2) _ _ _ (b^2+1) hb hh tile le_rfl logBound sites tests s (by omega)
  have mono := rc_mono_pred (ReadyAt Y K (b^2)) (fun t => freshUsable T i b K ((List.ofFn v).take t))
    s (freshH (b^2)) (fun t _ ht hy => (freshUsable_take T i b K _ _ (by simp; omega)).2 hy)
  exact density.trans (by exact_mod_cast mono)

#print axioms recordedOffset_step
#print axioms recorded_fresh_windows
end ORRW.Theorem11.Coupling
