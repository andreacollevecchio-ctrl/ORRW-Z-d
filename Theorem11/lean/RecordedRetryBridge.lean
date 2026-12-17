import RecordedComparisonFailure

/-! Express failure from an observed cut on the actual unread word. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

/-- First cap tick or first exit from the comparison ball, defaulting to the word horizon.
The earlier visits are retained in the observed prefix p. -/
noncomputable def recordedKill (T : Table (Cell d) I L) (i : I) (x : Cell d)
    (cap b : ℕ) (p : List Row) {m : ℕ} (v : Fin m → Row) : ℕ :=
  firstRecordTick (fun t =>
    let q := p ++ (List.ofFn v).take t
    cap ≤ radialVisitCount (fun l => ‖pos T i q l-x‖) b (p.length+t) ∨
      (b:ℝ)/2 < ‖pos T i q (p.length+t) - (recordedState T i p p.length).1‖) m

theorem recordedKill_stop (T : Table (Cell d) I L) (i : I) (x : Cell d) (cap b : ℕ)
    (p : List Row) (m : ℕ) : ProposalStoppingRule (recordedKill T i x cap b p (m := m)) := by
  apply firstRecordTick_stop _ (fun _ => m) (fun _ _ _ => rfl)
  intro t v w hv
  rw [proposalReadPrefix_eq t v w hv]

theorem recordedKill_le (T : Table (Cell d) I L) (i : I) (x : Cell d) (cap b : ℕ)
    (p : List Row) {m : ℕ} (v : Fin m → Row) : recordedKill T i x cap b p v ≤ m :=
  (firstRecordTick_spec _ _).1

private theorem prefix_join {A : Type*} {M : ℕ} (w : Fin M → A) (k m h : ℕ)
    (fit : k+m ≤ M) (hh : h ≤ m) :
    (List.ofFn w).take k ++ (List.ofFn (proposalSuffix k m fit w)).take h =
      (List.ofFn w).take (k+h) := by
  rw [List.take_add]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro u hu hu'; simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]; rfl

private theorem count_prefix (T : Table (Cell d) I L) (i : I) (x : Cell d) (b t : ℕ) (p : List Row) :
    radialVisitCount (fun u => ‖pos T i (p.take t) u-x‖) b t =
      radialVisitCount (fun u => ‖pos T i p u-x‖) b t := by
  unfold radialVisitCount
  congr 1
  apply Finset.filter_congr
  intro u hu
  dsimp only
  rw [pos_take T i p u t (by have := Finset.mem_range.mp hu; omega)]

private theorem count_mono (X : ℕ → ℝ) (b : ℕ) {s t : ℕ} (h : s≤t) :
    radialVisitCount X b s ≤ radialVisitCount X b t :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

/-- Any reported excess before the cap is a retry error by the stopped suffix horizon. -/
theorem recordedAt_suffix_error (T : Table (Cell d) I L) (i : I) (x : Cell d)
    (b cap k h : ℕ) {M : ℕ} (w : Fin M → Row) (fit : k+b^2 ≤ M) (hh : h ≤ b^2)
    (bad : recordedAt T i x cap b k ((List.ofFn w).take (k+h))) (hb : 1 ≤ b) :
    let p := (List.ofFn w).take k
    let v := proposalSuffix k (b^2) fit w
    ∃ t ≤ recordedKill T i x cap b p v,
      ((b^2:ℕ):ℝ)^(0.05:ℝ) < ‖recordedOffset T (recordedState T i p p.length) (List.ofFn v) t‖ := by
  intro p v
  let l := List.ofFn w
  have len : p.length = k := by simp [p,min_eq_left (by omega : k≤M)]
  have state : recordedState T i p p.length = recordedState T i l k := by
    simp [len,recordedState,p,l,List.take_take]
  obtain ⟨_,_,notCap,confinement,excess⟩ :=
    (recordedAt_iff T i x l cap b k h (by simp [l]; omega)).1 bad
  refine ⟨h,?_,?_⟩
  · by_contra! lt
    let t := recordedKill T i x cap b p v
    have ht : t<h := lt
    have obs := (firstRecordTick_spec _ (b^2)).2.2 (lt_of_lt_of_le lt hh)
    change cap ≤ radialVisitCount (fun u => ‖pos T i (p++(List.ofFn v).take t) u-x‖) b (p.length+t) ∨
      (b:ℝ)/2 < ‖pos T i (p++(List.ofFn v).take t) (p.length+t) - (recordedState T i p p.length).1‖ at obs
    have glue : p++(List.ofFn v).take t = l.take (k+t) := prefix_join w k _ t fit (by omega)
    rw [glue,len,count_prefix,pos_take T i l _ _ le_rfl] at obs
    have state' : recordedState T i p k = recordedState T i l k := len ▸ state
    rcases obs with capHit | leftBall
    · exact (not_le_of_gt notCap) (capHit.trans (count_mono _ _ (by omega)))
    · exact (not_lt_of_ge (confinement t ht.le)) (state' ▸ leftBall)
  · have e : (List.ofFn v).take h = (l.drop k).take h := by
      apply List.ext_getElem
      · simp [v,l]; omega
      · intro u hu hv; simp only [v,l,List.getElem_take,List.getElem_drop,List.getElem_ofFn]; rfl
    have eo : recordedOffset T (recordedState T i p p.length) (List.ofFn v) h =
        recordedOffset T (recordedState T i l k) (l.drop k) h := by simp only [recordedOffset,pos,state,e]
    rw [eo]
    exact lt_of_le_of_lt (ORRW.RecordedScaleComparison.error_scale_le hb) excess

/-- Failure assigned to the comparison started at the stopping tick. -/
def recordedStartFail (T : Table (Cell d) I L) (i : I) (x : Cell d) (b cap : ℕ) {N : ℕ}
    (τ : (Fin N → Row) → ℕ) : Set (Fin N → Row) :=
  {w | ∃ h ≤ b^2, τ w+h ≤ N ∧ recordedAt T i x cap b (τ w) ((List.ofFn w).take (τ w+h))}

/-- The deterministic error inclusion on every observed-history atom, for the manuscript's
failure event, with no assumption on its probability. -/
theorem recordedStartFail_on_atom (T : Table (Cell d) I L) (i : I) (x : Cell d) (b cap : ℕ)
    (hb : 1≤b) {N : ℕ} (τ : (Fin N → Row) → ℕ) (w₀ : Fin N → Row) (fit : τ w₀ + b^2 ≤ N) :
    let p := (List.ofFn w₀).take (τ w₀)
    let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
    S ∩ recordedStartFail T i x b cap τ ⊆ proposalSuffix (τ w₀) (b^2) fit ⁻¹'
      {v | ∃ t ≤ recordedKill T i x cap b p v, ((b^2:ℕ):ℝ)^(0.05:ℝ) <
         ‖recordedOffset T (recordedState T i p p.length) (List.ofFn v) t‖} := by
  intro p S w hw
  obtain ⟨h,hh,_,excess⟩ := hw.2
  have hist : stoppedProposalHistory τ w = stoppedProposalHistory τ w₀ := hw.1
  have time : τ w = τ w₀ := congrArg Prod.fst hist
  have pre : (List.ofFn w).take (τ w₀) = p := by
    simpa only [p,stoppedProposalHistory,time] using congrArg Prod.snd hist
  rw [time] at excess
  have e := recordedAt_suffix_error T i x b cap (τ w₀) h w fit hh excess hb
  dsimp only at e
  rw [pre] at e
  exact e

#print axioms recordedKill_stop
#print axioms recordedStartFail_on_atom
end ORRW.Theorem11.Coupling
