import ControllerGreenTrack
import InnerHitContinuation
import RecordedRetryAtStart

/-! The scale-b comparison from ORRW.tex, paragraph "Order of the induction".
Balls are closed. The visit count includes the current tick, including holds.
An excess is recorded on its observation tick, strictly before the reduced cap. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L
local notation "State" => Cell d × I × Marks (Cell d) I

/-- Marked and fresh walks use exactly the same rows. Their positions here are both
absolute, with the fresh displacement placed at the marked starting cell. -/
noncomputable def recordedOffset (T : Table (Cell d) I L) (s : State) (p : List Row) (h : ℕ) :=
  (run T s (p.take h)).1 - s.1 - pos T s.2.1 p h

noncomputable def recordedState (T : Table (Cell d) I L) (i : I) (p : List Row) (k : ℕ) :=
  run T (0,i,∅) (p.take k)

/-- Test one cut k at the final tick of the observed prefix p. -/
def recordedAt (T : Table (Cell d) I L) (i : I) (x : Cell d) (cap b k : ℕ) (p : List Row) : Prop :=
  let s := recordedState T i p k
  k ≤ p.length ∧ p.length-k ≤ b^2 ∧ ‖s.1-x‖ ≤ (b:ℝ)/4 ∧
    radialVisitCount (fun u => ‖pos T i p u-x‖) b p.length < cap ∧
    (∀ u ≤ p.length-k, ‖pos T i p (k+u)-s.1‖ ≤ (b:ℝ)/2) ∧
    (b:ℝ)^(0.13:ℝ) < ‖recordedOffset T s (p.drop k) (p.length-k)‖

def recordedFailure (T : Table (Cell d) I L) (i : I) (x : Cell d) (cap : ℕ → ℕ)
    (b : ℕ) (p : List Row) := ∃ k, recordedAt T i x (cap b) b k p

/-- A prefix formulation usable with padded proposal words or with arbitrary horizon. -/
theorem recordedAt_iff (T : Table (Cell d) I L) (i : I) (x : Cell d) (p : List Row)
    (cap b k h : ℕ) (fit : k+h ≤ p.length) :
    recordedAt T i x cap b k (p.take (k+h)) ↔
    h ≤ b^2 ∧ ‖(recordedState T i p k).1-x‖ ≤ (b:ℝ)/4 ∧
      radialVisitCount (fun u => ‖pos T i p u-x‖) b (k+h) < cap ∧
      (∀ u ≤ h, ‖pos T i p (k+u)-(recordedState T i p k).1‖ ≤ (b:ℝ)/2) ∧
      (b:ℝ)^(0.13:ℝ) < ‖recordedOffset T (recordedState T i p k) (p.drop k) h‖ := by
  have cnt : radialVisitCount (fun u => ‖pos T i (p.take (k+h)) u-x‖) b (k+h) =
      radialVisitCount (fun u => ‖pos T i p u-x‖) b (k+h) := by
    unfold radialVisitCount
    congr 1
    apply Finset.filter_congr
    intro u hu
    dsimp only
    rw [pos_take T i p u (k+h) (by have := Finset.mem_range.mp hu; omega)]
  have state : recordedState T i (p.take (k+h)) k = recordedState T i p k := by
    simp [recordedState,List.take_take,min_eq_left (Nat.le_add_right k h)]
  have offset : ∀ s : State, recordedOffset T s ((p.take (k+h)).drop k) h =
      recordedOffset T s (p.drop k) h := by
    intro s
    simp [recordedOffset,pos,List.drop_take,List.take_take]
  have confined : ∀ u ≤ h, pos T i (p.take (k+h)) (k+u) = pos T i p (k+u) :=
    fun u hu => pos_take T i p _ _ (by omega)
  simp only [recordedAt,List.length_take,min_eq_left fit,Nat.le_add_right,true_and,
    Nat.add_sub_cancel_left,state,cnt,offset]
  constructor <;> rintro ⟨hh,hs,hc,hw,he⟩
  · exact ⟨hh,hs,hc,fun u hu => (confined u hu) ▸ hw u hu,he⟩
  · exact ⟨hh,hs,hc,fun u hu => (confined u hu).symm ▸ hw u hu,he⟩

/-- A covered live comparison meets the scale-b error budget. Cap eligibility at the
observation tick follows directly from sigma, even when several scales are active. -/
theorem recorded_track (T : Table (Cell d) I L) (i : I) (x : Cell d) (n M : ℕ)
    (act : Finset ℕ) (cap : ℕ → ℕ) (b k h : ℕ) (w : Fin M → Row)
    (active : b ∈ act) (fit : k+h ≤ M) (len : h ≤ b^2)
    (start : ‖(recordedState T i (List.ofFn w) k).1-x‖ ≤ (b:ℝ)/4)
    (confined : ∀ u ≤ h, ‖pos T i (List.ofFn w) (k+u)-(recordedState T i (List.ofFn w) k).1‖ ≤ (b:ℝ)/2)
    (alive : k+h < proposalSigma T i x n act cap (recordedFailure T i x cap) w) :
    ‖recordedOffset T (recordedState T i (List.ofFn w) k) ((List.ofFn w).drop k) h‖ ≤ (b:ℝ)^(0.13:ℝ) := by
  have no := (firstRecordTick_spec _ (n+1)).2.1 (k+h) alive
  have hc : radialVisitCount (fun u => ‖pos T i (List.ofFn w) u-x‖) b (k+h) < cap b :=
    lt_of_not_ge fun bad => no (Or.inr ⟨b,active,Or.inl bad⟩)
  apply le_of_not_gt
  intro exceed
  apply no (Or.inr ⟨b,active,Or.inr ⟨k,?_⟩⟩)
  exact (recordedAt_iff _ _ _ _ _ _ _ _ (by simpa using fit)).2 ⟨len,start,hc,confined,exceed⟩

theorem offset_at_suffix (T : Table (Cell d) I L) (i : I) {M : ℕ} (w : Fin M → Row)
    (k m h : ℕ) (fit : k+m ≤ M) (hh : h≤m) :
    let s := recordedState T i (List.ofFn w) k
    let read := proposalSuffix k m fit w
    recordedOffset T s ((List.ofFn w).drop k) h =
      pos T i (List.ofFn w) (k+h) - s.1 - pos T s.2.1 (List.ofFn read) h := by
  dsimp only
  have e : ((List.ofFn w).drop k).take h = (List.ofFn (proposalSuffix k m fit w)).take h := by
    apply List.ext_getElem
    · simp; omega
    · intro u hu hv
      simp only [List.getElem_take,List.getElem_drop,List.getElem_ofFn]
      rfl
  unfold recordedOffset pos
  rw [e,ORRW.InnerHitContinuation.run_split T (0,i,∅) w k m h fit hh]
  rfl

/-- The two-scale estimate in the exact coordinates of the fresh comparison. -/
theorem recorded_track_whitened (T : Table (Cell d) I L) (i : I) (x : Cell d) (n M : ℕ)
    (act : Finset ℕ) (cap : ℕ → ℕ) (b k m h : ℕ) (w : Fin M → Row)
    (W : Matrix (Fin d) (Fin d) ℝ) (whiten : ∀ z, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖)
    (r K : ℝ) (fit : k+m ≤ M) (hh : h≤m)
    (cover : 2*(n:ℝ)^(0.06:ℝ) ≤ K*r^(0.42:ℝ) ∨
      (b ∈ act ∧ h ≤ b^2 ∧ ‖(recordedState T i (List.ofFn w) k).1-x‖ ≤ (b:ℝ)/4 ∧
       (∀ u ≤ h, ‖pos T i (List.ofFn w) (k+u)-(recordedState T i (List.ofFn w) k).1‖ ≤ (b:ℝ)/2) ∧
       2*(b:ℝ)^(0.13:ℝ) ≤ K*r^(0.42:ℝ)))
    (alive : k+h < proposalSigma T i x n act cap (recordedFailure T i x cap) w) :
    let s := recordedState T i (List.ofFn w) k
    ‖Matrix.toEuclideanLin W (s.1 + pos T s.2.1 (List.ofFn (proposalSuffix k m fit w)) h -
      pos T i (List.ofFn w) (k+h))‖ ≤ K*r^(0.42:ℝ) := by
  let s := recordedState T i (List.ofFn w) k
  let f := pos T s.2.1 (List.ofFn (proposalSuffix k m fit w)) h
  let y := pos T i (List.ofFn w) (k+h)
  change ‖Matrix.toEuclideanLin W (s.1+f-y)‖ ≤ _
  have eq : ‖s.1+f-y‖ = ‖recordedOffset T s ((List.ofFn w).drop k) h‖ := by
    rw [offset_at_suffix T i w k m h fit hh]
    change ‖s.1+f-y‖ = ‖y-s.1-f‖
    rw [show s.1+f-y = -(y-s.1-f) by abel, norm_neg]
  apply (whiten _).trans
  rw [eq]
  rcases cover with hg | ⟨hb,hl,hs,hc,hr⟩
  · have t := track_of_unkilled T i x n M act cap _ w k h (by omega) alive
    have z := offset_at_suffix T i w k h h (by omega) le_rfl
    dsimp only at z t
    have flip (a b c : Cell d) : ‖a-b-c‖ = ‖b+c-a‖ := by rw [show a-b-c = -(b+c-a) by abel,norm_neg]
    change 2*‖recordedOffset T (recordedState T i (List.ofFn w) k) _ h‖ ≤ _
    rw [z,flip]
    exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)).trans hg
  · have t := recorded_track T i x n M act cap b k h w hb (by omega) hl hs hc alive
    exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)).trans hr

#print axioms recordedAt_iff
#print axioms recorded_track_whitened
end ORRW.Theorem11.Coupling
