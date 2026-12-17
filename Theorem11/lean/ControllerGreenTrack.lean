import ControllerGreenStep

/-!
# The tracking input of `AnnulusInput` at large radii, from the killing clock (Task 49)

**UNCHECKED DRAFT.**  Not compiled by the author; `#print axioms` not run.  Imports the checked
`ControllerGreenStep` (which imports `GreenTelescope`, `RadialRecord`).

`stoppedAnnulusCrossing` needs, at an observed stopping tick `k`, the pathwise tracking input

  `‖W (state.1 + pos T state.2.1 (fresh rows) j - pos T i w (k+j))‖ ≤ K r^0.42`   for `k + j < kill w`,

where `state = run T (0,i,∅) (take k)` is the state at the cut, the fresh rows are the unread rows
`proposalSuffix k j _ w`, and the fresh walk starts with empty marks.

* `track_of_unkilled`: for the killing clock `proposalSigma` (so that `radialSpliceFailure` has not
  occurred before it), the discrepancy at the cut `k` is at most `n^0.06`, for every observed cut
  `k ≤ t` and every `t = k + j < proposalSigma`.  The deterministic cut is the observed stopping tick;
  the retained marks of the actual walk are not used (they only appear in the actual position).
* `track_whitened`: after whitening (`‖W z‖ ≤ 2‖z‖`) and when `2 n^0.06 ≤ K r^0.42`, this is exactly
  the tracking input.  This holds for every radius `r` with `r ≥ (2 n^0.06 / K)^(1/0.42)`, in
  particular for `r ≥ n^(1/7) (2/K)^(1/0.42)`: the *large-radius* case of `AnnulusInput`.

## What is NOT proved here
The small-radius case `r < n^(1/7)·const`, where the tracking input must come from the recorded
comparison (the `failure` predicate of `ScaleStage`), is not done.  Its exact missing statement is the
`failure`-version of `track_of_unkilled`: for `act` containing the scale `b` with `b ≍ r`,
`¬ failure b ((ofFn w).take t)` for `t < proposalSigma` implies the same discrepancy bound, with the
cut at the observed stopping tick `k` and the bound `K r^0.42`, for `t ≤ k + L_b`.  This requires the
concrete definition of the recorded-comparison failure event, which is not yet in Lean (it is abstract
in `ControllerInductionEarlierScale`/`RecordedScaleComparison`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum

theorem pos_take {G I L : Type*} [NormedAddCommGroup G] (T : Table G I L) (i : I)
    (l : List (Rows I L)) (t u : ℕ) (h : t ≤ u) : pos T i (l.take u) t = pos T i l t := by
  unfold pos
  rw [List.take_take, min_eq_left h]

theorem suffix_take {A : Type*} {N : ℕ} (w : Fin N → A) (k j : ℕ) (fit : k + j ≤ N) :
    ((List.ofFn w).drop k).take j = (List.ofFn (proposalSuffix k j fit w)).take j := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i hi hi'
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rfl

theorem pos_block {G I L : Type*} [NormedAddCommGroup G] (T : Table G I L) (s : I) {N : ℕ}
    (w : Fin N → Rows I L) (k j : ℕ) (fit : k + j ≤ N) :
    pos T s (((List.ofFn w).take (k+j)).drop k) (k+j-k) =
      pos T s (List.ofFn (proposalSuffix k j fit w)) j := by
  unfold pos
  rw [Nat.add_sub_cancel_left, List.drop_take, Nat.add_sub_cancel_left, List.take_take,
    min_self, suffix_take w k j fit]

/-- Before the killing clock no splice discrepancy exceeding `n^0.06` has occurred at any cut. -/
theorem track_of_unkilled {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I) (x : Cell d)
    (n M : ℕ) (act : Finset ℕ) (cap : ℕ → ℕ) (failure : ℕ → List (Rows I L) → Prop)
    (w : Fin M → Rows I L) (k j : ℕ) (fit : k + j ≤ M)
    (alive : k + j < proposalSigma T i x n act cap failure w) :
    let state := run T (0,i,∅) ((List.ofFn w).take k)
    ‖state.1 + pos T state.2.1 (List.ofFn (proposalSuffix k j fit w)) j -
        pos T i (List.ofFn w) (k+j)‖ ≤ (n:ℝ)^(0.06:ℝ) := by
  dsimp only
  have alive' : k + j < firstRecordTick
      (fun t => radialSpliceFailure T i n ((List.ofFn w).take t) ∨
        ∃ b ∈ act, cap b ≤ radialVisitCount (fun u => ‖pos T i (List.ofFn w) u - x‖) b t ∨
          failure b ((List.ofFn w).take t)) (n+1) := alive
  have no : ¬ radialSpliceFailure T i n ((List.ofFn w).take (k+j)) := fun h =>
    (firstRecordTick_spec _ _).2.1 (k+j) alive' (Or.inl h)
  have hlen : ((List.ofFn w).take (k+j)).length = k + j := by
    simp only [List.length_take, List.length_ofFn]
    omega
  have h1 : ((List.ofFn w).take (k+j)).take k = (List.ofFn w).take k := by
    rw [List.take_take, min_eq_left (by omega)]
  by_contra big
  push_neg at big
  apply no
  refine ⟨k, by rw [hlen]; omega, ?_⟩
  dsimp only
  rw [hlen, h1, pos_take T i (List.ofFn w) (k+j) (k+j) le_rfl, pos_block T _ w k j fit]
  have e : ∀ a b c : Cell d, a - b - c = -(b + c - a) := fun a b c => by abel
  rw [e, norm_neg]
  exact big

/-- After whitening, the tracking input of `stoppedAnnulusCrossing` at large radii. -/
theorem track_whitened {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I) (x : Cell d)
    (n M : ℕ) (act : Finset ℕ) (cap : ℕ → ℕ) (failure : ℕ → List (Rows I L) → Prop)
    (W : Matrix (Fin d) (Fin d) ℝ)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖)
    (K r : ℝ) (large : 2*(n:ℝ)^(0.06:ℝ) ≤ K*r^(0.42:ℝ))
    (w : Fin M → Rows I L) (k j : ℕ) (fit : k + j ≤ M)
    (alive : k + j < proposalSigma T i x n act cap failure w) :
    let state := run T (0,i,∅) ((List.ofFn w).take k)
    ‖Matrix.toEuclideanLin W (state.1 +
        pos T state.2.1 (List.ofFn (proposalSuffix k j fit w)) j -
        pos T i (List.ofFn w) (k+j))‖ ≤ K*r^(0.42:ℝ) := by
  dsimp only
  have h := track_of_unkilled T i x n M act cap failure w k j fit alive
  dsimp only at h
  exact (whiten _).trans (by linarith)

#print axioms track_of_unkilled
#print axioms track_whitened

end ORRW.Theorem11.Coupling
