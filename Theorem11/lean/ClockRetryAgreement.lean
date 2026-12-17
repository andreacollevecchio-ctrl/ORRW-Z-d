import GlobalSpliceRetry
import JumpCountSplice

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization JumpClock

variable {d : ℕ} {I L F : Type*} {T : Table (Cell d) I L}
local notation "Row" => Rows I L

/-- The end type of a complete forcing block is independent of the initial
cell, type and marking. The block may begin at any tick of a finite word. -/
theorem forced_type_at_cut (G : Geometry F T) {h M b : ℕ}
    (height : ∀ i, G.parent^[h] i = G.root) (s : State (Cell d) I)
    (v : Fin M → Row) (fit : b+h ≤ M)
    (force : ∀ k : Fin M, b ≤ k.val → k.val < b+h → v k ∈ forcingRows G.label) :
    (path T s (List.ofFn v) (b+h)).2 = G.root := by
  let read := proposalSuffix (A := Row) b h fit v
  have block : ((List.ofFn v).drop b).take h = List.ofFn read := by
    exact (suffix_take v b h fit).trans (List.take_of_length_le (by simp))
  change (run T s ((List.ofFn v).take (b+h))).2.1 = G.root
  rw [List.take_add,block,ORRW.InnerHitContinuation.run_append]
  rw [forcedBlockType T G.root G.parent G.fixes _ _ _ , List.length_ofFn, height]
  intro row hr
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
  apply forcingRowsWork T G.root G.parent G.label G.hold G.parentEdge
  change v (Fin.castLE fit (Fin.natAdd b k)) ∈ _
  exact force _ (Nat.le_add_right ..) (Nat.add_lt_add_left k.isLt b)

private def clockForce (T : Table (Cell d) I L) (o : I) {i j : ℕ}
    (u : Word I L i) (h : ℕ) (v : Word I L j) (b : ℕ) : Prop :=
  (cutPath T o u false v (b+h)).2 = (cutPath T o u true v (b+h)).2

private theorem cut_path_known (o : I) {i j t : ℕ} (u : Word I L i)
    (f : Bool) (v w : Word I L j) (seen : ∀ k : Fin j, k.val<t → v k=w k) :
    cutPath T o u f v t = cutPath T o u f w t := by
  simp only [cutPath,path,proposalReadPrefix_eq t v w seen]

/-- A successful proposal trial prevents a jump-count retry failure.
A block truncated by the terminal tick imposes no condition past that tick.
Both type and displacement are checked so same-cell type changes are counted. -/
theorem successful_clock_attempt (G : Geometry F T) (o : I) {i j h : ℕ} (u : Word I L i)
    (height : ∀ l, G.parent^[h] l = G.root) (start : Word I L j → ℕ) :
    successfulAttempt T (cutState T o (List.ofFn u)) G.label h start (fun _ => j) ⊆
    {v | retryFailureTick (observed (cutPath T o u false) (cutPath T o u true)
      (clockForce T o u h) h v) j (start v) < j}ᶜ := by
  intro v ok fails
  let s := cutState T o (List.ofFn u)
  let w := List.ofFn v
  let b := start v
  let X := cutPath T o u false v
  let Y := cutPath T o u true v
  have first (t : ℕ) : Y t = (s.1 + pos T s.2.1 w t, (run T (0,s.2.1,∅) (w.take t)).2.1) := by
    have tr := translatedRun T s.1 (0,s.2.1,∅) (w.take t)
    simp only [translate, add_zero] at tr
    change vertex (run T (s.1,s.2.1,∅) (w.take t)) = _
    rw [tr]
    rfl
  have delta (t : ℕ) : (X t).1-(Y t).1 = recordedOffset T s w t := by
    rw [first]
    change (run T s (w.take t)).1 - (s.1+pos T s.2.1 w t) = _
    simp only [recordedOffset]; abel
  let fail := observed (cutPath T o u false) (cutPath T o u true) (clockForce T o u h) h v
  let t := retryFailureTick fail j b
  have lt : t < j := fails
  have reported : fail b t := ((firstRecordTick_spec (fun k => b<k ∧ fail b k) j).2.2 lt).2
  rcases reported with ⟨eq,miss⟩ | ⟨late,ne⟩
  · apply miss
    have fit : b+h ≤ j := eq ▸ lt.le
    exact (forced_type_at_cut G height s v fit ok.1).trans
      (forced_type_at_cut G height (s.1,s.2.1,∅) v fit ok.1).symm
  · obtain ⟨off,ty⟩ := ok.2 t late lt
    rcases ne with off'|ty'
    · apply off'
      change (X t).1 - (Y t).1 = (X (b+h)).1 - (Y (b+h)).1
      simpa only [delta] using off
    · apply ty'
      change (X t).2 = (Y t).2
      rw [first]
      exact ty

#print axioms forced_type_at_cut
#print axioms successful_clock_attempt
end ORRW.Theorem11.Coupling
