/-
  Task 56. Controller failure on the observed policy record.

  The fields of `ParentInputs` that are determined by the observed record.  If `J.Y` is the centred position
  process of the record, `J.trace j` the set of its positions through tick `j`, and `J.T = depth + 1`,
  then the identification fields `hT`, `hY`, `htrace` of `RecordMatch` hold.  What remains in `RecordMatch`
  is the parameter relations and the analytic fields of `J` itself.
-/
import PolicyFailureCover

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
open ORRW.ParentFastRelaxation (ParentInputs RelaxedAt)

section Fields

variable {W X : Type*}

theorem stoppedRec_take_prefix (Yp : List W → X) (depth : ℕ) (q : List W) (k : ℕ)
    (hk : k ≤ depth) : (stoppedRec Yp depth q).take k = stoppedRec Yp k q := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n < k
  · rw [List.getElem?_take_of_lt hn, stoppedRec_getElem?_of_lt Yp depth q (lt_of_lt_of_le hn hk),
      stoppedRec_getElem?_of_lt Yp k q hn]
  · have h1 : (stoppedRec Yp k q).length ≤ n := by rw [stoppedRec_length]; exact not_lt.mp hn
    have h2 : ((stoppedRec Yp depth q).take k).length ≤ n := by
      rw [List.length_take, stoppedRec_length]
      omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

end Fields

section Cells

variable {d : ℕ} {W I : Type*}

private theorem mem_record_cells {G : Type*} [NormedAddCommGroup G]
    {rec : List (St G I)} {j : ℕ} {y : G} (hy : y ∈ cellsThrough rec j) :
    ∃ z ∈ rec.take (j + 1), z.1 = y := by
  simpa only [cellsThrough, List.mem_toFinset, List.mem_map] using hy

/-- Every cell recorded through tick `j < depth` is a position `Yp (q.take t)`, `t ≤ j`. -/
theorem cellsThrough_stoppedRec {Yp : List W → ORRW.ChildRestriction.St (Cell d) I} {q : List W}
    {depth j : ℕ} (hj : j < depth) {y : Cell d}
    (hy : y ∈ cellsThrough (stoppedRec Yp depth q) j) : ∃ t, t ≤ j ∧ (Yp (q.take t)).1 = y := by
  obtain ⟨z, hz, hzy⟩ := mem_record_cells hy
  rw [stoppedRec_take_prefix Yp depth q (j + 1) hj] at hz
  unfold stoppedRec at hz
  obtain ⟨t, ht, htz⟩ := List.mem_map.mp hz
  refine ⟨t, Nat.lt_succ_iff.mp (List.mem_range.mp ht), ?_⟩
  rw [htz]
  exact hzy

/-- **The trace field from the record.**  If `J.Y` is the centred position process and `J.trace j` is the
set of `J.Y t`, `t ≤ j` (only `⊇` is needed; `J.htrace` is the other inclusion), then the translated cells of the record are in the trace. -/
theorem htrace_of_record (Yp : List W → ORRW.ChildRestriction.St (Cell d) I) (q : List W)
    (depth : ℕ) (c : Cell d) (J : ParentInputs d)
    (hY : ∀ t, J.Y t = (Yp (q.take t)).1 - c)
    (htr : ∀ j, (Finset.range (j + 1)).image J.Y ⊆ J.trace j) :
    ∀ j, j < depth →
      (cellsThrough (stoppedRec Yp depth q) j).image (fun y => y - c) ⊆ J.trace j := by
  intro j hj y' hy'
  obtain ⟨y, hyc, hyy⟩ := Finset.mem_image.mp hy'
  obtain ⟨t, htj, hty⟩ := cellsThrough_stoppedRec hj hyc
  refine htr j ?_
  rw [← hyy, Finset.mem_image]
  refine ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_le htj), ?_⟩
  rw [hY t, hty]

/-- **`RecordMatch` from the record.**  The identification fields (`hT`, `hY`, `htrace`) follow from
`J.Y t = (Yp (q.take t)).1 - c`, `{J.Y t | t ≤ j} ⊆ J.trace j` and `J.T = depth + 1`. -/
theorem recordMatch_of_record (Yp : List W → ORRW.ChildRestriction.St (Cell d) I) (q : List W)
    (depth R : ℕ) (c : Cell d) (Cc : Conc (Cell d)) (Cex k1 : ℝ) (J : ParentInputs d)
    (hY : ∀ t, J.Y t = (Yp (q.take t)).1 - c)
    (htr : ∀ j, (Finset.range (j + 1)).image J.Y ⊆ J.trace j)
    (hT : J.T = depth + 1)
    (hR : J.R = (R : ℝ)) (hhr : J.hr = hScale (rScale d J.R : ℝ))
    (hp : J.p = relaxedFraction (rScale d J.R : ℝ))
    (hρ : Cc.rho * Cc.S.R ≤ J.ρ * J.R) (hK : J.K ≤ Cc.K)
    (hEx : (((((Finset.range (depth + 1)).image J.Y).filter
        (fun y => ∃ x ∈ J.S, dist y x < (J.r : ℝ) ^ d)).card : ℕ) : ℝ) ≤
      Cex * k1 * (((rScale d J.R : ℕ) : ℝ) ^ d + 1) ^ d)
    (hlat : (↑(J.S.image (fun x => x + c)) : Set (Cell d)) ⊆ Cc.S.lat)
    (hcard : J.S.card ≤ Cc.S.k₁) (hρr : (J.r : ℝ) ^ d ≤ Cc.S.ρ) :
    RecordMatch Yp q depth R c Cc Cex k1 J :=
  ⟨hR, hhr, hp, by rw [hT]; exact Nat.lt_succ_self depth, fun t _ => hY t,
    htrace_of_record Yp q depth c J hY htr, hρ, hK, hEx, hlat, hcard, hρr⟩

/-- Every pair of consecutive retained positions must obey this bound, including
pairs separated by an excursion outside the child ball in the full walk. -/
theorem recordMatch_step_bound {Yp : List W → St (Cell d) I} {q : List W}
    {depth R : ℕ} {c : Cell d} {Cc : Conc (Cell d)} {Cex k1 : ℝ} {J : ParentInputs d}
    (matchRec : RecordMatch Yp q depth R c Cc Cex k1 J) {t : ℕ} (ht : t < depth) :
    dist (Yp (q.take (t + 1))).1 (Yp (q.take t)).1 * (hScale (rScale d R : ℝ) : ℝ) ≤
      (R : ℝ) / 100 := by
  have step := J.hJ t
  rw [matchRec.hY (t+1) ht, matchRec.hY t ht.le, dist_sub_right] at step
  have bound := (mul_le_mul_of_nonneg_right step (Nat.cast_nonneg J.hr)).trans J.hJhr
  rwa [matchRec.hhr, matchRec.hR] at bound

end Cells

#print axioms stoppedRec_take_prefix
#print axioms cellsThrough_stoppedRec
#print axioms htrace_of_record
#print axioms recordMatch_step_bound
#print axioms recordMatch_of_record
end ORRW.Theorem11.Coupling
