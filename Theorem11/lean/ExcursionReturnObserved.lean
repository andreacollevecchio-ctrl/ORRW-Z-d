import ExcursionUniformCandidate
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
namespace OuterEntrance
variable {d : ℕ} {Ω : Type*} (reg : Set (Cell d)) (rad : ℝ)
    (Y : Ω → ℕ → Cell d) (T : Ω → ℕ)

/-- A local exit and first re-entry certificate, independent of any excursion
number. It only tests positions through s and the live indicator at s. -/
def returnGap (w : Ω) (s : ℕ) : Prop :=
  s < T w ∧ Y w s ∈ reg ∧ ∃ v u : ℕ, v < u ∧ u < s ∧ Y w v ∈ reg ∧
    rad < ‖Y w u‖ ∧ ∀ j, u ≤ j → j < s → Y w j ∉ reg

theorem returnsAt_iff_gap (inside : ∀ x ∈ reg, ‖x‖ ≤ rad) (w : Ω) (s : ℕ) :
    returnsAt reg rad Y T w s ↔ returnGap reg rad Y T w s := by
  constructor
  · rintro ⟨live,k,rfl⟩
    let v := excStart reg rad Y T k w
    let u := excEnd reg rad Y T k w
    let s := excStart reg rad Y T (k+1) w
    have vu : v < u := excEnd_ge reg rad Y T k w
    have us : u ≤ s := excEnd_le_start_succ reg rad Y T k w
    have memV : Y w v ∈ reg :=
      ((excStart_spec reg rad Y T k w).resolve_right
        (not_le.mpr ((vu.trans_le us).trans live))).2
    have memS : Y w s ∈ reg :=
      ((excStart_spec reg rad Y T (k+1) w).resolve_right (not_le.mpr live)).2
    have out : rad < ‖Y w u‖ := (excEnd_exit reg rad Y T k w).resolve_left
      (not_le.mpr (us.trans_lt live))
    have ne : u ≠ s := by
      intro eq
      rw [eq] at out
      exact (not_le.mpr out) (inside _ memS)
    refine ⟨live,memS,v,u,vu,lt_of_le_of_ne us ne,memV,out,?_⟩
    intro j uj js hj
    exact firstAfter_not (a:=excEnd reg rad Y T k) (Q:=entryQ reg Y T) (w:=w)
      js uj (Or.inl ⟨js.trans live,hj⟩)
  · rintro ⟨live,memS,v,u,vu,us,memV,out,gap⟩
    have before : excStart reg rad Y T 0 w ≤ v := by
      rw [excStart_zero]
      exact firstAfter_le (Nat.zero_le _) (Or.inl ⟨vu.trans (us.trans live),memV⟩)
    have existsAfter : ∃ k, u < excStart reg rad Y T k w := by
      refine ⟨excCount reg rad Y T w,?_⟩
      by_contra! h
      exact (lt_irrefl _) ((real_excursion_iff reg rad Y T w _).mpr
        (h.trans_lt (us.trans live)))
    have after := Nat.find_spec existsAfter
    cases h : Nat.find existsAfter with
    | zero =>
      rw [h] at after
      exact ((lt_irrefl _) ((after.trans_le before).trans vu)).elim
    | succ k =>
      rw [h] at after
      have le : excStart reg rad Y T k w ≤ u := by
        apply le_of_not_gt
        intro bad
        have := Nat.find_min' existsAfter bad
        omega
      have lt : excStart reg rad Y T k w < u := by
        apply lt_of_le_of_ne le
        intro eq
        have hit := ((excStart_spec reg rad Y T k w).resolve_right
          (not_le.mpr (le.trans_lt (us.trans live)))).2
        rw [eq] at hit
        exact (not_le.mpr out) (inside _ hit)
      have endLe : excEnd reg rad Y T k w ≤ u :=
        firstAfter_le lt (Or.inr out)
      refine ⟨live,k,le_antisymm ?_ ?_⟩
      · apply le_of_not_gt
        intro early
        have hit := ((excStart_spec reg rad Y T (k+1) w).resolve_right
          (not_le.mpr (early.trans live))).2
        exact gap _ after.le early hit
      · rw [excStart_succ]
        exact firstAfter_le (endLe.trans us.le) (Or.inl ⟨live,memS⟩)

/-- For the physical entry and exit sets the gap test is observable. -/
theorem returnsAt_observed {H : Type*} {hist : ℕ → Ω → H}
    (inside : ∀ x ∈ reg, ‖x‖ ≤ rad) (hd : HistData hist Y T) :
    HistDet hist (returnsAt reg rad Y T) := by
  have transfer (s : ℕ) (w v) (eq : hist s w = hist s v)
      (h : returnGap reg rad Y T w s) : returnGap reg rad Y T v s := by
    obtain ⟨live,entry,i,j,ij,js,mem,out,gap⟩ := h
    have path := hd.walk s w v eq
    rw [path s le_rfl] at entry
    rw [path i (by omega)] at mem
    rw [path j js.le] at out
    refine ⟨lt_of_not_ge (fun h => (not_le.mpr live) ((hd.stop s w v eq).mpr h)),
      entry,i,j,ij,js,mem,out,?_⟩
    intro k jk ks
    rw [← path k ks.le]
    exact gap k jk ks
  intro s w v eq
  rw [returnsAt_iff_gap reg rad Y T inside,returnsAt_iff_gap reg rad Y T inside]
  exact ⟨transfer s w v eq, transfer s v w eq.symm⟩

theorem returnsAt_fine_iff (F : FineData d) (hx : 0 ≤ F.sc.ξ) (w : Ω) (s : ℕ) :
    returnsAt (entrySet F) (exitRadius F) Y T w s ↔ returnGap (entrySet F) (exitRadius F) Y T w s := by
  apply returnsAt_iff_gap
  intro x hx'
  exact (excEntry_norm F.centres F.sc.r F.sc.R hx').trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end OuterEntrance
end ORRW.Theorem11.Coupling
