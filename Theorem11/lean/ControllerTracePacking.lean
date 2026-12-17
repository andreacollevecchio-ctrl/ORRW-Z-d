import ControllerNestedRecord

/-! Distinct retained cells in the holes of a normalized periodic lattice. -/
open Set
open scoped Classical BigOperators
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.Theorem11.Occupation ORRW.ControllerWindowPredicates

open private lattice_run from FreshLatticePacking
open private policyAt_next_entry from ControllerNestedRecord

private theorem policy_cell_in_lattice {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List (Rows I L)) :
    ∃ w : Fin d → ℤ, e.symm (policyAt P p).1.1 = latticePoint w := by
  let mem := fun s : St (Cell d) I => ∃ w : Fin d → ℤ, e.symm s.1 = latticePoint w
  have tickMem (s : St (Cell d) I) (r : Rows I L) (h : mem s) : mem (tick T r s) := by
    simpa only [run] using lattice_run T e lat [r] s h
  have enter {s z : CRec (Cell d) I} {fl cp : CRec (Cell d) I → Prop}
      (en : (childTest (freshSetup T (Metric.closedBall c (4*(R:ℝ)))) fl cp).enter s z)
      (hs : mem s.1) : mem z.1 := by
    rcases en with rfl | ⟨_,_,_,_,_,path⟩
    · exact hs
    · have lift {a b : St (Cell d) I}
          (chain : Relation.ReflTransGen (Ext (freshSetup T (Metric.closedBall c (4*(R:ℝ))))) a b)
          (h : mem a) : mem b := by
        induction chain with
        | refl => exact h
        | tail _ step ih =>
          cases step with
          | tickIn _ _ => exact tickMem _ _ ih
          | ctrl _ _ _ h => exact (h (Set.mem_univ _)).elim
          | exitCtrl _ _ h => exact (h (Set.mem_univ _)).elim
      exact lift path hs
  have start : mem ((0,i,∅) : St (Cell d) I) := ⟨0,by simp⟩
  induction p using List.reverseRecOn with
  | nil => exact enter (policyAt_nil_enter P) start
  | append_singleton p r ih =>
    exact enter (policyAt_next_entry P p r) (tickMem _ r ih)

/-- The corrected packing field of a window input. All trace cells may
come from observed parent prefixes, including controller re-entries. Hole
centres are arbitrary and the trace is centred at the parent cell. -/
theorem policy_trace_hole_packing {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (holes : Finset (Cell d))
    (count : ℕ) (bound : holes.card ≤ count) (trace : ℕ → Finset (Cell d))
    (actual : ∀ j y, y ∈ trace j → ∃ p, y = (policyAt P p).1.1-c)
    (l : ℝ) (hl : 0 ≤ l) :
    let Cnt := (count:ℝ) * (1+2*(1+‖e.symm.toContinuousLinearMap‖))^d
    ∀ j (B : Finset (Cell d)), B ⊆ trace j → (∀ y ∈ B, ∃ u ∈ holes, dist y u ≤ l) →
      (B.card:ℝ) ≤ Cnt * (l+1)^d := by
  classical
  intro Cnt j B sub inside
  let s := (1+‖e.symm.toContinuousLinearMap‖)⁻¹
  have s0 : 0 < 1+‖e.symm.toContinuousLinearMap‖ := by positivity
  have hs : 0 < s := inv_pos.mpr s0
  have sep (y) (hy : y ∈ B) (z) (hz : z ∈ B) (ne : y ≠ z) : s ≤ dist y z := by
    obtain ⟨p,rfl⟩ := actual j y (sub hy)
    obtain ⟨q,rfl⟩ := actual j z (sub hz)
    obtain ⟨a,ha⟩ := policy_cell_in_lattice T e lat i R N c C P p
    obtain ⟨b,hb⟩ := policy_cell_in_lattice T e lat i R N c C P q
    have diff : a-b ≠ 0 := by
      intro same
      apply ne
      rw [sub_eq_zero.mp same,← hb] at ha
      rw [e.symm.injective ha]
    have one := one_le_norm_latticePoint diff
    rw [latticePoint_sub,← ha,← hb,← map_sub] at one
    dsimp only [s]
    rw [inv_eq_one_div,div_le_iff₀ s0,dist_eq_norm,sub_sub_sub_cancel_right]
    have le := e.symm.toContinuousLinearMap.le_opNorm ((policyAt P p).1.1-(policyAt P q).1.1)
    change ‖e.symm _‖ ≤ _ at le
    nlinarith only [one,le,norm_nonneg ((policyAt P p).1.1-(policyAt P q).1.1)]
  let ball := fun u => B.filter (fun y => dist y u ≤ l)
  have card (u) : ((ball u).card:ℝ) ≤ ((1+2*(1+‖e.symm.toContinuousLinearMap‖))*(l+1))^d := by
    have h := packing_count (ball u) u l s hs hl
      (fun y hy z hz ne => sep y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 ne)
      (fun _ hy => (Finset.mem_filter.mp hy).2)
    apply h.trans
    apply pow_le_pow_left₀ (by positivity)
    dsimp only [s]
    rw [div_inv_eq_mul]
    nlinarith only [hl,s0.le]
  have union : B ⊆ holes.biUnion ball := by
    intro y hy
    obtain ⟨u,hu,near⟩ := inside y hy
    exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨hy,near⟩⟩
  have natBound := (Finset.card_le_card union).trans Finset.card_biUnion_le
  have realBound : (B.card:ℝ) ≤ ∑ u ∈ holes, ((ball u).card:ℝ) := by exact_mod_cast natBound
  apply realBound.trans
  apply (Finset.sum_le_sum (fun u _ => card u)).trans
  rw [Finset.sum_const,nsmul_eq_mul,mul_pow]
  dsimp only [Cnt]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)

end ORRW.Theorem11.Coupling
