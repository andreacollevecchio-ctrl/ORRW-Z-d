import PeriodicGreenCoordinates
import PeriodicProposalRealization

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock
variable {d : ℕ} {I : Type*} [Fintype I] (Γ : PeriodicGraph (Cell d) I)

/-- For the periodic neighbour table of an undirected graph the reverse labelled
half-edge is unique, and each unused label may be its own reverse. -/
theorem periodic_reverse_labels
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j) :
    ∃ rev : I × Fin (2*Γ.Δ) ≃ I × Fin (2*Γ.Δ),
      (∀ p, (rev p).1 = (move Γ.table p.1 p.2).2) ∧
      ∀ p, (move Γ.table (rev p).1 (rev p).2).1 = -(move Γ.table p.1 p.2).1 := by
  classical
  let back (i : I) (v : {z // z ∈ Γ.nbr i}) : {z // z ∈ Γ.nbr v.val.2} :=
    ⟨(-v.val.1,i),undirected i _ _ v.property⟩
  let rev (p : I × Fin (2*Γ.Δ)) : I × Fin (2*Γ.Δ) :=
    if h : ∃ v : {z // z ∈ Γ.nbr p.1}, Γ.lab p.1 v = p.2 then
      let v := h.choose
      (v.val.2, Γ.lab v.val.2 (back p.1 v))
    else p
  have atEdge (i : I) (v : {z // z ∈ Γ.nbr i}) :
      rev (i,Γ.lab i v) = (v.val.2, Γ.lab v.val.2 (back i v)) := by
    have h : ∃ u, Γ.lab i u = Γ.lab i v := ⟨v,rfl⟩
    have eq := (Γ.lab i).injective h.choose_spec
    dsimp only [rev]
    rw [dif_pos h]
    exact congrArg (fun u : {z // z ∈ Γ.nbr i} => (u.val.2,Γ.lab u.val.2 (back i u))) eq
  have unused (i : I) (l : Fin (2*Γ.Δ)) (h : ¬ ∃ v, Γ.lab i v = l) :
      rev (i,l) = (i,l) := dif_neg h
  have unusedMove (i : I) (l : Fin (2*Γ.Δ)) (h : ¬ ∃ v, Γ.lab i v = l) :
      move Γ.table i l = (0,i) := by simp only [move,PeriodicGraph.table,dif_neg h,Option.getD_none]
  have edgeMove (i : I) (v : {z // z ∈ Γ.nbr i}) : move Γ.table i (Γ.lab i v) = v.val := by
    simp only [move,Γ.table_eq_some.mpr ⟨v,rfl,rfl⟩,Option.getD_some]
  have invol : Function.Involutive rev := by
    rintro ⟨i,l⟩
    by_cases h : ∃ v, Γ.lab i v = l
    · obtain ⟨⟨⟨g,j⟩,hg⟩,rfl⟩ := h
      rw [atEdge,atEdge]
      simp [back]
    · rw [unused _ _ h,unused _ _ h]
  refine ⟨invol.toPerm rev,?_,?_⟩
  · rintro ⟨i,l⟩
    change (rev (i,l)).1 = (move Γ.table i l).2
    by_cases h : ∃ v, Γ.lab i v = l
    · obtain ⟨v,rfl⟩ := h
      rw [atEdge]
      rw [edgeMove]
    · rw [unused _ _ h,unusedMove _ _ h] 
  · rintro ⟨i,l⟩
    change (move Γ.table (rev (i,l)).1 (rev (i,l)).2).1 = -(move Γ.table i l).1
    by_cases h : ∃ v, Γ.lab i v = l
    · obtain ⟨v,rfl⟩ := h
      rw [atEdge]
      rw [edgeMove,edgeMove]
    · rw [unused _ _ h,unusedMove _ _ h]; simp

#print axioms periodic_reverse_labels
end ORRW.Theorem11.Coupling
