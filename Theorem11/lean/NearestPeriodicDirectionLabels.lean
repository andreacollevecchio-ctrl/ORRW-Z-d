import HalfIdleGreenComparison
import NearestVarianceFromController

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ}

private theorem step_injective (d : ℕ) : Function.Injective (@stepVec d) := by
  rintro ⟨i,b⟩ ⟨k,c⟩ eq
  have ci := congrFun eq i
  by_cases h : i=k
  · subst k
    cases b <;> cases c <;> simp_all [stepVec]
  · cases b <;> simp [stepVec,h] at ci

/-- The standard 2d-neighbour periodic graph in the chosen cell coordinates. -/
noncomputable def directionGraph [NeZero d] (e : Zd d →+ Cell d) (inj : Function.Injective e) :
    PeriodicGraph (Cell d) Unit where
  nbr _ := Finset.univ.image (fun l : Dir d => (e (stepVec l),()))
  loopFree := by
    rintro ⟨⟩ bad
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp bad
    exact stepVec_ne_zero l (inj ((congrArg Prod.fst eq).trans e.map_zero.symm))
  hasNbr := fun _ => Finset.univ_nonempty.image _

/-- The arbitrary numbering in PeriodicGraph.lab is a permutation of 2d
active and 2d unused labels. -/
theorem periodic_direction_labels [NeZero d] (e : Zd d →+ Cell d) (inj : Function.Injective e) :
    let Γ := directionGraph e inj
    ∃ label : (Dir d × Bool) ≃ Fin (2*Γ.Δ), ∀ p,
      Γ.table () (label p) = halfIdleTable (embeddedDirections e) () p := by
  classical
  intro Γ
  let v := fun l : Dir d => (e (stepVec l),())
  have vi : Function.Injective v := fun _ _ h => step_injective d (inj (congrArg Prod.fst h))
  let nb : Dir d ≃ {y // y ∈ Γ.nbr ()} := Equiv.ofBijective
    (fun l => ⟨v l,Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => vi (congrArg Subtype.val h),by
      rintro ⟨y,hy⟩
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨l,rfl⟩⟩
  let f := nb.toEmbedding.trans (Γ.lab ())
  have card : Γ.Δ = Fintype.card (Dir d) := by
    change Finset.univ.sup (fun i => (Γ.nbr i).card) = _
    rw [Finset.univ_unique,Finset.sup_singleton]
    simpa only [Fintype.card_coe] using (Fintype.card_congr nb).symm
  let off := (Set.range f)ᶜ
  have sz : Fintype.card (Dir d) = Fintype.card off := by
    rw [show Fintype.card off = _ from Fintype.card_compl_set (Set.range f),Fintype.card_fin,Fintype.card_range,card]
    omega
  let unused := Fintype.equivOfCardEq sz
  let encode : Dir d × Bool → Fin (2*Γ.Δ) := fun p => if p.2 then f p.1 else (unused p.1).val
  have disj (u l) : (unused u).val ≠ f l := fun h => (unused u).prop ⟨l,h.symm⟩
  have bij : Function.Bijective encode := by
    constructor
    · rintro ⟨u,b⟩ ⟨l,c⟩ eq
      cases b <;> cases c <;> simp only [encode,Bool.false_eq_true,if_false,if_true] at eq
      · exact Prod.ext (unused.injective (Subtype.ext eq)) rfl
      · exact False.elim (disj _ _ eq)
      · exact False.elim (disj _ _ eq.symm)
      · exact Prod.ext (f.injective eq) rfl
    · intro y
      by_cases hy : y ∈ Set.range f
      · obtain ⟨l,rfl⟩ := hy
        exact ⟨(l,true),rfl⟩
      · exact ⟨(unused.symm ⟨y,hy⟩,false),congrArg Subtype.val (unused.apply_symm_apply _)⟩
  refine ⟨Equiv.ofBijective encode bij,?_⟩
  rintro ⟨l,b⟩
  cases b with
  | true => exact Γ.table_eq_some.mpr ⟨nb l,rfl,rfl⟩
  | false =>
    change Γ.table () (unused l).val = none
    cases h : Γ.table () (unused l).val with
    | none => rfl
    | some v =>
      obtain ⟨y,eq,_⟩ := Γ.table_eq_some.mp h
      obtain ⟨j,rfl⟩ := nb.surjective y
      exact False.elim (disj l j eq.symm)

#print axioms periodic_direction_labels
end ORRW.FreshLatticeSymmetry.NN
