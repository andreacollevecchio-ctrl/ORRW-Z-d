import NearestPeriodicMarkedSite
import PeriodicCommonJumpRate

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ} [NeZero d]

set_option maxHeartbeats 1600000 in
/-- Central inversion preserves the full periodic labelling, including the
unused half of the labels. The single type needs no preliminary moves. -/
theorem direction_clock_geometry (e : Zd d →+ Cell d) (inj : Function.Injective e) :
    Nonempty (Geometry Unit (directionGraph e inj).table) := by
  let Γ := directionGraph e inj
  obtain ⟨f,same⟩ := periodic_direction_labels e inj
  let flip : Equiv.Perm (Dir d × Bool) := (show Function.Involutive
    (fun p : Dir d × Bool => ((p.1.1,!p.1.2),p.2)) from by rintro ⟨⟨j,b⟩,g⟩;simp).toPerm _
  let symm : ORRW.Theorem11.TypeSynchronization.TableSymmetry Γ.table := {
    A := (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv
    b := fun _ => 0
    φ := Equiv.refl _
    ρ := fun _ => (f.symm.trans flip).trans f
    table := by
      rintro ⟨⟩ l
      obtain ⟨⟨⟨j,b⟩,g⟩,rfl⟩ := f.surjective l
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.refl_apply]
      rw [f.symm_apply_apply ((j,b),g)]
      change Γ.table () (f ((j,!b),g)) = (Γ.table () (f ((j,b),g))).map _
      rw [same,same]
      cases g with
      | false => rfl
      | true =>
        have neg : stepVec (j,!b) = -stepVec (j,b) := by
          funext i;cases b <;> by_cases h : i=j <;> simp [stepVec,h]
        simp [halfIdleTable,embeddedDirections,neg] }
  let l : Dir d := Classical.choice inferInstance
  refine ⟨{root := (),parent := id,label := fun _ => f (l,false),height := 0,
           fixes := rfl,reaches := fun i => Subsingleton.elim _ _,
           hold := (same _).trans rfl,parentEdge := fun _ h => (h (Subsingleton.elim ..)).elim,
           symmetry := fun _ => symm,fixed := ?_,step := ∑ l : Dir d, ‖e (stepVec l)‖,
           step_nonneg := Finset.sum_nonneg fun _ _ => norm_nonneg _,edge := ?_}⟩
  · intro x hx
    have eq : -x=x := hx ()
    ext j
    exact eq_zero_of_neg_eq (congrArg (fun y : Cell d => y j) eq)
  · rintro ⟨⟩ p x ⟨⟩ eq
    obtain ⟨⟨v,g⟩,rfl⟩ := f.surjective p
    rw [same] at eq
    cases g with
    | false => contradiction
    | true =>
      have xx : e (stepVec v)=x := congrArg Prod.fst (Option.some.inj eq)
      rw [← xx]
      exact Finset.single_le_sum (f := fun v : Dir d => ‖e (stepVec v)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ v)

theorem direction_graph_lattice (d : ℕ) [NeZero d] :
    LatticeTable (directionGraph (cellEmbedding d) (cellEmbedding_injective d)).table := by
  obtain ⟨f,same⟩ := periodic_direction_labels (cellEmbedding d) (cellEmbedding_injective d)
  rintro ⟨⟩ p x ⟨⟩ eq
  obtain ⟨⟨v,g⟩,rfl⟩ := f.surjective p
  rw [same] at eq
  cases g with
  | false => contradiction
  | true => exact ⟨stepVec v,(congrArg Prod.fst (Option.some.inj eq)).symm⟩

#print axioms direction_clock_geometry
#print axioms direction_graph_lattice
end ORRW.FreshLatticeSymmetry.NN
