import PeriodicMarkedSite
import NearestVarianceFromPeriodicGreen

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical BigOperators
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
open ORRW.ControllerWindowPredicates ORRW.ChildRestriction ORRW.Theorem11.Occupation ORRW.ParentWindowTiling
variable {d : ℕ}

private theorem direction_lattice (d : ℕ) : LatticeTable (embeddedDirections (cellEmbedding d)) := by
  rintro i l x j eq
  exact ⟨stepVec l,(congrArg Prod.fst (Option.some.inj eq)).symm⟩

private noncomputable def direction_reversal (d : ℕ) : PeriodicReversal (embeddedDirections (cellEmbedding d)) where
  rev := (show Function.Involutive (fun p : Unit × Dir d => ((),p.2.1,!p.2.2)) from by
    rintro ⟨⟨⟩,i,b⟩
    simp).toPerm _
  involutive := by rintro ⟨⟨⟩,i,b⟩; cases b <;> rfl
  reverseType := fun _ => Subsingleton.elim _ _
  reverseMove := by
    rintro ⟨⟨⟩,i,b⟩
    change cellEmbedding d (stepVec (i,!b)) = -(cellEmbedding d (stepVec (i,b)))
    rw [← map_neg]
    congr 1
    funext j
    by_cases h : j=i <;> cases b <;> simp [stepVec,h]

/-- Unit coordinate steps generate every displacement in the integer lattice. -/
theorem direction_lattice_connected (d : ℕ) : LatticeConnected (embeddedDirections (cellEmbedding d)) := by
  let reach := fun v : Zd d => ∀ x : Zd d, Relation.ReflTransGen (latticeAdj (embeddedDirections (cellEmbedding d)))
    (x,()) (x+v,())
  have zero : reach 0 := fun x => by simp only [add_zero]; exact .refl
  have add (u v : Zd d) (hu : reach u) (hv : reach v) : reach (u+v) := fun x => by
    rw [← add_assoc]
    exact (hu x).trans (hv (x+u))
  have unit (l : Dir d) : reach (stepVec l) := fun x => by
    apply Relation.ReflTransGen.single
    refine ⟨l,?_⟩
    change some (latticePoint (stepVec l),()) = some (latticePoint (x+stepVec l)-latticePoint x,())
    rw [latticePoint_add,add_sub_cancel_left]
  have step (j : Fin d) (b : Bool) :
      stepVec (j,b) = Pi.single j (if b then (1:ℤ) else -1) := by
    funext k
    by_cases eq : k=j
    · subst k; simp [stepVec]
    · simp [stepVec,Pi.single_apply,eq,Ne.symm eq]
  have axis (j : Fin d) (v : ℤ) : reach (Pi.single j v) := by
    refine Int.induction_on (p := fun k => reach (Pi.single j k)) v ?_ ?_ ?_
    · simpa using zero
    · intro n ih
      rw [Pi.single_add]
      exact add _ _ ih (by simpa only [step,if_true] using unit (j,true))
    · intro n ih
      rw [sub_eq_add_neg,Pi.single_add]
      exact add _ _ ih (by simpa only [step,Bool.false_eq_true,if_false] using unit (j,false))
  rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩
  have allv (v : Zd d) : reach v := by
    have total := Finset.sum_induction (s := Finset.univ) (fun j => Pi.single j (v j)) reach add zero (fun j _ => axis j (v j))
    rwa [Finset.univ_sum_single] at total
  simpa using allv (y-x) x

/-- The marked-site estimate on the signed-direction table at every real
starting position and with arbitrary initial marks. -/
theorem nearest_marked_site [NeZero d] (hd : 3 ≤ d) (A : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a≤1), 1/2 ≤ a.toReal →
    ∀ z : St (Cell d) Unit, (iid (tickLaw Unit (Dir d) a ha) (hScale R+1)).real
      {w | ∃ u, (hScale R:ℝ)^(0.6:ℝ) <
        cellVisits (markedProposalCell (embeddedDirections (cellEmbedding d)) z w) u
          (hScale R+1)} ≤ (hScale R:ℝ)^(-A) :=
  marked_site_periodic _ hd (direction_lattice d) (direction_lattice_connected d) (direction_reversal d) A

/-- The marked-site premise is discharged for the actual signed-direction walk.
The Green input uses the periodic graph with its original padded labels. -/
theorem variance_rate_of_periodic_policy_inputs [NeZero d] (hd : 3 ≤ d)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) (G Cv Kc Cex k1 : ℝ)
    (hG : 0 ≤ G) (hCv : 0 < Cv) (hK : 0 ≤ Kc+1) (hCex : 0 ≤ Cex) (hk1 : 0 ≤ k1) (R₀ : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    let T := embeddedDirections (cellEmbedding d)
    let S := changeCoordinates W T
    ∃ (Jt : ℝ) (a₀ : ℝ≥0∞) (D : ℝ), 0 ≤ Jt ∧
      (∀ r z, dist (tick S r z).1 z.1 ≤ Jt) ∧ 2⁻¹ ≤ a₀ ∧ a₀<1 ∧ 0≤D ∧
    ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a →
      (∀ n, GreenBound (changeCoordinates W Γ.table) a ha G n) →
      (∀ R : ℕ, R₀ ≤ R →
        let ν := tickLaw Unit (Dir d) a ha
        ∃ (count : ℕ) (centres : Set (Cell d)),
          let C := fun x => policyWindowTests R x Cv Kc count centres
          ∀ n, 100*R^2 < n → ∀ (i : Unit) (x : Cell d) (M : ℕ), n+1 ≤ M →
            ∀ policy : CoverPolicy S i R (M+R^2) x (C x),
            ∃ Trig, (iid ν (M+R^2+1+(hScale R+1))).real Trig ≤ 3*(R:ℝ)^(-(Pstar d+5)) ∧
              PolicyInputsW S i R (M+R^2) x (C x) Cex k1 Jt policy Trig) →
      ∃ q : ℝ, 0.9/d ≤ q ∧ q ≤ 1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        ∀ (n : ℕ) (k : Fin d), 1≤n → |variance d a ha n k - n*q| ≤ D*(n:ℝ)^(0.56:ℝ) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  intro T S
  obtain ⟨R₁,bound⟩ := eventually_atTop.1 (nearest_marked_site hd (25*(Pstar d+9)))
  obtain ⟨J,c,D,j0,step,half,small,d0,rate⟩ := variance_rate_of_local_direction_policies W inv
    (2*G) Cv Kc Cex k1 (by positivity) hCv hK hCex hk1 (max R₀ R₁)
  refine ⟨J,c,D,j0,step,half,small,d0,?_⟩
  intro a ha low green inputs
  have ah : 1/2 ≤ a.toReal := by
    have r := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ha) (half.trans low)
    simpa [ENNReal.toReal_inv,one_div] using r
  apply rate a ha low (fun n => normalized_green_of_periodic W inv a ha G n (green (2*n+1)))
  intro R hR
  exact ⟨bound R ((le_max_right ..).trans hR) a ha ah,inputs R ((le_max_left ..).trans hR)⟩

#print axioms direction_lattice_connected
#print axioms nearest_marked_site
#print axioms variance_rate_of_periodic_policy_inputs
end ORRW.FreshLatticeSymmetry.NN
