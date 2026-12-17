import NearestProposalWindowLaw

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
open ORRW.ControllerWindowPredicates ORRW.ChildRestriction
variable {d : ℕ}

noncomputable def cellEmbedding (d : ℕ) : Zd d →+ Cell d :=
  AddMonoidHom.mk' latticePoint latticePoint_add

theorem cellEmbedding_injective (d : ℕ) : Function.Injective (cellEmbedding d) := by
  intro x y eq
  funext j
  have coord := congrArg (fun p : Cell d => p j) eq
  change (x j : ℝ) = (y j : ℝ) at coord
  exact_mod_cast coord

noncomputable def normalizedEmbedding (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) :
    Zd d →+ Cell d := (matrixCellEquiv W inv).toLinearEquiv.toLinearMap.toAddMonoidHom.comp (cellEmbedding d)

private theorem normalized_injective (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) :
    Function.Injective (normalizedEmbedding W inv) :=
  (matrixCellEquiv W inv).injective.comp (cellEmbedding_injective d)

theorem normalize_directions (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) :
    changeCoordinates W (embeddedDirections (cellEmbedding d)) = embeddedDirections (normalizedEmbedding W inv) := rfl

theorem normalized_directions_lattice (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) :
    TableInLattice (changeCoordinates W (embeddedDirections (cellEmbedding d))) (matrixCellEquiv W inv) := by
  rintro i l g j h
  change some (matrixCellEquiv W inv (latticePoint (stepVec l)), ()) = some (g,j) at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨stepVec l,(matrixCellEquiv W inv).symm_apply_apply _⟩

/-- On the signed-direction nearest-neighbour table, local controller inputs and the
finite-horizon Green bounds give the genuine-jump variance rate. All scale and
error constants are fixed before the reinforcement. -/
theorem variance_rate_of_local_direction_policies [NeZero d]
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) (G Cv Kc Cex k1 : ℝ)
    (hG : 0 ≤ G) (hCv : 0 < Cv) (hK : 0 ≤ Kc+1) (hCex : 0 ≤ Cex) (hk1 : 0 ≤ k1) (R₀ : ℕ) :
    let T := embeddedDirections (cellEmbedding d)
    let S := changeCoordinates W T
    ∃ (Jt : ℝ) (a₀ : ℝ≥0∞) (D : ℝ), 0 ≤ Jt ∧
      (∀ r z, dist (tick S r z).1 z.1 ≤ Jt) ∧ 2⁻¹ ≤ a₀ ∧ a₀<1 ∧ 0≤D ∧
    ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a →
      (∀ n, GreenBound S a ha G n) →
      (∀ R : ℕ, R₀ ≤ R →
        let ν := tickLaw Unit (Dir d) a ha
        (∀ z : St (Cell d) Unit, (iid ν (hScale R+1)).real {w | ∃ u, (hScale R:ℝ)^(0.6:ℝ) <
          cellVisits (markedProposalCell T z w) u (hScale R+1)} ≤ (hScale R:ℝ)^(-(25*(Pstar d+9)))) ∧
        ∃ (count : ℕ) (centres : Set (Cell d)),
          let C := fun x => policyWindowTests R x Cv Kc count centres
          ∀ n, 100*R^2 < n → ∀ (i : Unit) (x : Cell d) (M : ℕ), n+1 ≤ M →
            ∀ policy : CoverPolicy S i R (M+R^2) x (C x),
            ∃ Trig, (iid ν (M+R^2+1+(hScale R+1))).real Trig ≤ 3*(R:ℝ)^(-(Pstar d+5)) ∧
              PolicyInputsW S i R (M+R^2) x (C x) Cex k1 Jt policy Trig) →
      ∃ q : ℝ, 0.9/d ≤ q ∧ q ≤ 1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        ∀ (n : ℕ) (k : Fin d), 1≤n → |variance d a ha n k - n*q| ≤ D*(n:ℝ)^(0.56:ℝ) := by
  intro T S
  let e := normalizedEmbedding W inv
  have he := normalized_injective W inv
  obtain ⟨Jt,j0,step,localWindows⟩ := readyAt_windows_of_local_policies T (NeZero.one_le)
    W inv (matrixCellEquiv W inv) (normalized_directions_lattice W inv) Cv Kc Cex k1 hCv hK hCex hk1
  obtain ⟨m₀,windows⟩ := eventually_atTop.1 (localWindows.and ((eventually_freshB_ge R₀).and (eventually_ge_atTop 1)))
  obtain ⟨a₀,D,half,lt,d0,rate⟩ := variance_rate_of_proposal_readyAt e he G (Kc+1) 1
    hG hK zero_le_one m₀
  refine ⟨Jt,a₀,D,j0,step,half,lt,d0,?_⟩
  intro a ha low green data
  apply rate a ha low (embedded_green_sum e he a ha G hG green)
  intro m hm
  obtain ⟨test,hR,hm1⟩ := windows m hm
  obtain ⟨site,count,centres,inputs⟩ := data _ hR
  rw [embedded_ready_windows e he]
  apply (test a ha count centres site inputs ()).trans
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have cmp := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (-1000:ℝ) ≤ -2)
  simpa [Real.rpow_neg (zero_le_one.trans one), Real.rpow_two,one_div] using cmp

#print axioms normalized_directions_lattice
#print axioms variance_rate_of_local_direction_policies
end ORRW.FreshLatticeSymmetry.NN
