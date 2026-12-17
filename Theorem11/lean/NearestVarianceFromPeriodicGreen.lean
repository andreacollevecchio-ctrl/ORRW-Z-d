import PeriodicNearestGreenTransfer

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ} [NeZero d]

/-- The quantitative variance clause for the actual genuine-jump walk follows
from Green on the normalized periodic graph table and child estimates on the
signed-direction table. The same matrix expresses both sets of estimates. -/
theorem variance_rate_of_periodic_green_and_direction_child (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (G Cv Kc : ℝ) (g0 : 0 ≤ G) (cv : 0 < Cv) (kk : 0 ≤ Kc+1) (R₀ : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    let T := changeCoordinates W (embeddedDirections (cellEmbedding d))
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹ ≤ a₀ ∧ a₀<1 ∧ 0≤D ∧
    ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a →
      (∀ n, GreenBound (changeCoordinates W Γ.table) a ha G n) →
      (∀ R ≥ R₀, ChildData T a ha Cv (Pstar d) Kc R) →
      ∃ q : ℝ, 0.9/d ≤ q ∧ q ≤ 1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        ∀ (n : ℕ) (k : Fin d), 1≤n → |variance d a ha n k - n*q| ≤ D*(n:ℝ)^(0.56:ℝ) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  let T := changeCoordinates W (embeddedDirections (cellEmbedding d))
  let e := normalizedEmbedding W inv
  have inj : Function.Injective e := (matrixCellEquiv W inv).injective.comp (cellEmbedding_injective d)
  obtain ⟨J,j0,step⟩ := exists_stepBound (embeddedDirections (cellEmbedding d)) W
  have stepp : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ J := fun r z => by rw [← dist_eq_norm]; exact step r z
  have test := readyAt_windows_of_child_estimates (matrixCellEquiv W inv) (normalized_directions_lattice W inv)
    NeZero.one_le J j0 stepp (Kc+1) Cv kk cv
  obtain ⟨m₀,windows⟩ := eventually_atTop.1 (test.and ((eventually_freshB_ge R₀).and (eventually_ge_atTop 4)))
  obtain ⟨a₀,D,half,small,d0,rate⟩ := variance_rate_of_proposal_readyAt e inj (2*G) (Kc+1) 1
    (by positivity) kk zero_le_one m₀
  refine ⟨a₀,D,half,small,d0,?_⟩
  intro a ha low green child
  have direct (n : ℕ) := normalized_green_of_periodic W inv a ha G n (green (2*n+1))
  apply rate a ha low (embedded_green_sum e inj a ha _ (by positivity) direct)
  intro m hm
  obtain ⟨get,hR,h4⟩ := windows m hm
  have bad := get (tickLaw Unit (Dir d) a ha) (spliceChildAt_of_childData T a ha Cv Kc m h4 (child _ hR)) ()
  rw [embedded_ready_windows e inj]
  apply bad.trans
  have one : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have cmp := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (-1000:ℝ) ≤ -2)
  simpa [Real.rpow_neg (zero_le_one.trans one),Real.rpow_two,one_div] using cmp

#print axioms variance_rate_of_periodic_green_and_direction_child
end ORRW.FreshLatticeSymmetry.NN
