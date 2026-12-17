import RecordedFreshCentreBound

open Filter Set
open scoped Classical
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

/-- The inverse of the coordinate transformation takes the displacement table to integer coordinates. -/
def TableInLattice (T : Table (Cell d) I L) (e : Cell d ≃L[ℝ] Cell d) :=
  ∀ i l g j, T i l = some (g,j) → ∃ w : Fin d → ℤ, e.symm g = latticePoint w

private theorem lattice_run (T : Table (Cell d) I L) (e : Cell d ≃L[ℝ] Cell d)
    (lat : TableInLattice T e) (p : List Row) (s : Cell d × I × Marks (Cell d) I)
    (hx : ∃ w : Fin d → ℤ,e.symm s.1=latticePoint w) :
    ∃ w : Fin d → ℤ, e.symm (run T s p).1 = latticePoint w := by
  induction p generalizing s with
  | nil => exact hx
  | cons r rs ih =>
    apply ih (tick T r s)
    obtain ⟨w,hw⟩ := hx
    rcases s with ⟨x,i,H⟩
    change e.symm x = latticePoint w at hw
    cases h : T i (r i).1 with
    | none => exact ⟨w,by simpa [tick,localTick,h] using hw⟩
    | some v =>
      obtain ⟨g,j⟩ := v
      obtain ⟨y,hy⟩ := lat _ _ _ _ h
      by_cases ok : s((0,i),(g,j))∈H ∨ (r i).2=true
      · exact ⟨w+y,by simp [tick,localTick,h,ok,hw,hy,latticePoint_add]⟩
      · exact ⟨w,by simpa [tick,localTick,h,ok] using hw⟩

/-- Packing for the manuscript coordinates e(ℤᵈ), including anisotropic transformations. -/
theorem transformed_centres_card [Fintype I] [Fintype L] (T : Table (Cell d) I L)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (J : ℝ) (J0 : 0≤J)
    (step : ∀ r s, ‖(tick T r s).1-s.1‖≤J) (i : I) (m : ℕ) :
    let spacing := (1+‖e.symm.toContinuousLinearMap‖)⁻¹
    ((reachableCentres T i m).card : ℝ) ≤ (1+2*J/spacing)^d*((m:ℝ)+1)^d := by
  intro spacing
  have positive : 0 < 1+‖e.symm.toContinuousLinearMap‖ := by positivity
  apply centres_count _ 0 J spacing m (inv_pos.mpr positive) J0
  · have repr (y) (hy : y∈reachableCentres T i m) : ∃ w : Fin d → ℤ, e.symm y=latticePoint w := by
      obtain ⟨⟨v,j⟩,_,rfl⟩ := Finset.mem_image.mp hy
      exact lattice_run T e lat ((List.ofFn v).take j.val) (0,i,∅) ⟨0,by simp⟩
    intro y hy z hz ne
    obtain ⟨a,ha⟩ := repr y hy
    obtain ⟨b,hb⟩ := repr z hz
    have diff : a-b ≠ 0 := by
      intro eq
      rw [sub_eq_zero.mp eq,← hb] at ha
      exact ne (e.symm.injective ha)
    have one := one_le_norm_latticePoint diff
    rw [latticePoint_sub,← ha,← hb,← map_sub] at one
    change (1+‖e.symm.toContinuousLinearMap‖)⁻¹ ≤ dist y z
    rw [inv_eq_one_div,div_le_iff₀ positive,dist_eq_norm]
    have le := e.symm.toContinuousLinearMap.le_opNorm (y-z)
    change ‖e.symm (y-z)‖ ≤ _ at le
    nlinarith [norm_nonneg (y-z)]
  · intro y hy
    obtain ⟨⟨v,j⟩,_,rfl⟩ := Finset.mem_image.mp hy
    have travel := ORRW.ChildRestriction.run_dist T J (fun r z => by simpa [dist_eq_norm] using step r z)
      ((List.ofFn v).take j.val) (0,i,∅)
    have len : ((List.ofFn v).take j.val).length ≤ m := by simp
    exact travel.trans (by rw [mul_comm J]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast len) J0)

#print axioms transformed_centres_card
end ORRW.Theorem11.Coupling
