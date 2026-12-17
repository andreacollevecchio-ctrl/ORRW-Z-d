import GreenStepFamily

open Filter
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
variable {d : ℕ} {I L : Type*}

/-- The normalized whitened starting radius on each live crossing history meets the
initial-radius conditions of recorded_annulus_crossing once the label radius is large. -/
theorem green_annulus_start_window (T : Table (Cell d) I L) (W : Matrix (Fin d) (Fin d) ℝ)
    (J : ℝ) (J0 : 0 ≤ J) (edge : ∀ i l u j, T i l = some (u,j) → ‖u‖ ≤ J)
    (up : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖) :
    ∀ᶠ r : ℝ in atTop, ∀ (i : I) (x : Cell d) (word : List (Rows I L)) (s : ℝ)
      (kill k j l : ℕ), 0 < s → 2*J < s → labelRadius s k ≤ ‖Matrix.toEuclideanLin W x‖ →
      let X := fun t => ‖Matrix.toEuclideanLin W (pos T i word t-x)‖
      let h := radialRecord X s kill k j
      h.2 = some (l+1) → r = labelRadius s (l+1) →
      let init := Matrix.toEuclideanLin W ((recordedState T i word h.1).1-x)
      1-r^(-0.01:ℝ) ≤ annulusRadius r init ∧ annulusRadius r init ≤ 1+r^(-0.01:ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.99)).eventually_ge_atTop (2*J),
    eventually_ge_atTop (1:ℝ)] with r large hr
  intro i x word s kill k j l hs hD near X h lab eq init
  have initNear : labelRadius s k ≤ X 0 := by
    simpa only [X,pos,List.take_zero,run,List.foldl_nil,zero_sub,map_neg,norm_neg] using near
  have jump t : |X (t+1)-X t| ≤ 2*J :=
    radialNormStep W x _ _ J up (proposalStepBound T i J J0 edge word t)
  have live := (radialRecord_valid X s kill k j).2.2 l lab
  have err := abs_le.mp (radialRecord_overshoot X s (2*J) kill k hs hD (by linarith)
    initNear jump j (l+1) lab live)
  change -(2*J) ≤ X h.1 - labelRadius s (l+1) ∧ X h.1 - labelRadius s (l+1) ≤ 2*J at err
  rw [← eq] at err
  have rp : 0 < r := by linarith
  have powEq : r^(-0.01:ℝ)*r = r^(0.99:ℝ) := by
    calc r^(-0.01:ℝ)*r = r^(-0.01:ℝ)*r^(1:ℝ) := by rw [Real.rpow_one]
      _ = r^(0.99:ℝ) := by rw [← Real.rpow_add rp]; norm_num
  change 1-r^(-0.01:ℝ) ≤ X h.1 / r ∧ X h.1 / r ≤ 1+r^(-0.01:ℝ)
  rw [le_div_iff₀ rp,div_le_iff₀ rp,sub_mul,add_mul,one_mul,powEq]
  constructor <;> linarith [err.1,err.2]

#print axioms green_annulus_start_window
end ORRW.Theorem11.Coupling
