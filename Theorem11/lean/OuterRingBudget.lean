import OuterHoleCount

open Filter
open scoped Classical
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
namespace OuterEntrance

/-- Explicit coefficients multiplying log R. Q bounds the ratio R/s. -/
noncomputable def fineCost (K H D C B ξ : ℝ) :=
  K + 40000*H + (1+40000*D^2)*C + B/ξ^2

noncomputable def coarseCost (K H C B Q : ℝ) :=
  K + 40000*(C+H+B)*Q^2

theorem fineCost_bound {r R ξ : ℝ} (rp : 0 < r) (Rp : 0 < R) (xp : 0 < ξ)
    (K H D C B v M : ℝ) (hM : M ≤ H*r^2*v) :
    K*v + M/(r/200)^2 + (1+(D*r)^2/(r/200)^2)*(C*v) + (B*R^2*v)/(ξ*R)^2 ≤
      fineCost K H D C B ξ * v := by
  apply (add_le_add_right (add_le_add_right
    (add_le_add_left (div_le_div_of_nonneg_right hM (sq_nonneg (r/200))) (K*v)) _) _).trans
  exact le_of_eq (by unfold fineCost; field_simp; ring)

theorem coarseCost_bound {r s R : ℝ} (rp : 0 ≤ r) (rs : r ≤ s) (sp : 0 < s)
    (K H C B Q v M : ℝ) (hM : M ≤ H*r^2*v)
    (hH : 0 ≤ H) (hv : 0 ≤ v) (hQ : 1 ≤ Q) (fit : R ≤ Q*s) (Rp : 0 ≤ R)
    (hC : 0 ≤ C) (hB : 0 ≤ B) :
    K*v + (C*R^2*v + M + B*R^2*v)/(s/200)^2 ≤ coarseCost K H C B Q * v := by
  have h₁ : M ≤ H*(Q*s)^2*v := by
    exact hM.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp (rs.trans
        (show s ≤ Q*s from by nlinarith)) 2) hH) hv)
  have h₂ (A : ℝ) (nn : 0 ≤ A) : A*R^2*v ≤ A*(Q*s)^2*v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Rp fit 2) nn) hv
  have sum := add_le_add (add_le_add (h₂ C hC) h₁) (h₂ B hB)
  apply (add_le_add_left (div_le_div_of_nonneg_right sum (sq_nonneg (s/200))) (K*v)).trans
  exact le_of_eq (by unfold coarseCost; field_simp; ring)

theorem transfer_log {d R r m : ℕ} (rp : 0 < (r:ℝ))
    (Rp : 0 < (R:ℝ)) (lower : (rScale d R)^2 ≤ r^2) (low : r^2 ≤ m)
    {cost Bp : ℝ} (hBp : 0 ≤ Bp) (budget : cost ≤ Bp*(2*eta d)) (lg : 0 ≤ Real.log R) :
    cost * Real.log R ≤ Bp * Real.log m := by
  have rb : rScale d R ≤ r := by nlinarith
  have lo : (R:ℝ)^eta d ≤ r := (Nat.le_ceil _).trans (by exact_mod_cast rb)
  have h := Real.log_le_log (Real.rpow_pos_of_pos Rp _) lo
  rw [Real.log_rpow Rp] at h
  have hm := Real.log_le_log (pow_pos rp 2) (show (r:ℝ)^2 ≤ m by exact_mod_cast low)
  rw [Real.log_pow] at hm
  norm_num at hm
  apply (mul_le_mul_of_nonneg_right budget lg).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hBp

end OuterEntrance
end ORRW.Theorem11.Coupling
