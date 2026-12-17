import ExcursionResetCount

open Set
open scoped Classical
namespace ORRW.Theorem11.Coupling
open PathMaximum ORRW.Theorem11.Occupation
namespace OuterEntrance
variable {d : ℕ}

noncomputable def smoothRadius (b : ℝ) (p x : Cell d) :=
  Real.sqrt (b^2 + dist x p ^ 2)

theorem smoothRadius_bounds {b R : ℝ} {p x : Cell d}
    (hb : 1 ≤ b) (upper : b ≤ R) (hp : ‖p‖ ≤ 2*R) (hx : ‖x‖ ≤ 3*R) :
    1 ≤ smoothRadius b p x ∧ dist x p ≤ smoothRadius b p x ∧ smoothRadius b p x ≤ 6*R := by
  have h : dist x p ≤ 5*R := by linarith [dist_le_norm_add_norm x p]
  have nn := dist_nonneg (x:=x) (y:=p)
  unfold smoothRadius
  exact ⟨(Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith),
    (Real.le_sqrt nn (by positivity)).mpr (by nlinarith),
    (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)⟩

/-- A successor crossing an excursion boundary starts far from the pole.
Its reset costs a constant depending only on the fixed annulus margin. -/
theorem log_reset_charge {x y ξ R : ℝ} (hx : 1 ≤ x) (xR : x ≤ 6*R)
    (rp : 0 < R) (xp : 0 < ξ) (far : ξ*R/3 ≤ y) :
    2 ≤ Real.log y - Real.log x + (2 + Real.log (18/ξ)) := by
  have yp : 0 < y := lt_of_lt_of_le (by positivity) far
  have ratio : x / y ≤ 18/ξ := by
    rw [div_le_div_iff₀ yp xp]
    linarith only [mul_le_mul_of_nonneg_right xR xp.le,far]
  have z := Real.log_le_log (div_pos (by linarith : 0 < x) yp) ratio
  rw [Real.log_div (by linarith) yp.ne'] at z
  linarith only [z]

/-- It suffices to supply ordinary increments within excursions. The global
endpoint and reset inequalities are consequences of the entrance geometry. -/
theorem radial_account {Ω : Type*} (reg : Set (Cell d)) (rad : ℝ)
    (Y : Ω → ℕ → Cell d) (T : Ω → ℕ) (w : Ω) (p : Cell d)
    (b R ξ : ℝ) (one : 1 ≤ b) (bR : b ≤ R) (logR : 1 ≤ Real.log R)
    (xp : 0 < ξ) (pole : ‖p‖ ≤ 2*R)
    (far : ∀ s, returnsAt reg rad Y T w s → ξ*R/3 ≤ dist (Y w s) p)
    (start : ℕ → ℕ) (score : ℕ → ℝ) (n : ℕ)
    (inc : ∀ j < n, start j < start (j+1))
    (inside : ∀ j ≤ n, ‖Y w (start j)‖ ≤ 3*R)
    (size : ∀ j, |score j| ≤ 2)
    (ordinary : ∀ j < n, ¬ returnsAt reg rad Y T w (start (j+1)) →
      score j ≤ Real.log (smoothRadius b p (Y w (start (j+1)))) -
        Real.log (smoothRadius b p (Y w (start j)))) :
    let φ := fun j => Real.log (smoothRadius b p (Y w (start j)))
    let cut := fun j => returnsAt reg rad Y T w (start (j+1))
    φ n - φ 0 ≤ 6*Real.log R ∧
      (∀ j < n, score j ≤ φ (j+1) - φ j + if cut j then 2+Real.log (18/ξ) else 0) ∧
      ((Finset.range n).filter cut).card ≤ excCount reg rad Y T w + 1 := by
  intro φ cut
  have rp : 0 < R := by linarith
  have aux j hj := smoothRadius_bounds one bR pole (inside j hj)
  refine ⟨?_,?_,(returns_card reg rad Y T w start n inc).trans (by omega)⟩
  · have low : 0 ≤ φ 0 := Real.log_nonneg (aux 0 (Nat.zero_le n)).1
    have high := Real.log_le_log (zero_lt_one.trans_le (aux n le_rfl).1) (aux n le_rfl).2.2
    rw [Real.log_mul (by norm_num) rp.ne'] at high
    dsimp [φ] at low ⊢
    linarith only [low,high,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6),logR]
  · intro j hj
    by_cases h : cut j
    · rw [if_pos h]
      exact (le_trans (le_abs_self _) (size j)).trans (log_reset_charge (aux j hj.le).1
        (aux j hj.le).2.2 rp xp ((far _ h).trans (aux (j+1) hj).2.1))
    · rw [if_neg h,add_zero]
      exact ordinary j hj h

end OuterEntrance
end ORRW.Theorem11.Coupling
