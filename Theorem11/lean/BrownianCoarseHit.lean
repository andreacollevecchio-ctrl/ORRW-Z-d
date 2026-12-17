import BrownianCoarseWindow
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter Finset

/-- Convert the occupation ratio to the dimension-dependent hit exponent. -/
theorem coarse_ratio (hd : 4 ≤ d) {k R ρ p η c₀ : ℝ} (hk : 1 ≤ k) (hR : 0 < R)
    (hρ : 1 ≤ ρ) (hp : 0 ≤ p)
    (h : (η*R)^2 * (k * (c₀ * (ρ/R)^d)) ≤
      (2 + (1 + Real.exp (1/2)) * k ^ (2/(d:ℝ)) * (ρ^2/0.9)) * p) :
    (η^2*c₀ / (2+(1+Real.exp (1/2))/0.9)) *
      k^(1-2/(d:ℝ)) * (ρ/R)^(d-2) ≤ p := by
  let D := 2+(1+Real.exp (1/2))/0.9
  have kp := zero_lt_one.trans_le hk
  have rp := zero_lt_one.trans_le hρ
  have dp : 0 < D := by unfold D; positivity
  have large : 1 ≤ k^(2/(d:ℝ)) * ρ^2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hk (by positivity)) (one_le_pow₀ hρ)
  have top : 2 + (1+Real.exp (1/2))*k^(2/(d:ℝ))*(ρ^2/0.9) ≤ D * k^(2/(d:ℝ)) * ρ^2 := by
    unfold D
    calc
      _ ≤ 2 * (k^(2/(d:ℝ)) * ρ^2) + (1+Real.exp (1/2))*k^(2/(d:ℝ))*(ρ^2/0.9) :=
        add_le_add (by linarith only [large]) le_rfl
      _ = _ := by ring
  refine le_of_mul_le_mul_left ?_ (show 0 < D * k^(2/(d:ℝ)) * ρ^2 by positivity)
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_right top hp))
  have power : (ρ/R)^d = (ρ/R)^(d-2)*(ρ/R)^2 := by
    rw [← pow_add,Nat.sub_add_cancel (show 2 ≤ d by omega)]
  change D * k^(2/(d:ℝ)) * ρ^2 * (η^2*c₀ / D * k^(1-2/(d:ℝ)) * (ρ/R)^(d-2)) = _
  rw [power,Real.rpow_sub kp,Real.rpow_one]
  have kn := Real.rpow_pos_of_pos kp (2/(d:ℝ))
  field_simp
  ring

/-- A confined hit of the target set from any prescribed interior start.
The occupied balls are disjoint, but the target itself can be any measurable
superset. Both constants are fixed before the scale and the comparison law. -/
theorem coarse_hit_inside (hd : 4 ≤ d) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ᶠ R : ℕ in atTop,
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ) (c y : Cell d),
        dist y c ≤ 0.7*R → ∀ (A : Set (Cell d)), MeasurableSet A →
        ∀ E : Finset (Cell d), E.Nonempty → (∀ x ∈ E, dist x c ≤ 1.4*R) →
        ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ η*R →
        (∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 2*ρ < dist x x') →
        (∀ x ∈ E, Metric.closedBall x ρ ⊆ A) →
          C * (E.card:ℝ)^(1-2/(d:ℝ)) * (ρ/R)^(d-2) ≤
            B.law.real (hitInside B y A (Metric.closedBall c (1.6*R)) (R^2/2)) := by
  obtain ⟨η,c₀,hη,hc,eventual⟩ := coarse_window_endpoints (d:=d) (by omega)
  refine ⟨η,η^2*c₀ / (2+(1+Real.exp (1/2))/0.9),hη,by positivity,?_⟩
  filter_upwards [eventual,eventually_ge_atTop 1] with R stage hr
  obtain ⟨a,b,_,le,width,endpoints⟩ := stage
  intro Ξ _ B c y hy A hA E ne he ρ hρ small sep sub
  haveI := B.probability
  let D := Metric.closedBall c (1.6*R)
  let N := R^2/2
  have hD : MeasurableSet D := measurableSet_closedBall
  have rp : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hp := zero_lt_one.trans_le hρ
  have kp : 1 ≤ (E.card:ℝ) := by exact_mod_cast (card_pos.mpr ne : 1 ≤ E.card)
  let p := c₀*(ρ/R)^d
  have hper (n : ℕ) (l : a ≤ n) (u : n ≤ b) :
      (E.card:ℝ)*p ≤ B.law.real (nearSet B y E ρ n ∩ stayInside B y D n) := by
    have eq := nearSet_eq_sum B y E sep n (fun z => z ∈ stayInside B y D n)
      (stayInside_measurable B y hD n)
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact (Finset.sum_le_sum (s := E) (fun x hx =>
      endpoints Ξ B c x y (he x hx) hy ρ hp small n l u)).trans eq.symm.le
  have subtime : Ico a b ⊆ range (N+1) := by
    intro i hi
    rw [mem_Ico] at hi
    rw [mem_range]
    unfold N
    omega
  have occ : (η*R)^2 * ((E.card:ℝ)*p) ≤
      ∑ n ∈ range (N+1), B.law.real (nearSet B y E ρ n ∩ stayInside B y D n) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg subtime (fun _ _ _ => measureReal_nonneg))
    have hwidth : (η*R)^2 ≤ ((Ico a b).card:ℝ) := by rwa [Nat.card_Ico]
    refine (mul_le_mul_of_nonneg_right hwidth (by unfold p; positivity : 0 ≤ (E.card:ℝ)*p)).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact sum_le_sum fun n hn => hper n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2.le
  exact coarse_ratio hd kp rp hρ measureReal_nonneg
    (occ.trans ((first_hit_inside_mass B y hA hD E hp sub N).trans
      (mul_le_mul_of_nonneg_right (gb_sum_le hd kp hp N) measureReal_nonneg)))
end ORRW.Theorem11.Coupling
