import BrownianInteriorTube
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
/-- An integer time interval of order R² in the middle of the available horizon.
A short final piece controls the endpoint scale independently of the outer radius. -/
theorem interior_time_window {K η : ℝ} (hk : 0 < K) (hp : 0 < η)
    (he : η ≤ 0.01) (hke : K*η ≤ 0.01) (R : ℕ) (big : 10 ≤ (R:ℝ))
    (enough : 2 ≤ η*R) :
    ∃ (s m : ℕ), (R:ℝ)/2 ≤ s ∧ (s:ℝ) ≤ R ∧ (η*R)^2 ≤ (m:ℝ) ∧
      2*(s^2+2*m) ≤ R^2 ∧
      ∀ u : ℕ, m ≤ u → u ≤ 2*m → 2 ≤ u ∧ η*R ≤ Real.sqrt u ∧ Real.sqrt u ≤ R ∧
        1.4*R + η*s/8 + K*Real.sqrt u ≤ 1.6*R := by
  let s := ⌈(R:ℝ)/2⌉₊
  let m := ⌈(η*R)^2⌉₊
  have low : (R:ℝ)/2 ≤ s := Nat.le_ceil _
  have up : (s:ℝ) ≤ 0.6*R := by
    exact (Nat.ceil_lt_add_one (show 0 ≤ (R:ℝ)/2 by positivity)).le.trans (by linarith)
  have ml : (η*R)^2 ≤ (m:ℝ) := Nat.le_ceil _
  have sq : 4 ≤ (η*R)^2 := by nlinarith only [enough]
  have mu : (m:ℝ) ≤ 2*(η*R)^2 :=
    (Nat.ceil_lt_add_one (sq_nonneg _)).le.trans (by linarith only [sq])
  have small := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg R)
  refine ⟨s,m,low,by linarith,ml,?_,?_⟩
  · have h : 2*((s:ℝ)^2+2*m) ≤ (R:ℝ)^2 := by
      linarith only [mu, pow_le_pow_left₀ (Nat.cast_nonneg _) up 2,
        pow_le_pow_left₀ (by positivity) small 2,sq_nonneg (R:ℝ)]
    exact_mod_cast h
  intro u um micro
  have u0 : (m:ℝ) ≤ u := by exact_mod_cast um
  have u1 : (u:ℝ) ≤ 2*m := by exact_mod_cast micro
  have two : (2:ℝ) ≤ u := by linarith only [sq,ml,u0]
  have lo : η*R ≤ Real.sqrt u := (Real.le_sqrt (by positivity) (by positivity)).mpr (ml.trans u0)
  have hi : Real.sqrt u ≤ 2*(η*R) :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [u1,mu]⟩)
  refine ⟨by exact_mod_cast two,lo,by linarith only [small,hi,big],?_⟩
  linarith only [mul_le_mul_of_nonneg_right hke (Nat.cast_nonneg R),
    mul_le_mul_of_nonneg_left hi hk.le, mul_le_mul_of_nonneg_left up hp.le,small,big]

/-- Uniform endpoint lower bound for the interior ball used by the coarse
case of the escape argument. Confinement holds through the endpoint. -/
theorem coarse_window_endpoints (hd : 1 ≤ d) :
    ∃ η c₀ : ℝ, 0 < η ∧ 0 < c₀ ∧ ∀ᶠ R : ℕ in Filter.atTop,
      ∃ a b : ℕ, (R:ℝ)^2/4 ≤ a ∧ 2*b ≤ R^2 ∧ (η*R)^2 ≤ ((b-a:ℕ):ℝ) ∧
        ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
          (c x y : Cell d), dist x c ≤ 1.4*R → dist y c ≤ 0.7*R →
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ η*R → ∀ n, a ≤ n → n ≤ b →
          c₀*(ρ / R)^d ≤ B.law.real {z | ‖B.path n z - (x-y)‖ ≤ ρ ∧
            z ∈ stayInside B y (Metric.closedBall c (1.6*R)) n} := by
  obtain ⟨K,hk,last⟩ := interiorLast_exists hd
  let η := 0.01/(K+1)
  have hp : 0 < η := by unfold η; positivity
  have eq : η*(K+1) = 0.01 := div_mul_cancel₀ _ (by positivity)
  have hke : K*η ≤ 0.01 := by linarith only [eq,hp]
  have he : η ≤ 0.01 := by linarith only [eq,mul_pos hk hp]
  have cp := gaussianEndpointConstant_pos hd 1
  have tp := tubeP_pos d 6 η
  refine ⟨η, gaussianEndpointConstant d 1/2 * tubeP d 6 η,hp,by positivity,?_⟩
  have lim := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [lim.eventually_ge_atTop 10, lim.eventually_ge_atTop (2/η),
    lim.eventually_ge_atTop (2*tubeR0 d 6 η)] with R big big' far
  obtain ⟨s,m,lo,up,ml,fit,tail⟩ :=
    interior_time_window hk hp he hke R big ((div_le_iff₀ hp).mp big' |>.trans_eq (mul_comm _ _))
  have bigS : tubeR0 d 6 η ≤ s := by
    have : (tubeR0 d 6 η:ℝ) ≤ s := by linarith only [lo,far]
    exact_mod_cast this
  refine ⟨s^2+m,s^2+2*m,?_,fit,?_,?_⟩
  · push_cast
    linarith only [pow_le_pow_left₀ (by positivity) lo 2,Nat.cast_nonneg (α:=ℝ) m]
  · rwa [show s^2+2*m-(s^2+m) = m by omega]
  intro Ξ _ B c x y hx hy ρ hρ small n left right
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right (s^2) m).trans left)
  obtain ⟨two,little,cap,room⟩ := tail u (by omega) (by omega)
  have reach : ‖y-x‖ ≤ 6*s := by
    rw [← dist_eq_norm]
    apply (dist_triangle y c x).trans
    rw [dist_comm c x]
    linarith only [lo,hx,hy,big]
  have enough : η*s/8 ≤ Real.sqrt u := by
    linarith only [mul_le_mul_of_nonneg_left up hp.le,little,mul_pos hp (by linarith : (0:ℝ)<R)]
  have prob := interior_endpoint_lower hd hk last B hp hx (hy.trans (by linarith only [big]))
    bigS reach two enough room hρ (small.trans little)
  refine le_trans ?_ prob
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hρ.le (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0<u))) cap) _)
        (by positivity)) tp.le
end ORRW.Theorem11.Coupling
