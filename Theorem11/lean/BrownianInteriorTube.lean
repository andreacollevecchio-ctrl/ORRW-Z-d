import BrownianConfinedHit
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}

/-- Both ends of the chord are in the same closed ball. -/
theorem lineTo_in_ball {s : ℕ} (hs : 1 ≤ s) {x y c : Cell d} {M : ℝ}
    (hx : dist x c ≤ M) (hy : dist y c ≤ M) (i : ℕ) :
    dist (y + lineTo s (y-x) i) c ≤ M := by
  let a := min (i:ℝ) ((s:ℝ)^2) / (s:ℝ)^2
  have ha : 0 ≤ a ∧ a ≤ 1 := lineTo_coeff s hs i
  have e : y + lineTo s (y-x) i - c = (1-a) • (y-c) + a • (x-c) := by
    change y + -(a • (y-x)) - c = _
    rw [sub_smul,one_smul,smul_sub,smul_sub,smul_sub]
    abel
  rw [dist_eq_norm,e]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg ha.1,
    abs_of_nonneg (sub_nonneg.mpr ha.2)]
  rw [dist_eq_norm] at hx hy
  linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha.2),mul_le_mul_of_nonneg_left hx ha.1]

/-- A uniform constant for short final pieces, with the distance to the desired
endpoint at most one standard diffusive scale. -/
def InteriorLast (d : ℕ) (K : ℝ) : Prop :=
  ∀ {Ξ : Type} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (n : ℕ), 2 ≤ n → ∀ ρ : ℝ, 0 < ρ → ρ ≤ Real.sqrt n →
    ∀ x : Cell d, ‖x‖ ≤ Real.sqrt n →
      (gaussianEndpointConstant d 1 / 2) * (ρ / Real.sqrt n)^d ≤
        B.law.real {b | ‖B.path n b - x‖ ≤ ρ ∧
          ∀ j ≤ n, ‖B.path j b‖ ≤ K * Real.sqrt n}

theorem interiorLast_exists (hd : 1 ≤ d) : ∃ K : ℝ, 0 < K ∧ InteriorLast d K := by
  obtain ⟨K,hK,H⟩ := killed_endpoint_lower.{0} hd 1
  refine ⟨K,hK,?_⟩
  intro Ξ _ B u hu ρ hr hs x hx
  exact H B u hu ρ hr hs x (by simpa using hx)

variable {Ξ : Type} [MeasurableSpace Ξ]

set_option maxHeartbeats 1400000 in
/-- Follow the chord on the first part, then use a shorter confined Gaussian
piece. The two radii in the slack hypothesis bound the two displacements. -/
theorem interior_endpoint_lower (hd : 1 ≤ d) {K : ℝ} (hk : 0 < K) (last : InteriorLast d K)
    (B : OccupationBrownian d Ξ) {x y c : Cell d} {M D t ξ : ℝ} (hξ : 0 < ξ)
    (hx : dist x c ≤ M) (hy : dist y c ≤ M) {s u : ℕ} (hs : tubeR0 d t ξ ≤ s)
    (hlen : ‖y-x‖ ≤ t*s) (hu : 2 ≤ u)
    (hsmall : ξ*s/8 ≤ Real.sqrt u) (slack : M + ξ*s/8 + K * Real.sqrt u ≤ D)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ Real.sqrt u) :
    (gaussianEndpointConstant d 1/2) * (ρ / Real.sqrt u)^d * tubeP d t ξ ≤
      B.law.real {b | ‖B.path ((s^2+u : ℕ):ℝ) b - (x-y)‖ ≤ ρ ∧
        b ∈ stayInside B y (Metric.closedBall c D) (s^2+u)} := by
  haveI := B.probability
  let k := s^2
  let δ := ξ*s/8
  let Z := fun b (i : Fin (k+1)) => B.path (i.val:ℝ) b
  let W := fun b (i : Fin (u+1)) => B.path ((k+i.val:ℕ):ℝ) b - B.path (k:ℝ) b
  let G : Set (Fin (k+1) → Cell d) := {z | ∀ i, ‖z i - lineTo s (y-x) i.val‖ ≤ δ}
  let H : Set ((Fin (k+1) → Cell d) × (Fin (u+1) → Cell d)) :=
    {p | ‖p.2 (Fin.last u) - (x-y-p.1 (Fin.last k))‖ ≤ ρ ∧ ∀ i, ‖p.2 i‖ ≤ K*Real.sqrt u}
  have mz : Measurable Z := measurable_pi_lambda _ fun _ => B.measurablePath _
  have mw : Measurable W := measurable_pi_lambda _ fun _ =>
    (B.measurablePath _).sub (B.measurablePath _)
  have mg : MeasurableSet G := by
    unfold G
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((measurable_pi_apply i).sub measurable_const).norm measurable_const
  have mh : MeasurableSet H := by
    unfold H
    simp only [Set.setOf_and, Set.setOf_forall]
    refine MeasurableSet.inter (measurableSet_le ?_ measurable_const) ?_
    · exact (((measurable_pi_apply (Fin.last u)).comp measurable_snd).sub
        (measurable_const.sub ((measurable_pi_apply (Fin.last k)).comp measurable_fst))).norm
    · exact MeasurableSet.iInter fun i => measurableSet_le
        ((measurable_pi_apply i).comp measurable_snd).norm measurable_const
  have s1 := (tubeR0_ge_one d t hξ).trans hs
  have land : lineTo s (y-x) k = x-y := by
    have e := add_lineTo_eq_zero s s1 (y-x) (le_refl k)
    exact (eq_neg_of_add_eq_zero_right e).trans (neg_sub y x)
  have start : tubeP d t ξ ≤ B.law.real (Z ⁻¹' G) := by
    refine (tubeMass_uniform hd hξ B hs (y-x) hlen).trans (measureReal_mono ?_)
    intro b hb i
    exact hb i.val (by unfold k at i; omega)
  have cp := gaussianEndpointConstant_pos hd 1
  let p := (gaussianEndpointConstant d 1/2) * (ρ / Real.sqrt u)^d
  have hp : 0 ≤ p := by unfold p; positivity
  have prob : ∀ z ∈ G, p ≤ B.law.real {b | (z,W b) ∈ H} := by
    intro z hz
    haveI := (shiftBM B k).probability
    have small : ‖z (Fin.last k) - lineTo s (y-x) k‖ ≤ δ := hz (Fin.last k)
    rw [land,norm_sub_rev] at small
    refine (last (shiftBM B k) u hu ρ hr hr' (x-y-z (Fin.last k))
      (small.trans hsmall)).trans (measureReal_mono ?_)
    rintro b ⟨endpt,stay⟩
    rw [shiftBM_path] at endpt
    refine ⟨endpt,fun i => ?_⟩
    have valid := stay i.val (by omega)
    rwa [shiftBM_path] at valid
  have joint := markov_step B.law Z W mz mw (indep_past_block B k u) G H mg mh p hp prob
  refine (mul_le_mul_of_nonneg_left start hp).trans (joint.trans (measureReal_mono ?_))
  rintro b ⟨pre,endpt,stay⟩
  have ins (i : ℕ) (hi : i ≤ k) : dist (y+B.path i b) c ≤ M + δ := by
    have close : ‖B.path i b - lineTo s (y-x) i‖ ≤ δ := pre ⟨i,by omega⟩
    apply (dist_triangle _ (y+lineTo s (y-x) i) _).trans
    rw [dist_add_left,dist_eq_norm (B.path i b)]
    exact (add_le_add close (lineTo_in_ball s1 hx hy i)).trans (add_comm _ _).le
  constructor
  · change ‖B.path ((k+u:ℕ):ℝ) b - B.path k b - (x-y-B.path k b)‖ ≤ ρ at endpt
    rwa [sub_sub_sub_cancel_right] at endpt
  · intro i hi
    apply Metric.mem_closedBall.mpr
    by_cases early : i ≤ k
    · exact (ins i early).trans ((le_add_of_nonneg_right
        (mul_nonneg hk.le (Real.sqrt_nonneg _))).trans slack)
    · have e : k+(i-k)=i := by omega
      have late : ‖B.path ((k+(i-k):ℕ):ℝ) b - B.path k b‖ ≤ K*Real.sqrt u :=
        stay ⟨i-k,by change i ≤ k+u at hi; omega⟩
      rw [e] at late
      apply (dist_triangle _ (y+B.path k b) _).trans
      rw [dist_add_left,dist_eq_norm (B.path i b)]
      exact (add_le_add late (ins k le_rfl)).trans ((add_comm _ _).le.trans slack)
end ORRW.Theorem11.Coupling
