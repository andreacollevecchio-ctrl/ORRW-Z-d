import OuterRingComparison

open Filter
open scoped Classical
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.Theorem11.Occupation ORRW.ParentWindowTiling
namespace OuterEntrance
variable {d : ℕ}

/-- The fine radius is small compared with any fixed positive fraction of R. -/
theorem ring_radius_eventually (hd : 1 ≤ d) (A x : ℝ) (ha : 0 ≤ A) (hx : 0 < x) :
    ∀ᶠ R : ℕ in atTop, A * (rScale d R:ℝ) ≤ x * R := by
  have p : 0 < 1 - eta d := by linarith [eta_le hd]
  have lim := (tendsto_rpow_atTop p).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_ge_atTop (A*2/x), eventually_ge_atTop 1] with R h one
  have hr : (1:ℝ) ≤ R := by exact_mod_cast one
  have hp : (0:ℝ) < R := by linarith
  have g : A*2 ≤ x*(R:ℝ)^(1-eta d) := by
    rw [mul_comm x]
    exact (div_le_iff₀ hx).mp h
  calc
    _ ≤ A * (2 * (R:ℝ)^eta d) := mul_le_mul_of_nonneg_left (rScale_le hd hr) ha
    _ ≤ x * (R:ℝ)^(1-eta d) * (R:ℝ)^eta d := by
      rw [← mul_assoc A]
      exact mul_le_mul_of_nonneg_right g (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hp]; simp

theorem ring_window_eventually (hd : 1 ≤ d) (J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ R : ℕ in atTop, let r := rScale d R
      (1+J)*(hScale r:ℝ) ≤ (r:ℝ)/400 := by
  have large : Tendsto (fun R : ℕ => (rScale d R : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun R : ℕ => Nat.le_ceil ((R:ℝ)^eta d))
    exact (tendsto_rpow_atTop (eta_pos hd)).comp tendsto_natCast_atTop_atTop
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.96)).comp large
  filter_upwards [large.eventually_ge_atTop 1,grow.eventually_ge_atTop (800*(1+J))]
    with R one big
  let r : ℝ := rScale d R
  change 1 ≤ r at one
  change 800*(1+J) ≤ r^(0.96:ℝ) at big
  have rp := zero_lt_one.trans_le one
  have h := mul_le_mul_of_nonneg_right big (Real.rpow_nonneg rp.le (0.04:ℝ))
  rw [← Real.rpow_add rp] at h
  norm_num at h
  change (1+J)*(hScale r:ℝ) ≤ r/400
  apply (mul_le_mul_of_nonneg_left (ceil_rpow_le one (by norm_num : (0:ℝ) ≤ 0.04))
    (by linarith : 0 ≤ 1+J)).trans
  linarith only [h]

/-- A fixed parameter range shared by a catalogue of annuli and centre lists.
The bare geometric premises contain no observations or events. -/
structure RingRange (F : FineData d) (Jstar Q K L D B C x : ℝ) : Prop where
  fine : F.sc.r = rScale d F.sc.R
  upper : F.coarse ≤ F.sc.R
  scale : (F.sc.R:ℝ) ≤ Q*F.coarse
  card : (F.centres.card:ℝ) ≤ Jstar
  centres : ∀ u ∈ F.centres, ‖u‖ ≤ (F.sc.t-2*F.sc.ξ)*F.sc.R
  gap : x ≤ F.sc.ξ
  shell : F.sc.ξ ≤ 4*F.δ
  outer : F.sc.t+F.sc.ξ ≤ 3
  k : 0 ≤ F.K ∧ F.K ≤ K
  l : 0 ≤ F.sc.L ∧ F.sc.L ≤ L
  smooth : 0 < F.sc.D ∧ F.sc.D ≤ D
  band : 0 ≤ F.bandConstant ∧ F.bandConstant ≤ B
  count : 0 ≤ F.sc.Clog ∧ F.sc.Clog ≤ C

theorem uniform_ring_cost (hd : 1 ≤ d) (Jstar Q K L D B C x : ℝ)
    (hj : 0 ≤ Jstar) (hx : 0 < x) :
    ∃ Bp : ℝ, 0 ≤ Bp ∧ ∀ F : FineData d, RingRange F Jstar Q K L D B C x →
      fineCost F.K (ringCoefficient F Jstar) F.sc.D F.sc.Clog F.bandConstant F.sc.ξ ≤ Bp*(2*eta d) ∧
      coarseCost F.K (ringCoefficient F Jstar) F.sc.Clog F.bandConstant Q ≤ Bp*(2*eta d) := by
  let H := Jstar*(1+1600*L)^d*(4*K+1)
  let a := fineCost K H D C B x
  let b := coarseCost K H C B Q
  have he := eta_pos hd
  refine ⟨max 0 (max a b)/(2*eta d), by positivity, ?_⟩
  intro F h
  rw [div_mul_cancel₀ _ (by positivity : 2*eta d ≠ 0)]
  have hH : ringCoefficient F Jstar ≤ H := by
    unfold ringCoefficient H
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith [h.l.1]) (by linarith [h.l.2]) d) hj)
      (by linarith [h.k.2]) (by linarith [h.k.1])
      (mul_nonneg hj (pow_nonneg (by linarith [h.l.1,h.l.2]) _))
  constructor
  · apply le_trans _ ((le_max_left a b).trans (le_max_right ..))
    unfold a fineCost
    refine add_le_add (add_le_add (add_le_add h.k.2 (mul_le_mul_of_nonneg_left hH (by norm_num)))
      (mul_le_mul ?_ h.count.2 h.count.1 (by positivity))) ?_
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.smooth.1.le
        h.smooth.2 2) (by norm_num : (0:ℝ) ≤ 40000))
    · exact (div_le_div_of_nonneg_right h.band.2 (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (h.band.1.trans h.band.2) (by positivity)
          (pow_le_pow_left₀ hx.le h.gap 2))
  · apply le_trans _ ((le_max_right a b).trans (le_max_right ..))
    unfold b coarseCost
    exact add_le_add h.k.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add h.count.2 hH) h.band.2) (by norm_num)) (sq_nonneg _))

end OuterEntrance
end ORRW.Theorem11.Coupling
