import CompactJumpLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology
namespace ORRW.JumpClockTimeChange

private theorem eval_product {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (n : ℕ) :
    MeasurePreserving (fun w : ∀ j, Ω j => w n) (Measure.infinitePi P) (P n) := by
  refine ⟨measurable_pi_apply n,Measure.ext fun s ms => ?_⟩
  rw [Measure.map_apply (measurable_pi_apply n) ms]
  let boxes : ∀ j, Set (Ω j) := fun j => if h : n=j then h ▸ s else univ
  have eq : (fun w : ∀ j, Ω j => w n) ⁻¹' s = Set.pi (↑({n} : Finset ℕ)) boxes := by
    ext w;simp [Set.mem_pi,boxes]
  rw [eq,Measure.infinitePi_pi P (fun j hj => by
    have : j=n := Finset.mem_singleton.mp hj
    subst j;simpa [boxes] using ms)]
  simp [boxes]

/-- Passage to weak convergence when the coupling probability space and
coupling measure both vary with the horizon, as in coupledBrownianPath. -/
theorem tendsto_of_varying_path_couplings {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (B Y : ∀ n, Ω n → S) (bm : ∀ n, Measurable (B n)) (ym : ∀ n, Measurable (Y n))
    (μ : ProbabilityMeasure S) (conv : Tendsto (fun n => lawOf (P n) (bm n)) atTop (𝓝 μ))
    (close : ∀ δ : ℝ, 0<δ → Tendsto (fun n => P n {ω | δ≤dist (B n ω) (Y n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n => lawOf (P n) (ym n)) atTop (𝓝 μ) := by
  let Q := Measure.infinitePi P
  have mp := eval_product P
  have eq (X : ∀ n, Ω n → S) (meas : ∀ n, Measurable (X n)) (n : ℕ) :
      lawOf Q ((meas n).comp (mp n).measurable) = lawOf (P n) (meas n) := by
    apply Subtype.ext
    change Q.map (X n ∘ (fun w : ∀ j, Ω j => w n)) = (P n).map (X n)
    rw [← Measure.map_map (meas n) (mp n).measurable,(mp n).map_eq]
  apply (converging_together Q (fun n w => B n (w n)) (fun n w => Y n (w n))
    (fun n => (bm n).comp (mp n).measurable) (fun n => (ym n).comp (mp n).measurable) μ
    (conv.congr (fun n => (eq B bm n).symm)) ?_).congr (eq Y ym)
  intro δ pos
  apply (close δ pos).congr
  intro n
  exact ((mp n).measure_preimage (measurableSet_le measurable_const ((bm n).dist (ym n))).nullMeasurableSet).symm

/-- Vanishing path error and failure probability transfer a varying-space path limit. -/
theorem weak_limit_of_scaled_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (B Y : ∀ n, Ω n → S) (bm : ∀ n, Measurable (B n)) (ym : ∀ n, Measurable (Y n))
    (μ : ProbabilityMeasure S) (conv : Tendsto (fun n => lawOf (P n) (bm n)) atTop (𝓝 μ))
    (err mass : ℕ → ℝ) (small : Tendsto err atTop (𝓝 0)) (rare : Tendsto mass atTop (𝓝 0))
    (tail : ∀ᶠ n in atTop, (P n).real {ω | err n < dist (B n ω) (Y n ω)} ≤ mass n) :
    Tendsto (fun n => lawOf (P n) (ym n)) atTop (𝓝 μ) := by
  apply tendsto_of_varying_path_couplings P B Y bm ym μ conv
  intro δ pos
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => ENNReal.ofReal (mass n)) atTop (𝓝 0) by
      simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp rare)
    (Eventually.of_forall fun _ => zero_le _)
  filter_upwards [tail,small.eventually (gt_mem_nhds pos)] with n bound e
  apply (measure_mono (fun _ (h : δ≤_) => lt_of_lt_of_le e h)).trans
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal bound)

/-- The concrete proposal coupling's m^0.49 error and m^(-15) failure
probability both vanish on every diffusively rescaled positive compact. -/
theorem weak_limit_of_proposal_coupling {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (B Y : ∀ n, Ω n → S) (bm : ∀ n, Measurable (B n)) (ym : ∀ n, Measurable (Y n))
    (μ : ProbabilityMeasure S) (conv : Tendsto (fun n => lawOf (P n) (bm n)) atTop (𝓝 μ))
    (H : ℝ) (pos : 0<H) :
    let m := fun n : ℕ => ⌈(n:ℝ)*H⌉₊
    (∀ᶠ n in atTop, (P n).real {ω | (m n:ℝ)^(0.49:ℝ)/Real.sqrt n < dist (B n ω) (Y n ω)} ≤
      (m n:ℝ)^(-(15:ℝ))) →
    Tendsto (fun n => lawOf (P n) (ym n)) atTop (𝓝 μ) := by
  intro m tail
  apply weak_limit_of_scaled_tail P B Y bm ym μ conv _ _ _ _ tail
  · have rate := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01)).comp tendsto_natCast_atTop_atTop).const_mul ((H+1)^(0.49:ℝ))
    rw [mul_zero] at rate
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rate
      (Eventually.of_forall fun _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.sqrt_nonneg _))
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have n1 : (1:ℝ)≤n := by exact_mod_cast hn
    have np : 0<(n:ℝ) := lt_of_lt_of_le zero_lt_one n1
    have cap : (m n:ℝ) ≤ (H+1)*n := by
      have up := Nat.ceil_lt_add_one (mul_nonneg np.le pos.le)
      dsimp [m]; linarith
    have h := div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) cap (by norm_num : (0:ℝ)≤0.49)) (Real.sqrt_nonneg n)
    refine h.trans_eq ?_
    rw [Real.mul_rpow (by linarith : 0≤H+1) np.le, Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub np]
    norm_num
  · exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<15)).comp
      (tendsto_natCast_atTop_atTop.comp (ORRW.BrownianCovarianceContinuity.ceil_tendsto pos))

#print axioms weak_limit_of_proposal_coupling
#print axioms tendsto_of_varying_path_couplings
#print axioms weak_limit_of_scaled_tail
end ORRW.JumpClockTimeChange
