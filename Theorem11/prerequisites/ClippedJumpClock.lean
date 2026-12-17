import JumpClockTimeChange
import JumpClockLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Concrete polygonal paths and the finite-horizon inverse clock for the jump-chain limit. -/
open Filter Topology MeasureTheory Set
open ORRW.JumpClockTimeChange ORRW.Theorem11.JumpClock

namespace ORRW.ClippedJumpClock

abbrev Interval (H : ℝ) := Icc (0 : ℝ) H

noncomputable def gridSize (H : ℝ) (n : ℕ) := ⌊(n : ℝ) * H⌋₊ + 2

theorem grid_covers {H : ℝ} (n : ℕ) (t : Interval H) :
    ⌊(n : ℝ) * t⌋₊ + 1 < gridSize H n := by
  have h := Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n))
  unfold gridSize
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Space-scaled polygon on the deterministic mesh of the requested horizon. -/
noncomputable def polygon (H c : ℝ) (n : ℕ) (S : ℕ → E) : C(Interval H, E) where
  toFun t := c • interp (gridSize H n) S (n * (t : ℝ))
  continuous_toFun := continuous_const.smul ((continuous_interp _ _).comp
    (continuous_const.mul continuous_subtype_val))

theorem continuous_polygon (H c : ℝ) (n : ℕ) : Continuous (polygon (E := E) H c n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℕ → E) × Interval H =>
    c • ∑ k ∈ Finset.range (gridSize H n), hat (n * (p.2 : ℝ) - k) • p.1 k)
  apply continuous_const.smul
  apply continuous_finset_sum
  intro k _
  exact (continuous_hat.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
    continuous_const)).smul ((continuous_apply k).comp continuous_fst)

noncomputable def rawClock (T : ℝ) (n : ℕ) (τ : ℕ → ℕ) : C(Interval T, ℝ) :=
  polygon T (n : ℝ)⁻¹ n (fun k => (τ k : ℝ))

theorem raw_eq (T : ℝ) (n : ℕ) (τ : ℕ → ℕ) (t : Interval T) :
    rawClock T n τ t = interp (gridSize T n) (fun k => (τ k : ℝ)) (n * (t : ℝ)) / n := by
  simp [rawClock, polygon, div_eq_inv_mul]

theorem raw_nonneg (T : ℝ) (n : ℕ) (τ : ℕ → ℕ) (t : Interval T) :
    0 ≤ rawClock T n τ t := by
  rw [raw_eq]
  apply div_nonneg _ (Nat.cast_nonneg n)
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

noncomputable def clip {H : ℝ} (hH : 0 ≤ H) : C(ℝ, Interval H) where
  toFun s := ⟨max 0 (min s H), le_max_left _ _, max_le hH (min_le_right _ _)⟩
  continuous_toFun := (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

noncomputable def clippedClock (T H : ℝ) (hH : 0 ≤ H) (n : ℕ) (τ : ℕ → ℕ) :
    C(Interval T, Interval H) := (clip hH).comp (rawClock T n τ)

noncomputable def linearClock (T θ : ℝ) : C(Interval T, ℝ) :=
  ⟨fun t => (t : ℝ) / θ, continuous_subtype_val.div_const θ⟩

theorem raw_uniform {C : ℕ → ℝ} {θ T : ℝ} (hC : ClockPath C θ) (hT : 0 ≤ T) :
    Tendsto (fun n => dist (rawClock T n (invClock C)) (linearClock T θ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := hC.uniform (T+1) (ε/2) (by linarith) (half_pos hε)
  have hs : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * θ)) atTop (𝓝 0) := by
    simpa [div_mul_eq_div_div] using tendsto_one_div_atTop_nhds_zero_nat.div_const θ
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1,
    hs.eventually (gt_mem_nhds (half_pos hε))] with n hn hn1 hnε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ ε/2 + 1/((n : ℝ)*θ) by
    have := hC.pos
    positivity)).2 fun t => ?_) (by linarith : ε/2 + 1/((n : ℝ)*θ) < ε)
  rw [Real.dist_eq, raw_eq]
  exact interp_clock_close _ _ _ _ hC.pos _ _ hn1 (hN n hn) t.2 (grid_covers n t)

/-- The strict horizon margin forces eventual agreement on the entire interval. -/
theorem eventually_unclipped {C : ℕ → ℝ} {θ T H : ℝ} (hC : ClockPath C θ)
    (hT : 0 ≤ T) (hTH : T / θ < H) :
    ∀ᶠ n in atTop, ∀ t : Interval T, rawClock T n (invClock C) t ≤ H := by
  filter_upwards [(raw_uniform hC hT).eventually (gt_mem_nhds (sub_pos.mpr hTH))] with n hn t
  have h := (ContinuousMap.dist_le (dist_nonneg (x := rawClock T n (invClock C))
    (y := linearClock T θ))).1 le_rfl t
  rw [Real.dist_eq] at h
  have h' := le_trans (le_abs_self _) h
  change rawClock T n (invClock C) t - (t : ℝ)/θ ≤ _ at h'
  have ht := div_le_div_of_nonneg_right t.2.2 hC.pos.le
  linarith

theorem clipped_uniform {C : ℕ → ℝ} {θ T H : ℝ} (hC : ClockPath C θ)
    (hT : 0 ≤ T) (hTH : T / θ < H) :
    Tendsto (fun n => dist (clippedClock T H ((div_nonneg hT hC.pos.le).trans hTH.le) n
      (invClock C)) (clockLimit T H θ hC.pos hT hTH.le)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (raw_uniform hC hT)
  filter_upwards [eventually_unclipped hC hT hTH] with n hn
  apply (ContinuousMap.dist_le dist_nonneg).2
  intro t
  change dist (max 0 (min (rawClock T n (invClock C) t) H)) ((t : ℝ)/θ) ≤ _
  rw [min_eq_left (hn t), max_eq_right (raw_nonneg _ _ _ _)]
  exact (ContinuousMap.dist_le dist_nonneg).1
    (le_refl (dist (rawClock T n (invClock C)) (linearClock T θ))) t

/-- Enlarging the proposal mesh leaves its polygon unchanged up to its fixed horizon.
This permits a pathwise comparison even when the discrete inverse times are unbounded. -/
theorem comparison_on_no_clip {T H : ℝ} (hH : 0 ≤ H) {n : ℕ} (hn : 1 ≤ n)
    (S : ℕ → E) (τ : ℕ → ℕ) (hτ : Monotone τ)
    (hhold : ∀ m k, τ m ≤ k → k < τ (m+1) → S k = S (τ m))
    (J c : ℝ) (hc : 0 ≤ c) (hJ : ∀ m, ‖S (τ (m+1)) - S (τ m)‖ ≤ J)
    (hgood : ∀ t : Interval T, rawClock T n τ t ≤ H) :
    dist (polygon T c n (S ∘ τ))
      (pathComp T H (clippedClock T H hH n τ, polygon H c n S)) ≤ c * J := by
  rw [dist_comm]
  let M := gridSize T n
  let N := max (gridSize H n) (τ M + 2)
  apply comp_dist_le T H S τ hτ hhold J c hc hJ n M N hn (le_max_right _ _) (grid_covers n)
  · intro s
    change c • interp (gridSize H n) S _ = c • interp N S _
    have hs := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) s.2.1
    rw [interp_eval _ _ hs (grid_covers n s),
      interp_eval _ _ hs (lt_of_lt_of_le (grid_covers n s) (le_max_left _ _))]
  · intro t
    rfl
  · intro t
    change max 0 (min (rawClock T n τ t) H) = _
    rw [min_eq_left (hgood t), max_eq_right (raw_nonneg _ _ _ _)]
    exact raw_eq _ _ _ _

section Probability
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_invClock {C : Ω → ℕ → ℝ} (hC : ∀ k, Measurable fun ω => C ω k)
    (m : ℕ) : Measurable fun ω => invClock (C ω) m := by
  classical
  apply measurable_to_countable'
  intro j
  let hit := fun k : ℕ => {ω | (m : ℝ) ≤ C ω k}
  have mh : ∀ k, MeasurableSet (hit k) := fun k => measurableSet_le measurable_const (hC k)
  have e : (fun ω => invClock (C ω) m) ⁻¹' {j} =
      ((hit j) ∩ ⋂ k < j, (hit k)ᶜ) ∪ (if j = 0 then (⋃ k, hit k)ᶜ else ∅) := by
    ext ω
    change sInf {k : ℕ | (m : ℝ) ≤ C ω k} = j ↔ _
    by_cases hn : ({k : ℕ | (m : ℝ) ≤ C ω k} : Set ℕ).Nonempty
    · have hmem := Nat.sInf_mem hn
      have he : ω ∉ (if j = 0 then (⋃ k, hit k)ᶜ else ∅) := by
        split_ifs
        · exact fun h => h (mem_iUnion.mpr ⟨_, hmem⟩)
        · simp
      simp only [mem_union, he, or_false, mem_inter_iff, mem_iInter, mem_compl_iff]
      constructor
      · rintro rfl
        exact ⟨hmem, fun k hk h => (Nat.not_lt_of_ge (Nat.sInf_le h)) hk⟩
      · rintro ⟨hj, hlt⟩
        exact le_antisymm (Nat.sInf_le hj) (le_of_not_gt (fun h => hlt _ h hmem))
    · have he := Set.not_nonempty_iff_eq_empty.mp hn
      have hh : ∀ k, ω ∉ hit k := fun k h => hn ⟨k,h⟩
      by_cases hj : j = 0 <;> simp [he, hj, hh, eq_comm]
  rw [e]
  apply MeasurableSet.union ((mh j).inter (MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => (mh k).compl))
  split_ifs
  · exact (MeasurableSet.iUnion mh).compl
  · exact MeasurableSet.empty

local instance pathMeas {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    MeasurableSpace C(X,Y) := borel _
local instance pathBorel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    BorelSpace C(X,Y) := ⟨rfl⟩

theorem measurable_raw {C : Ω → ℕ → ℝ} (hC : ∀ k, Measurable fun ω => C ω k)
    (T : ℝ) (n : ℕ) : Measurable fun ω => rawClock T n (invClock (C ω)) :=
  (continuous_polygon T _ n).measurable.comp (measurable_pi_iff.2 fun k =>
    (measurable_of_countable (fun i : ℕ => (i : ℝ))).comp (measurable_invClock hC k))

theorem measurable_clipped {C : Ω → ℕ → ℝ} (hC : ∀ k, Measurable fun ω => C ω k)
    (T H : ℝ) (hH : 0 ≤ H) (n : ℕ) :
    Measurable fun ω => clippedClock T H hH n (invClock (C ω)) := by
  have h : Continuous (fun f : C(Interval T, ℝ) => (clip hH).comp f) :=
    ContinuousMap.continuous_comp'.comp (continuous_id.prodMk continuous_const)
  exact h.measurable.comp (measurable_raw hC T n)

theorem measurable_clipping_event {C : Ω → ℕ → ℝ} (hC : ∀ k, Measurable fun ω => C ω k)
    (T H : ℝ) (n : ℕ) :
    MeasurableSet {ω | ∃ t : Interval T, H < rawClock T n (invClock (C ω)) t} := by
  have hopen : IsOpen (⋃ t : Interval T, {f : C(Interval T, ℝ) | H < f t}) :=
    isOpen_iUnion fun t => isOpen_lt continuous_const (continuous_eval_const t)
  simpa only [preimage_iUnion, preimage_setOf_eq, setOf_exists] using
    (measurable_raw hC T n) hopen.measurableSet

/-- The probability of any strict overshoot of the proposal horizon tends to zero. -/
theorem clipping_probability (P : Measure Ω) [IsProbabilityMeasure P]
    {C : Ω → ℕ → ℝ} {T θ H : ℝ} (hθ : 0 < θ) (hT : 0 ≤ T) (hTH : T/θ < H)
    (hC : ∀ k, Measurable fun ω => C ω k) (hpath : ∀ᵐ ω ∂P, ClockPath (C ω) θ) :
    Tendsto (fun n => P {ω | ∃ t : Interval T, H < rawClock T n (invClock (C ω)) t})
      atTop (𝓝 0) := by
  have hdev := close_of_ae P (fun n ω => dist (rawClock T n (invClock (C ω))) (linearClock T θ))
    (fun _ _ => dist_nonneg) (fun n => ((measurable_raw hC T n).dist measurable_const).aestronglyMeasurable)
    (hpath.mono fun _ h => raw_uniform h hT) (H-T/θ) (sub_pos.mpr hTH)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdev (fun _ => zero_le _)
  intro n
  apply measure_mono
  rintro ω ⟨t, ht⟩
  have h := (ContinuousMap.dist_le dist_nonneg).1
    (le_refl (dist (rawClock T n (invClock (C ω))) (linearClock T θ))) t
  rw [Real.dist_eq] at h
  have h' := le_trans (le_abs_self _) h
  change rawClock T n (invClock (C ω)) t - (t : ℝ)/θ ≤ _ at h'
  have := div_le_div_of_nonneg_right t.2.2 hθ.le
  change H-T/θ ≤ _
  linarith


noncomputable def scale (n : ℕ) : ℝ := (Real.sqrt n)⁻¹

theorem scale_tendsto : Tendsto scale atTop (𝓝 0) := by
  simpa [scale, one_div, Real.sqrt_inv] using tendsto_one_div_atTop_nhds_zero_nat.sqrt

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem measurable_polygon {S : Ω → ℕ → E} (hS : ∀ k, Measurable fun ω => S ω k)
    (T : ℝ) (n : ℕ) : Measurable fun ω => polygon T (scale n) n (S ω) :=
  (continuous_polygon _ _ _).measurable.comp (measurable_pi_iff.2 hS)

theorem measurable_jumpPolygon {S : Ω → ℕ → E} {C : Ω → ℕ → ℝ}
    (hS : ∀ k, Measurable fun ω => S ω k) (hC : ∀ k, Measurable fun ω => C ω k)
    (T : ℝ) (n : ℕ) :
    Measurable fun ω => polygon T (scale n) n (S ω ∘ invClock (C ω)) := by
  apply measurable_polygon
  intro k
  have h : Measurable (fun p : Ω × ℕ => S p.1 p.2) :=
    measurable_from_prod_countable hS
  exact h.comp (measurable_id.prodMk (measurable_invClock hC k))

/-- Concrete jump-chain invariance principle on a compact interval.
The proposal functional limit and the Brownian time-scaling identity are inputs. -/
theorem polygon_jump_limit {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Ω → ℕ → E} {C : Ω → ℕ → ℝ} {θ T H : ℝ}
    (hS : ∀ k, Measurable fun ω => S ω k) (hC : ∀ k, Measurable fun ω => C ω k)
    (hθ : 0 < θ) (hT : 0 ≤ T) (hTH : T/θ < H)
    (hpath : ∀ᵐ ω ∂P, ClockPath (C ω) θ)
    (hhold : ∀ᵐ ω ∂P, ∀ m k, invClock (C ω) m ≤ k → k < invClock (C ω) (m+1) →
      S ω k = S ω (invClock (C ω) m))
    (J : ℝ) (hJ : ∀ᵐ ω ∂P, ∀ m, ‖S ω (invClock (C ω) (m+1)) - S ω (invClock (C ω) m)‖ ≤ J)
    (brownH : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure C(Interval H, E))
    (brownT : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure C(Interval T, E))
    (V : Matrix (Fin d) (Fin d) ℝ)
    (hlim : Tendsto (fun n => lawOf P (measurable_polygon hS H n)) atTop (𝓝 (brownH V)))
    (hscale : (brownH V).map
      (continuous_timeChange (E := E) T H θ hθ hT hTH.le).measurable.aemeasurable =
        brownT ((θ⁻¹ : ℝ) • V)) :
    Tendsto (fun n => lawOf P (measurable_jumpPolygon hS hC T n)) atTop (𝓝 (brownT ((θ⁻¹ : ℝ) • V))) := by
  have hH := (div_nonneg hT hθ.le).trans hTH.le
  let Z := fun n ω => clippedClock T H hH n (invClock (C ω))
  let X := fun n ω => polygon H (scale n) n (S ω)
  let Y := fun n ω => polygon T (scale n) n (S ω ∘ invClock (C ω))
  have hZ : ∀ n, Measurable (Z n) := measurable_clipped hC T H hH
  have hX : ∀ n, Measurable (X n) := measurable_polygon hS H
  have hY : ∀ n, Measurable (Y n) := measurable_jumpPolygon hS hC T
  apply jump_functional_limit T H P θ hθ hT hTH.le X Z Y hX hZ brownH brownT V hlim _ hY _ hscale
  · apply close_of_ae _ _ (fun _ _ => dist_nonneg)
      (fun n => ((hZ n).dist measurable_const).aestronglyMeasurable)
    filter_upwards [hpath] with ω hω
    exact clipped_uniform hω hT hTH
  · have hcomp := (continuous_comp_paths (E := E) T H).measurable
    apply close_of_ae _ _ (fun _ _ => dist_nonneg)
      (fun n => ((hY n).dist (hcomp.comp ((hZ n).prodMk (hX n)))).aestronglyMeasurable)
    filter_upwards [hpath, hhold, hJ] with ω hω hholdω hJω
    have hs : Tendsto (fun n => scale n * J) atTop (𝓝 0) := by
      simpa using scale_tendsto.mul_const J
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hs
    filter_upwards [eventually_unclipped hω hT hTH, eventually_ge_atTop 1] with n hg hn
    exact comparison_on_no_clip hH hn (S ω) _ (fun _ _ h => hω.inv_mono h)
      hholdω J (scale n) (inv_nonneg.mpr (Real.sqrt_nonneg _)) hJω hg

end Probability

#print axioms measurable_invClock
#print axioms measurable_clipping_event
#print axioms comparison_on_no_clip
#print axioms clipping_probability
#print axioms polygon_jump_limit

end ORRW.ClippedJumpClock
