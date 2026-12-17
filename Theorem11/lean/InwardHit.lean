/-
  Task 76, part 3.  The Brownian inward-hit estimate for `AfterEntrance.crossing`.


  Notation (as in `DirectedComparison`): `ℓ = r`, `b = ℓ^0.999`, `L = 63ℓ/4`, `Δ = ℓ^0.992`,
  `O = L - 2Δ`, `m = ⌈A₀ℓ²⌉₊`, `e = m^0.492`; start `y₀`, tangent centre `z`, `X_j = y₀ + B_j`.

  * `ihitInward` (`S`) and `ihitTimeout` (`T`) are the events of the crossing field, with the
    strict outer inequality and `k < m`; `measurableSet_ihitInward`, `measurableSet_ihitTimeout`.
  * `ihit_radial_gap`: `F(x) - F((O-e)u₀) ≥ c_d b/ℓ` for `‖x‖ ≤ L - 7b/8`,
    `c_d = ihitConst d = λ e^{-256λ}/2`, `λ = 40d`.
  * `ihit_inward_plus_timeout`: `c_d b/ℓ ≤ P(S) + P(T)`, under the explicit margins
    `b ≤ ℓ`, `0 ≤ Δ`, `0 ≤ e`, `4e ≤ ℓ`, `2Δ + e ≤ 3b/8` and `ℓ ≥ ihitScale d`.
    It applies `ihit_stopped_lower` to the open annulus `{ℓ/4 < ‖y‖, ‖y‖ + e < O}`.
    A stop inside `ℓ/4` lies in `S` because `‖X_k‖ + e ≤ ℓ/4 + ℓ/4 = ℓ/2`; a stop outside has
    `‖X_k‖ ≥ O - e`, so `F(X_k) ≤ F((O-e)u₀)`; never stopping before `m` is contained in `T`.
  * `ihit_margins`: for the actual `b, Δ, e` the margins hold for all `ℓ ≥ ℓ₀(A₀)`.
  * `ihit_scalar`, `ihit_choice`: with `P(T) ≤ (C/A₀) b/ℓ`, `ε ≤ η b/ℓ` and
    `c + C/A₀ + η ≤ c_d` (e.g. `A₀ ≥ 4C/c_d`, `c ≤ c_d/2`, `η ≤ c_d/4`) one gets
    `c b/ℓ + ε ≤ P(S)`.
  * `ihit_crossing_inward`: the combined statement in the form of the last three conjuncts of
    `AfterEntrance.crossing`, uniform in the motion (covariance), the start and the centre.
-/
import InwardStopped

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace

universe u

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation

section InwardHit

variable {d : ℕ}

/-- The dimension constant `c_d = λ e^{-256λ}/2`, `λ = 40 d`. -/
noncomputable def ihitConst (d : ℕ) : ℝ := ihitLam d * Real.exp (-(256 * ihitLam d)) / 2

theorem ihitConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < ihitConst d := by
  unfold ihitConst ihitLam
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact div_pos (mul_pos (mul_pos (by norm_num) hd') (Real.exp_pos _)) (by norm_num)

/-- Inward success before the outer radius: the event `S` of `AfterEntrance.crossing`. -/
def ihitInward {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (y₀ z : EuclideanSpace ℝ (Fin d)) (ℓ O e : ℝ) (m : ℕ) : Set Ξ :=
  {w | ∃ k < m, dist (y₀ + B.path (k : ℝ) w) z + e ≤ ℓ / 2 ∧
    ∀ i < k, dist (y₀ + B.path (i : ℝ) w) z + e < O}

/-- The timeout event requires all ticks before `m` to be strictly interior.
It can overlap the inward event. -/
def ihitTimeout {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (y₀ z : EuclideanSpace ℝ (Fin d)) (O e : ℝ) (m : ℕ) : Set Ξ :=
  {w | ∀ i < m, dist (y₀ + B.path (i : ℝ) w) z + e < O}

theorem measurableSet_ihitInward {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (y₀ z : EuclideanSpace ℝ (Fin d)) (ℓ O e : ℝ) (m : ℕ) :
    MeasurableSet (ihitInward B y₀ z ℓ O e m) := by
  unfold ihitInward
  simp only [Set.setOf_exists, Set.setOf_and, Set.setOf_forall]
  exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter
    ((measurableSet_le (((measurable_const.add (B.measurablePath _)).dist measurable_const).add_const e)
      measurable_const).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt (((measurable_const.add (B.measurablePath _)).dist measurable_const).add_const e)
        measurable_const))

theorem measurableSet_ihitTimeout {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (y₀ z : EuclideanSpace ℝ (Fin d)) (O e : ℝ) (m : ℕ) :
    MeasurableSet (ihitTimeout B y₀ z O e m) := by
  unfold ihitTimeout
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt (((measurable_const.add (B.measurablePath _)).dist measurable_const).add_const e)
      measurable_const

theorem ihit_dist_shift (y₀ z v : EuclideanSpace ℝ (Fin d)) :
    dist (y₀ + v) z = ‖(y₀ - z) + v‖ := by
  rw [dist_eq_norm]
  congr 1
  abel

/-- **Radial difference** of the test function between the start and the outer radius. -/
theorem ihit_radial_gap {ℓ b Δ e : ℝ} (hℓ0 : 0 < ℓ) (hbℓ : b ≤ ℓ) (hΔ : 0 ≤ Δ) (he : 0 ≤ e)
    (hmar : 2 * Δ + e ≤ 3 * b / 8) (x : EuclideanSpace ℝ (Fin d))
    (hx : 7 * b / 8 ≤ 63 * ℓ / 4 - ‖x‖) :
    ihitConst d * (b / ℓ) ≤
      ihitF d ℓ x - Real.exp (-(ihitLam d * (63 * ℓ / 4 - 2 * Δ - e) ^ 2 / ℓ ^ 2)) := by
  have lam0 := ihitLam_nonneg d
  have hb0 : 0 ≤ b := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 63 * ℓ / 4 - 2 * Δ - e := ⟨_, rfl⟩
  rw [← hR]
  have hR16 : R ≤ 16 * ℓ := by rw [hR]; linarith
  have hRℓ : ℓ ≤ R := by rw [hR]; linarith
  have hR0 : 0 ≤ R := by linarith
  have hD : b / 2 ≤ R - ‖x‖ := by rw [hR]; linarith
  have h1 : b / 2 * ℓ ≤ (R - ‖x‖) * (R + ‖x‖) :=
    mul_le_mul hD (by linarith [norm_nonneg x]) hℓ0.le (by linarith)
  have hqp : ihitLam d * b / (2 * ℓ) ≤
      ihitLam d * R ^ 2 / ℓ ^ 2 - ihitLam d * ‖x‖ ^ 2 / ℓ ^ 2 := by
    have e1 : ihitLam d * R ^ 2 / ℓ ^ 2 - ihitLam d * ‖x‖ ^ 2 / ℓ ^ 2 =
        ihitLam d * (R ^ 2 - ‖x‖ ^ 2) / ℓ ^ 2 := by ring
    rw [e1, div_le_div_iff₀ (by linarith) (pow_pos hℓ0 2)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg lam0 hℓ0.le)]
  have hq256 : ihitLam d * R ^ 2 / ℓ ^ 2 ≤ 256 * ihitLam d := by
    rw [div_le_iff₀ (pow_pos hℓ0 2)]
    have h := pow_le_pow_left₀ hR0 hR16 2
    nlinarith [mul_le_mul_of_nonneg_left h lam0]
  have tangent : Real.exp (-(ihitLam d * R ^ 2 / ℓ ^ 2)) *
      (ihitLam d * R ^ 2 / ℓ ^ 2 - ihitLam d * ‖x‖ ^ 2 / ℓ ^ 2) ≤
      ihitF d ℓ x - Real.exp (-(ihitLam d * R ^ 2 / ℓ ^ 2)) := by
    have t := Real.add_one_le_exp (ihitLam d * R ^ 2 / ℓ ^ 2 - ihitLam d * ‖x‖ ^ 2 / ℓ ^ 2)
    have e2 : ihitF d ℓ x = Real.exp (-(ihitLam d * R ^ 2 / ℓ ^ 2)) *
        Real.exp (ihitLam d * R ^ 2 / ℓ ^ 2 - ihitLam d * ‖x‖ ^ 2 / ℓ ^ 2) := by
      unfold ihitF
      rw [← Real.exp_add]
      congr 1
      ring
    have hp := Real.exp_pos (-(ihitLam d * R ^ 2 / ℓ ^ 2))
    rw [e2]
    nlinarith [mul_le_mul_of_nonneg_left t hp.le]
  have e256 : Real.exp (-(256 * ihitLam d)) ≤ Real.exp (-(ihitLam d * R ^ 2 / ℓ ^ 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hc : ihitConst d * (b / ℓ) = Real.exp (-(256 * ihitLam d)) * (ihitLam d * b / (2 * ℓ)) := by
    unfold ihitConst
    ring
  rw [hc]
  exact (mul_le_mul e256 hqp (div_nonneg (mul_nonneg lam0 hb0) (by linarith))
    (Real.exp_pos _).le).trans tangent

set_option maxHeartbeats 1000000 in
/-- **Inward success or timeout**: `c_d b/ℓ ≤ P(S) + P(T)`, uniformly over all admissible
covariances, under explicit scale margins. -/
theorem ihit_inward_plus_timeout {Ξ : Type*} [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (hd : 1 ≤ d) {ℓ b Δ e : ℝ} (m : ℕ) (hℓ : ihitScale d ≤ ℓ) (hbℓ : b ≤ ℓ) (hΔ : 0 ≤ Δ)
    (he : 0 ≤ e) (he4 : 4 * e ≤ ℓ) (hmar : 2 * Δ + e ≤ 3 * b / 8)
    (y₀ z : EuclideanSpace ℝ (Fin d)) (hx : 7 * b / 8 ≤ 63 * ℓ / 4 - dist y₀ z) :
    ihitConst d * (b / ℓ) ≤
      B.law.real (ihitInward B y₀ z ℓ (63 * ℓ / 4 - 2 * Δ) e m) +
        B.law.real (ihitTimeout B y₀ z (63 * ℓ / 4 - 2 * Δ) e m) := by
  haveI := B.probability
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨O, hO⟩ : ∃ O, O = 63 * ℓ / 4 - 2 * Δ := ⟨_, rfl⟩
  rw [← hO]
  have hOe : 0 ≤ O - e := by rw [hO]; linarith
  obtain ⟨x, hxdef⟩ : ∃ x, x = y₀ - z := ⟨_, rfl⟩
  have shift : ∀ v, dist (y₀ + v) z = ‖x + v‖ := fun v => by rw [hxdef]; exact ihit_dist_shift y₀ z v
  have hxn : ‖x‖ = dist y₀ z := by rw [hxdef, dist_eq_norm]
  -- the annulus
  let A : Set (EuclideanSpace ℝ (Fin d)) := {y | ℓ / 4 < ‖y‖ ∧ ‖y‖ + e < O}
  have hA : MeasurableSet A := by
    show MeasurableSet ({y : EuclideanSpace ℝ (Fin d) | ℓ / 4 < ‖y‖} ∩
      {y : EuclideanSpace ℝ (Fin d) | ‖y‖ + e < O})
    exact (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt (measurable_norm.add_const e) measurable_const)
  have sub : ∀ n, ∀ y ∈ A, ihitF d ℓ y ≤
      ∫ w, ihitF d ℓ (y + (B.path ((n + 1 : ℕ) : ℝ) w - B.path (n : ℝ) w)) ∂B.law := by
    intro n y hy
    have h2 : ‖y‖ + e < O := hy.2
    exact ihit_one_step_at B hd hℓ n y hy.1.le (by rw [hO] at h2; linarith)
  have st := ihit_stopped_lower B x hA (ihitF d ℓ) (continuous_ihitF d ℓ)
    (fun y => (ihitF_pos d ℓ y).le) (ihitF_le_one d ℓ) sub m
  -- the alive term is at most `P(T)`
  have aliveT : ihitAlive B x A m ⊆ ihitTimeout B y₀ z O e m := by
    intro w hw i hi
    rw [shift]
    exact (hw i hi).2
  have a_le : ∫⁻ w in ihitAlive B x A m, ENNReal.ofReal (ihitF d ℓ (x + B.path (m : ℝ) w)) ∂B.law ≤
      B.law (ihitTimeout B y₀ z O e m) :=
    calc _ ≤ ∫⁻ _ in ihitAlive B x A m, 1 ∂B.law :=
          lintegral_mono fun w => ENNReal.ofReal_le_one.mpr (ihitF_le_one d ℓ _)
      _ = B.law (ihitAlive B x A m) := setLIntegral_one _
      _ ≤ B.law (ihitTimeout B y₀ z O e m) := measure_mono aliveT
  -- the stopped terms
  let Fout : ℝ := Real.exp (-(ihitLam d * (O - e) ^ 2 / ℓ ^ 2))
  let inner : ℕ → Set Ξ := fun i => ihitStop B x A i ∩ {w | ‖x + B.path (i : ℝ) w‖ ≤ ℓ / 4}
  have mInner : ∀ i, MeasurableSet (inner i) := fun i =>
    (measurableSet_ihitStop B x hA i).inter
      (measurableSet_le (measurable_const.add (B.measurablePath _)).norm measurable_const)
  have s_le : ∀ i, ∫⁻ w in ihitStop B x A i, ENNReal.ofReal (ihitF d ℓ (x + B.path (i : ℝ) w)) ∂B.law ≤
      B.law (inner i) + ENNReal.ofReal Fout * B.law (ihitStop B x A i) := by
    intro i
    have point : ∀ᵐ w ∂(B.law.restrict (ihitStop B x A i)),
        ENNReal.ofReal (ihitF d ℓ (x + B.path (i : ℝ) w)) ≤
          (inner i).indicator 1 w + ENNReal.ofReal Fout := by
      refine (ae_restrict_mem (measurableSet_ihitStop B x hA i)).mono fun w hw => ?_
      by_cases hin : ‖x + B.path (i : ℝ) w‖ ≤ ℓ / 4
      · rw [Set.indicator_of_mem (show w ∈ inner i from ⟨hw, hin⟩)]
        exact le_add_right (ENNReal.ofReal_le_one.mpr (ihitF_le_one d ℓ _))
      · have hout : ¬ (‖x + B.path (i : ℝ) w‖ + e < O) := fun h => hw.2 ⟨not_le.mp hin, h⟩
        have hge : O - e ≤ ‖x + B.path (i : ℝ) w‖ := by linarith [not_lt.mp hout]
        have hsq : (O - e) ^ 2 ≤ ‖x + B.path (i : ℝ) w‖ ^ 2 := pow_le_pow_left₀ hOe hge 2
        have hF : ihitF d ℓ (x + B.path (i : ℝ) w) ≤ Fout := by
          unfold ihitF
          exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (ihitLam_nonneg d)) (sq_nonneg ℓ)))
        exact le_add_left (ENNReal.ofReal_le_ofReal hF)
    calc _ ≤ ∫⁻ w in ihitStop B x A i, ((inner i).indicator 1 w + ENNReal.ofReal Fout) ∂B.law :=
          lintegral_mono_ae point
      _ = ∫⁻ w in ihitStop B x A i, (inner i).indicator 1 w ∂B.law +
            ∫⁻ _ in ihitStop B x A i, ENNReal.ofReal Fout ∂B.law :=
          lintegral_add_left (measurable_one.indicator (mInner i)) _
      _ ≤ ∫⁻ w, (inner i).indicator 1 w ∂B.law +
            ∫⁻ _ in ihitStop B x A i, ENNReal.ofReal Fout ∂B.law :=
          add_le_add_right (setLIntegral_le_lintegral _ _) _
      _ = B.law (inner i) + ENNReal.ofReal Fout * B.law (ihitStop B x A i) := by
          rw [lintegral_indicator_one (mInner i), setLIntegral_const]
  -- disjointness of the stopping events
  have disjStop : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint (fun i => ihitStop B x A i) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun w hi hj => ?_
    rcases lt_or_gt_of_ne hij with lt | gt
    · exact hi.2 (hj.1 i lt)
    · exact hj.2 (hi.1 j gt)
  have disjInner : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint inner := by
    intro i hi j hj hij
    exact (disjStop hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
  have sumInner : ∑ i ∈ Finset.range m, B.law (inner i) ≤ B.law (ihitInward B y₀ z ℓ O e m) := by
    rw [← measure_biUnion_finset disjInner (fun i _ => mInner i)]
    refine measure_mono fun w hw => ?_
    obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.mp hw
    refine ⟨i, Finset.mem_range.mp hi, ?_, fun j hj => ?_⟩
    · rw [shift]
      have landed : ‖x + B.path (i : ℝ) w‖ ≤ ℓ / 4 := hwi.2
      linarith only [landed, he4]
    · rw [shift]
      exact (hwi.1.1 j hj).2
  have sumStop : ∑ i ∈ Finset.range m, B.law (ihitStop B x A i) ≤ 1 := by
    rw [← measure_biUnion_finset disjStop (fun i _ => measurableSet_ihitStop B x hA i)]
    exact prob_le_one
  have total : ENNReal.ofReal (ihitF d ℓ x) ≤
      B.law (ihitTimeout B y₀ z O e m) + (B.law (ihitInward B y₀ z ℓ O e m) + ENNReal.ofReal Fout) := by
    refine st.trans (add_le_add a_le ?_)
    calc _ ≤ ∑ i ∈ Finset.range m,
          (B.law (inner i) + ENNReal.ofReal Fout * B.law (ihitStop B x A i)) :=
          Finset.sum_le_sum fun i _ => s_le i
      _ = ∑ i ∈ Finset.range m, B.law (inner i) +
            ENNReal.ofReal Fout * ∑ i ∈ Finset.range m, B.law (ihitStop B x A i) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ B.law (ihitInward B y₀ z ℓ O e m) + ENNReal.ofReal Fout * 1 :=
          add_le_add sumInner (mul_le_mul_left' sumStop _)
      _ = B.law (ihitInward B y₀ z ℓ O e m) + ENNReal.ofReal Fout := by rw [mul_one]
  -- back to real numbers
  have eT : B.law (ihitTimeout B y₀ z O e m) =
      ENNReal.ofReal (B.law.real (ihitTimeout B y₀ z O e m)) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have eS : B.law (ihitInward B y₀ z ℓ O e m) =
      ENNReal.ofReal (B.law.real (ihitInward B y₀ z ℓ O e m)) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hFout : 0 ≤ Fout := (Real.exp_pos _).le
  rw [eT, eS, ← ENNReal.ofReal_add measureReal_nonneg hFout,
    ← ENNReal.ofReal_add measureReal_nonneg (add_nonneg measureReal_nonneg hFout)] at total
  have real := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg measureReal_nonneg (add_nonneg measureReal_nonneg hFout))).mp total
  have gap := ihit_radial_gap hℓ0 hbℓ hΔ he hmar x (by rw [hxn]; exact hx)
  have eO : 63 * ℓ / 4 - 2 * Δ - e = O - e := by rw [hO]
  rw [eO] at gap
  change ihitConst d * (b / ℓ) ≤ ihitF d ℓ x - Fout at gap
  linarith

/-- **Margins** for the actual `b = ℓ^0.999`, `Δ = ℓ^0.992`, `e = ⌈A₀ℓ²⌉₊^0.492`:
they hold for all `ℓ` beyond a threshold depending only on `A₀`. -/
theorem ihit_margins {A₀ : ℝ} (hA : 0 ≤ A₀) :
    ∃ ℓ₀ : ℝ, ∀ ℓ ≥ ℓ₀, 1 ≤ ℓ ∧ ℓ ^ (0.999 : ℝ) ≤ ℓ ∧ 0 ≤ ℓ ^ (0.992 : ℝ) ∧
      0 ≤ ((⌈A₀ * ℓ ^ 2⌉₊ : ℕ) : ℝ) ^ (0.492 : ℝ) ∧
      4 * ((⌈A₀ * ℓ ^ 2⌉₊ : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ℓ ∧
      2 * ℓ ^ (0.992 : ℝ) + ((⌈A₀ * ℓ ^ 2⌉₊ : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ 3 * ℓ ^ (0.999 : ℝ) / 8 := by
  have t1 : Tendsto (fun ℓ : ℝ => ℓ ^ (0.007 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have t2 : Tendsto (fun ℓ : ℝ => ℓ ^ (0.015 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  obtain ⟨a1, ha1⟩ := eventually_atTop.mp (t1.eventually_ge_atTop (32 / 3))
  obtain ⟨a2, ha2⟩ := eventually_atTop.mp
    (t2.eventually_ge_atTop (16 / 3 * (A₀ + 1) ^ (0.492 : ℝ)))
  refine ⟨max 1 (max a1 a2), fun ℓ hℓ => ?_⟩
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ
  have h1 : 32 / 3 ≤ ℓ ^ (0.007 : ℝ) :=
    ha1 ℓ (((le_max_left _ _).trans (le_max_right _ _)).trans hℓ)
  have h2 : 16 / 3 * (A₀ + 1) ^ (0.492 : ℝ) ≤ ℓ ^ (0.015 : ℝ) :=
    ha2 ℓ (((le_max_right _ _).trans (le_max_right _ _)).trans hℓ)
  have hℓ0 : 0 < ℓ := by linarith
  have r1 : ℓ ^ (0.999 : ℝ) = ℓ ^ (0.992 : ℝ) * ℓ ^ (0.007 : ℝ) := by
    rw [← Real.rpow_add hℓ0]
    norm_num
  have r2 : ℓ ^ (0.999 : ℝ) = ℓ ^ (0.984 : ℝ) * ℓ ^ (0.015 : ℝ) := by
    rw [← Real.rpow_add hℓ0]
    norm_num
  have hb : ℓ ^ (0.999 : ℝ) ≤ ℓ := by
    have h := Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num : (0.999 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  have hc : ((⌈A₀ * ℓ ^ 2⌉₊ : ℕ) : ℝ) ≤ (A₀ + 1) * ℓ ^ 2 := by
    have h := Nat.ceil_lt_add_one (mul_nonneg hA (sq_nonneg ℓ))
    have : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
    nlinarith
  have he1 : ((⌈A₀ * ℓ ^ 2⌉₊ : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ((A₀ + 1) * ℓ ^ 2) ^ (0.492 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hc (by norm_num)
  have he2 : ((A₀ + 1) * ℓ ^ 2) ^ (0.492 : ℝ) = (A₀ + 1) ^ (0.492 : ℝ) * ℓ ^ (0.984 : ℝ) := by
    rw [Real.mul_rpow (by linarith) (sq_nonneg ℓ), ← Real.rpow_natCast ℓ 2,
      ← Real.rpow_mul hℓ0.le]
    norm_num
  have p984 : 0 ≤ ℓ ^ (0.984 : ℝ) := Real.rpow_nonneg hℓ0.le _
  have p992 : 0 ≤ ℓ ^ (0.992 : ℝ) := Real.rpow_nonneg hℓ0.le _
  have hE : ((⌈A₀ * ℓ ^ 2⌉₊ : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ 3 / 16 * ℓ ^ (0.999 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 p984]
  have hD : 2 * ℓ ^ (0.992 : ℝ) ≤ 3 / 16 * ℓ ^ (0.999 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 p992]
  refine ⟨hℓ1, hb, p992, Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_, ?_⟩
  · linarith
  · linarith

/-- The scalar deduction from the timeout bound. -/
theorem ihit_scalar {c C A₀ η ε pS pT q κ : ℝ} (hq : 0 ≤ q) (hsum : κ * q ≤ pS + pT)
    (hT : pT ≤ C / A₀ * q) (hε : ε ≤ η * q) (hchoice : c + C / A₀ + η ≤ κ) :
    c * q + ε ≤ pS := by
  nlinarith [mul_le_mul_of_nonneg_right hchoice hq]

/-- A concrete admissible choice: `A₀ ≥ 4C/c_d`, `c ≤ c_d/2`, `η ≤ c_d/4`. -/
theorem ihit_choice {c C A₀ η κ : ℝ} (hκ : 0 < κ) (_hC : 0 ≤ C) (hA0 : 0 < A₀)
    (hA : 4 * C / κ ≤ A₀) (hc : c ≤ κ / 2) (hη : η ≤ κ / 4) : c + C / A₀ + η ≤ κ := by
  have h1 : 4 * C ≤ A₀ * κ := (div_le_iff₀ hκ).mp hA
  have h2 : C / A₀ ≤ κ / 4 := by
    rw [div_le_iff₀ hA0]
    linarith
  linarith

/-- **The inward-hit component of `AfterEntrance.crossing`.**  The threshold `ℓ₀` depends only
on `d` and `A₀`; the conclusion holds for every motion of every admissible covariance, every
start `y₀` and centre `z` with `7b/8 ≤ L - ‖y₀ - z‖`, every comparison error `ε ≤ η b/ℓ` and
every timeout bound `P(T) ≤ (C/A₀) b/ℓ`. -/
theorem ihit_crossing_inward (hd : 1 ≤ d) {A₀ C c η : ℝ} (hA : 0 < A₀)
    (hchoice : c + C / A₀ + η ≤ ihitConst d) :
    ∃ ℓ₀ : ℝ, ∀ ℓ ≥ ℓ₀, ∀ (Ξ : Type u) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
      (y₀ z : EuclideanSpace ℝ (Fin d)) (ε : ℝ),
      7 * ℓ ^ (0.999 : ℝ) / 8 ≤ 63 * ℓ / 4 - dist y₀ z →
      B.law.real (ihitTimeout B y₀ z (63 * ℓ / 4 - 2 * ℓ ^ (0.992 : ℝ))
          (((⌈A₀ * ℓ ^ 2⌉₊ : ℕ) : ℝ) ^ (0.492 : ℝ)) ⌈A₀ * ℓ ^ 2⌉₊) ≤
        C / A₀ * (ℓ ^ (0.999 : ℝ) / ℓ) →
      ε ≤ η * (ℓ ^ (0.999 : ℝ) / ℓ) →
      MeasurableSet (ihitInward B y₀ z ℓ (63 * ℓ / 4 - 2 * ℓ ^ (0.992 : ℝ))
          (((⌈A₀ * ℓ ^ 2⌉₊ : ℕ) : ℝ) ^ (0.492 : ℝ)) ⌈A₀ * ℓ ^ 2⌉₊) ∧
      c * (ℓ ^ (0.999 : ℝ) / ℓ) + ε ≤
        B.law.real (ihitInward B y₀ z ℓ (63 * ℓ / 4 - 2 * ℓ ^ (0.992 : ℝ))
          (((⌈A₀ * ℓ ^ 2⌉₊ : ℕ) : ℝ) ^ (0.492 : ℝ)) ⌈A₀ * ℓ ^ 2⌉₊) := by
  obtain ⟨ℓ₁, hm⟩ := ihit_margins hA.le
  refine ⟨max ℓ₁ (ihitScale d), ?_⟩
  intro ℓ hℓ Ξ _ B y₀ z ε hx hT hε
  refine ⟨measurableSet_ihitInward _ _ _ _ _ _ _, ?_⟩
  obtain ⟨hℓ1, hbℓ, hΔ, he, he4, hmar⟩ := hm ℓ ((le_max_left _ _).trans hℓ)
  have hsum := ihit_inward_plus_timeout B hd ⌈A₀ * ℓ ^ 2⌉₊ ((le_max_right _ _).trans hℓ)
    hbℓ hΔ he he4 hmar y₀ z hx
  have hq : 0 ≤ ℓ ^ (0.999 : ℝ) / ℓ :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  exact ihit_scalar hq hsum hT hε hchoice

end InwardHit

end ORRW.Theorem11.Coupling
