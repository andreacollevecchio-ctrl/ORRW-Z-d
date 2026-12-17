import LevyPath
import GaussianLinear
import LevyCoeff
import BrownianNoise

/-!
# Laws of the Lévy Brownian motion

* `law_V`: the dyadic increments `V z m a' - V z m a` of the vector of noise rows are jointly Gaussian
  with independent coordinates (Lemma G applied to the orthogonal coefficient vectors).
* `partition_law`: for every monotone partition `t` of `[0,∞)`, the increments of `bm` have the law
  `⊗_i ⊗_j N(0, t_{i+1} - t_i)` (limit of the dyadic laws).
* `indep_incr_vec`, `law_pair`, `law_pair_neg`: independence of increments and the two-time law, with the
  vector index type `J` embedded in the noise rows by an injective map `e : J → Fin K`.

-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BoundedContinuousFunction BigOperators Classical NNReal ENNReal

namespace ORRW.Theorem11.Coupling.Levy

/-! ## Dyadic partition variances and row coefficients -/

/-- Variance of the increment between the dyadic points `a i` and `a (i+1)` at level `m`. -/
noncomputable def vv (m : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℝ≥0 :=
  Real.toNNReal (dy m (a (i + 1)) - dy m (a i))

lemma dy_sub_nonneg {m : ℕ} {a : ℕ → ℕ} (ha : Monotone a) (i : ℕ) :
    0 ≤ dy m (a (i + 1)) - dy m (a i) := by
  unfold dy
  have h : (a i : ℝ) ≤ a (i + 1) := by exact_mod_cast ha (Nat.le_succ i)
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  nlinarith

lemma vv_coe {m : ℕ} {a : ℕ → ℕ} (ha : Monotone a) (i : ℕ) :
    ((vv m a i : ℝ≥0) : ℝ) = dy m (a (i + 1)) - dy m (a i) :=
  Real.coe_toNNReal _ (dy_sub_nonneg ha i)

/-- Row coefficient: the coefficient of the noise coordinate `p` in `V z m (a (i+1)) - V z m (a i)`. -/
noncomputable def rr (m : ℕ) (a : ℕ → ℕ) (i : ℕ) (p : ℕ × ℕ) : ℝ :=
  ∑ k ∈ Ico (a i) (a (i + 1)), cc m k p

lemma rr_gram (m M : ℕ) (a : ℕ → ℕ) (ha : Monotone a) (n : ℕ) (hM : a n ≤ M) (i i' : ℕ)
    (hi : i < n) (hi' : i' < n) :
    ∑ p ∈ bx m M, rr m a i p * rr m a i' p =
      if i = i' then dy m (a (i + 1)) - dy m (a i) else 0 := by
  have hlt : ∀ l, l < n → ∀ k ∈ Ico (a l) (a (l + 1)), k < M := by
    intro l hl k hk
    have h1 : a (l + 1) ≤ a n := ha (Nat.succ_le_of_lt hl)
    have h2 := (Finset.mem_Ico.1 hk).2
    omega
  unfold rr
  have h1 : ∀ p, (∑ k ∈ Ico (a i) (a (i + 1)), cc m k p) *
      (∑ k' ∈ Ico (a i') (a (i' + 1)), cc m k' p) =
      ∑ k ∈ Ico (a i) (a (i + 1)), ∑ k' ∈ Ico (a i') (a (i' + 1)), cc m k p * cc m k' p :=
    fun p => by rw [Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun p _ => h1 p), Finset.sum_comm]
  have h2 : ∀ k ∈ Ico (a i) (a (i + 1)),
      ∑ p ∈ bx m M, ∑ k' ∈ Ico (a i') (a (i' + 1)), cc m k p * cc m k' p =
      if k ∈ Ico (a i') (a (i' + 1)) then (1 / 2 : ℝ) ^ m else 0 := by
    intro k hk
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun k' hk' => cc_orth m M k k' (hlt i hi k hk) (hlt i' hi' k' hk'))]
    exact Finset.sum_ite_eq (Ico (a i') (a (i' + 1))) k (fun _ => (1 / 2 : ℝ) ^ m)
  rw [Finset.sum_congr rfl h2]
  by_cases hii : i = i'
  · subst hii
    have h3 : ∑ k ∈ Ico (a i) (a (i + 1)),
        (if k ∈ Ico (a i) (a (i + 1)) then (1 / 2 : ℝ) ^ m else 0) =
        ∑ k ∈ Ico (a i) (a (i + 1)), (1 / 2 : ℝ) ^ m :=
      Finset.sum_congr rfl (fun k hk => if_pos hk)
    rw [if_pos rfl, h3, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    unfold dy
    rw [Nat.cast_sub (ha (Nat.le_succ i))]
    ring
  · rw [if_neg hii]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rw [if_neg]
    intro hk'
    have hk1 := Finset.mem_Ico.1 hk
    have hk2 := Finset.mem_Ico.1 hk'
    rcases lt_or_gt_of_ne hii with h | h
    · have : a (i + 1) ≤ a i' := ha (Nat.succ_le_of_lt h)
      omega
    · have : a (i' + 1) ≤ a i := ha (Nat.succ_le_of_lt h)
      omega

/-- Row coefficient on the full noise index `Fin K × (ℕ × ℕ)` of the `j`-th coordinate. -/
noncomputable def Arow {K : ℕ} {J : Type*} (e : J → Fin K) (m : ℕ) (a : ℕ → ℕ) (i : ℕ) (j : J)
    (x : Fin K × (ℕ × ℕ)) : ℝ :=
  if x.1 = e j then rr m a i x.2 else 0

lemma Arow_gram {K : ℕ} {J : Type*} (e : J → Fin K) (he : Function.Injective e) (m M : ℕ)
    (a : ℕ → ℕ) (i i' : ℕ) (j j' : J) :
    ∑ x ∈ (Finset.univ : Finset (Fin K)) ×ˢ bx m M, Arow e m a i j x * Arow e m a i' j' x =
      if j = j' then ∑ p ∈ bx m M, rr m a i p * rr m a i' p else 0 := by
  rw [Finset.sum_product, Finset.sum_comm]
  by_cases hj : j = j'
  · subst hj
    rw [if_pos rfl]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_eq_single (e j)]
    · simp [Arow]
    · intro x _ hx
      simp [Arow, hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hj]
    refine Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun x _ => ?_))
    by_cases hx : x = e j
    · have hx' : x ≠ e j' := fun h => hj (he (hx.symm.trans h))
      simp [Arow, hx']
    · simp [Arow, hx]

lemma V_diff_lin (m M : ℕ) (z : ℕ × ℕ → ℝ) (a : ℕ → ℕ) (i : ℕ) (hle : a i ≤ a (i + 1))
    (hM : a (i + 1) ≤ M) :
    V z m (a (i + 1)) - V z m (a i) = ∑ p ∈ bx m M, rr m a i p * z p := by
  unfold V
  rw [← Finset.sum_Ico_eq_sub _ hle]
  rw [Finset.sum_congr rfl (fun k hk => D_rep m M z k
    (lt_of_lt_of_le (Finset.mem_Ico.1 hk).2 hM))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  unfold rr
  rw [Finset.sum_mul]

/-! ## The dyadic law -/

theorem law_V {K : ℕ} {J : Type*} [Fintype J] (e : J → Fin K) (he : Function.Injective e)
    (m n : ℕ) (a : ℕ → ℕ) (ha : Monotone a) :
    (Pm K).map (fun (ω : Om K) (i : Fin n) (j : J) =>
        V (row ω (e j)) m (a (i.val + 1)) - V (row ω (e j)) m (a i.val)) =
      Measure.pi (fun i : Fin n =>
        Measure.pi (fun _ : J => gaussianReal 0 (vv m a i.val))) := by
  have hMn : a n ≤ a n := le_refl _
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin K × (ℕ × ℕ)),
      S = (Finset.univ : Finset (Fin K)) ×ˢ bx m (a n) := ⟨_, rfl⟩
  let A : Fin n → J → ↥S → ℝ := fun i j l => Arow e m a i.val j l.1
  have horth : ∀ i j i' j', ∑ l : ↥S, A i j l * A i' j' l =
      if i = i' ∧ j = j' then ((vv m a i.val : ℝ≥0) : ℝ) else 0 := by
    intro i j i' j'
    refine (Finset.sum_coe_sort S
      (fun x => Arow e m a i.val j x * Arow e m a i'.val j' x)).trans ?_
    rw [hS, Arow_gram e he m (a n) a i.val i'.val j j']
    by_cases hj : j = j'
    · rw [if_pos hj, rr_gram m (a n) a ha n hMn i.val i'.val i.2 i'.2, vv_coe ha]
      by_cases hi : i = i'
      · subst hi
        rw [if_pos rfl, if_pos ⟨rfl, hj⟩]
      · have hi' : i.val ≠ i'.val := fun h => hi (Fin.ext h)
        rw [if_neg hi', if_neg (fun h => hi h.1)]
    · rw [if_neg hj, if_neg (fun h => hj h.2)]
  have hlaw := gaussian_linear_law A (fun i : Fin n => vv m a i.val) (fun i j i' j' => by
    specialize horth i j i' j'
    by_cases h : i = i' ∧ j = j' <;> simpa [h] using horth)
  have hres : (Pm K).map S.restrict = Measure.pi (fun _ : ↥S => gaussianReal 0 1) := by
    unfold Pm
    exact Measure.infinitePi_map_restrict _
  have hG : Measurable (fun (x : ↥S → ℝ) (i : Fin n) (j : J) => ∑ l, A i j l * x l) := by
    refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_))
    exact Finset.measurable_sum _ (fun l _ => measurable_const.mul (measurable_pi_apply l))
  have hr : Measurable (S.restrict : Om K → (↥S → ℝ)) :=
    measurable_pi_lambda _ (fun l => measurable_pi_apply l.1)
  have key : ∀ (ω : Om K) (i : Fin n) (j : J),
      V (row ω (e j)) m (a (i.val + 1)) - V (row ω (e j)) m (a i.val) =
        ∑ l : ↥S, A i j l * (S.restrict ω) l := by
    intro ω i j
    have hle : a i.val ≤ a (i.val + 1) := ha (Nat.le_succ _)
    have hM : a (i.val + 1) ≤ a n := ha (Nat.succ_le_of_lt i.2)
    rw [V_diff_lin m (a n) (row ω (e j)) a i.val hle hM]
    refine Eq.trans ?_ (Finset.sum_coe_sort S (fun x => Arow e m a i.val j x * ω x)).symm
    rw [hS, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_eq_single (e j)]
    · simp [Arow, row]
    · intro x _ hx
      simp [Arow, hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hfun : (fun (ω : Om K) (i : Fin n) (j : J) =>
        V (row ω (e j)) m (a (i.val + 1)) - V (row ω (e j)) m (a i.val)) =
      (fun (x : ↥S → ℝ) (i : Fin n) (j : J) => ∑ l, A i j l * x l) ∘ S.restrict := by
    funext ω i j
    exact key ω i j
  rw [hfun, ← Measure.map_map hG hr, hres]
  exact hlaw

theorem law_bm_dyadic {K : ℕ} {J : Type*} [Fintype J] (e : J → Fin K) (he : Function.Injective e)
    (m n : ℕ) (a : ℕ → ℕ) (ha : Monotone a) :
    (Pm K).map (fun (ω : Om K) (i : Fin n) (j : J) =>
        bm (row ω (e j)) (dy m (a (i.val + 1))) - bm (row ω (e j)) (dy m (a i.val))) =
      Measure.pi (fun i : Fin n =>
        Measure.pi (fun _ : J => gaussianReal 0 (vv m a i.val))) := by
  rw [← law_V e he m n a ha]
  refine Measure.map_congr ?_
  filter_upwards [noise_good K] with ω hω
  funext i j
  rw [bm_dyadic (hω (e j)), bm_dyadic (hω (e j))]

/-! ## Gaussian scaling on products -/

/-- Coordinatewise scaling of an array. -/
def scl {J : Type*} {n : ℕ} (c : Fin n → ℝ) (z : Fin n → J → ℝ) : Fin n → J → ℝ :=
  fun i j => c i * z i j

lemma measurable_scl {J : Type*} {n : ℕ} (c : Fin n → ℝ) :
    Measurable (scl (J := J) c) := by
  unfold scl
  fun_prop

theorem pi_gauss_scale {J : Type*} [Fintype J] (c : ℝ≥0) :
    Measure.pi (fun _ : J => gaussianReal 0 c) =
      (Measure.pi (fun _ : J => gaussianReal 0 1)).map
        (fun w : J → ℝ => Real.sqrt (c : ℝ) • w) := by
  have h := pi_map_pi' (fun _ : J => gaussianReal 0 1)
    (fun _ (x : ℝ) => Real.sqrt (c : ℝ) * x) (fun _ => measurable_const.mul measurable_id)
  simp only [gaussian_scale] at h
  exact h.symm

theorem pipi_scale {J : Type*} [Fintype J] {n : ℕ} (v : Fin n → ℝ≥0) :
    Measure.pi (fun i : Fin n => Measure.pi (fun _ : J => gaussianReal 0 (v i))) =
      (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : J => gaussianReal 0 1))).map
        (scl (fun i => Real.sqrt (v i : ℝ))) := by
  have h1 := pi_map_pi' (fun _ : Fin n => Measure.pi (fun _ : J => gaussianReal 0 1))
    (fun i (w : J → ℝ) => Real.sqrt (v i : ℝ) • w)
    (fun i => measurable_pi_lambda _ (fun j => (measurable_pi_apply j).const_mul _))
  have h2 : ∀ i : Fin n, (Measure.pi (fun _ : J => gaussianReal 0 1)).map
      (fun w : J → ℝ => Real.sqrt (v i : ℝ) • w) = Measure.pi (fun _ : J => gaussianReal 0 (v i)) :=
    fun i => (pi_gauss_scale (v i)).symm
  simp only [h2] at h1
  exact h1.symm

lemma gaussian_neg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
  calc (gaussianReal 0 1).map (fun x : ℝ => -x)
      = (gaussianReal 0 1).map (fun x : ℝ => (-1 : ℝ) * x) := by
        congr 1
        funext x
        ring
    _ = gaussianReal 0 1 := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · simp
        · apply NNReal.eq
          simp

theorem pi_gauss_neg {J : Type*} [Fintype J] :
    (Measure.pi (fun _ : J => gaussianReal 0 1)).map (fun w : J → ℝ => -w) =
      Measure.pi (fun _ : J => gaussianReal 0 1) := by
  have h := pi_map_pi' (fun _ : J => gaussianReal 0 1) (fun _ (x : ℝ) => -x)
    (fun _ => measurable_neg)
  simp only [gaussian_neg] at h
  exact h

theorem pipi_tendsto {J : Type*} [Fintype J] {n : ℕ} (v : ℕ → Fin n → ℝ≥0) (v' : Fin n → ℝ≥0)
    (hv : ∀ i, Tendsto (fun m => ((v m i : ℝ≥0) : ℝ)) atTop (𝓝 ((v' i : ℝ≥0) : ℝ)))
    (f : (Fin n → J → ℝ) →ᵇ ℝ) :
    Tendsto (fun m => ∫ x, f x ∂(Measure.pi (fun i : Fin n =>
        Measure.pi (fun _ : J => gaussianReal 0 (v m i)))))
      atTop (𝓝 (∫ x, f x ∂(Measure.pi (fun i : Fin n =>
        Measure.pi (fun _ : J => gaussianReal 0 (v' i)))))) := by
  letI (_ : Fin n) : IsProbabilityMeasure (Measure.pi (fun _ : J => gaussianReal 0 1)) := inferInstance
  have e1 : ∀ w : Fin n → ℝ≥0, ∫ x, f x ∂(Measure.pi (fun i : Fin n =>
      Measure.pi (fun _ : J => gaussianReal 0 (w i)))) =
      ∫ z, f (scl (fun i => Real.sqrt (w i : ℝ)) z)
        ∂(Measure.pi (fun _ : Fin n => Measure.pi (fun _ : J => gaussianReal 0 1))) := by
    intro w
    rw [pipi_scale w, integral_map (measurable_scl _).aemeasurable
      f.continuous.aestronglyMeasurable]
  simp_rw [e1]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun m => (f.continuous.measurable.comp (measurable_scl _)).aestronglyMeasurable)
    (integrable_const _)
    (fun m => Filter.Eventually.of_forall (fun z => f.norm_coe_le_norm _)) ?_
  refine Filter.Eventually.of_forall (fun z => ?_)
  refine (f.continuous.tendsto _).comp ?_
  refine tendsto_pi_nhds.2 (fun i => tendsto_pi_nhds.2 (fun j => ?_))
  exact ((Real.continuous_sqrt.tendsto _).comp (hv i)).mul_const _

/-! ## Passing to arbitrary partitions -/

lemma tendsto_dy_floor {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ => dy m ⌊(2 : ℝ) ^ m * t⌋₊) atTop (𝓝 t) := by
  have hr : Tendsto (fun m : ℕ => ((1 : ℝ) / 2) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hg : Tendsto (fun m : ℕ => t - ((1 : ℝ) / 2) ^ m) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub hr
  have hprod : ∀ m : ℕ, (2 : ℝ) ^ m * ((1 : ℝ) / 2) ^ m = 1 := by
    intro m
    rw [← mul_pow]
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds (fun m => ?_) (fun m => ?_)
  · unfold dy
    have h1 : (2 : ℝ) ^ m * t - 1 < ⌊(2 : ℝ) ^ m * t⌋₊ := by
      have := Nat.lt_floor_add_one ((2 : ℝ) ^ m * t)
      linarith
    have h2 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ m := by positivity
    calc t - ((1 : ℝ) / 2) ^ m = ((2 : ℝ) ^ m * t - 1) * ((1 : ℝ) / 2) ^ m := by
          have := hprod m
          nlinarith
      _ ≤ (⌊(2 : ℝ) ^ m * t⌋₊ : ℝ) * ((1 : ℝ) / 2) ^ m :=
          mul_le_mul_of_nonneg_right h1.le h2
  · unfold dy
    have h1 : (⌊(2 : ℝ) ^ m * t⌋₊ : ℝ) ≤ (2 : ℝ) ^ m * t := Nat.floor_le (by positivity)
    have h2 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ m := by positivity
    calc (⌊(2 : ℝ) ^ m * t⌋₊ : ℝ) * ((1 : ℝ) / 2) ^ m
        ≤ ((2 : ℝ) ^ m * t) * ((1 : ℝ) / 2) ^ m := mul_le_mul_of_nonneg_right h1 h2
      _ = t := by
          have := hprod m
          nlinarith

lemma measurable_row (K : ℕ) : Measurable (fun (ω : Om K) (a : Fin K) => row ω a) :=
  measurable_pi_lambda _ (fun a => measurable_pi_lambda _ (fun p => measurable_pi_apply (a, p)))

lemma measurable_bm_row {K : ℕ} (a : Fin K) (s : ℝ) :
    Measurable (fun ω : Om K => bm (row ω a) s) :=
  (measurable_bm s).comp (measurable_pi_lambda _ (fun p => measurable_pi_apply (a, p)))

theorem partition_law {K : ℕ} {J : Type*} [Fintype J] (e : J → Fin K) (he : Function.Injective e)
    (n : ℕ) (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0) :
    (Pm K).map (fun (ω : Om K) (i : Fin n) (j : J) =>
        bm (row ω (e j)) (t (i.val + 1)) - bm (row ω (e j)) (t i.val)) =
      Measure.pi (fun i : Fin n => Measure.pi (fun _ : J =>
        gaussianReal 0 (Real.toNNReal (t (i.val + 1) - t i.val)))) := by
  have htn : ∀ i, 0 ≤ t i := fun i => h0.trans (ht (Nat.zero_le i))
  let a : ℕ → ℕ → ℕ := fun m i => ⌊(2 : ℝ) ^ m * t i⌋₊
  have ha : ∀ m, Monotone (a m) := by
    intro m i i' hii
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (ht hii) (by positivity))
  have hdy : ∀ i, Tendsto (fun m => dy m (a m i)) atTop (𝓝 (t i)) :=
    fun i => tendsto_dy_floor (htn i)
  letI (i : Fin n) : IsProbabilityMeasure (Measure.pi (fun _ : J => gaussianReal 0 (Real.toNNReal (t (i.val + 1) - t i.val)))) := inferInstance
  refine map_eq_of_tendsto
    (fun (m : ℕ) (ω : Om K) (i : Fin n) (j : J) =>
      bm (row ω (e j)) (dy m (a m (i.val + 1))) - bm (row ω (e j)) (dy m (a m i.val)))
    (fun (ω : Om K) (i : Fin n) (j : J) =>
      bm (row ω (e j)) (t (i.val + 1)) - bm (row ω (e j)) (t i.val))
    (fun m => Measure.pi (fun i : Fin n =>
      Measure.pi (fun _ : J => gaussianReal 0 (vv m (a m) i.val))))
    _ ?_ ?_ ?_ (fun m => law_bm_dyadic e he m n (a m) (ha m)) ?_
  · intro m
    refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_))
    exact (measurable_bm_row (e j) _).sub (measurable_bm_row (e j) _)
  · refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_))
    exact (measurable_bm_row (e j) _).sub (measurable_bm_row (e j) _)
  · refine Filter.Eventually.of_forall (fun ω => ?_)
    refine tendsto_pi_nhds.2 (fun i => tendsto_pi_nhds.2 (fun j => ?_))
    exact (((bm_cont (row ω (e j))).tendsto _).comp (hdy (i.val + 1))).sub
      (((bm_cont (row ω (e j))).tendsto _).comp (hdy i.val))
  · intro f
    refine pipi_tendsto (fun m (i : Fin n) => vv m (a m) i.val)
      (fun i : Fin n => Real.toNNReal (t (i.val + 1) - t i.val)) (fun i => ?_) f
    have h1 : Tendsto (fun m => dy m (a m (i.val + 1)) - dy m (a m i.val)) atTop
        (𝓝 (t (i.val + 1) - t i.val)) := (hdy (i.val + 1)).sub (hdy i.val)
    have h2 := h1.max (tendsto_const_nhds (x := (0 : ℝ)))
    simp only [vv, Real.coe_toNNReal']
    exact h2

/-! ## Independent increments and the two-time law -/

theorem measurable_incr {K : ℕ} {J : Type*} [Fintype J] (e : J → Fin K) (s t : ℝ) :
    Measurable (fun (ω : Om K) (j : J) => bm (row ω (e j)) t - bm (row ω (e j)) s) :=
  measurable_pi_lambda _ (fun j => (measurable_bm_row (e j) t).sub (measurable_bm_row (e j) s))

theorem indep_incr_vec {K : ℕ} {J : Type*} [Fintype J] (e : J → Fin K)
    (he : Function.Injective e) (n : ℕ) (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0) :
    iIndepFun (fun (i : Fin n) (ω : Om K) (j : J) =>
      bm (row ω (e j)) (t (i.val + 1)) - bm (row ω (e j)) (t i.val)) (Pm K) := by
  have hf : ∀ i : Fin n, Measurable (fun (ω : Om K) (j : J) =>
      bm (row ω (e j)) (t (i.val + 1)) - bm (row ω (e j)) (t i.val)) :=
    fun i => measurable_incr e _ _
  have hY : Measurable (fun (ω : Om K) (i : Fin n) (j : J) =>
      bm (row ω (e j)) (t (i.val + 1)) - bm (row ω (e j)) (t i.val)) :=
    measurable_pi_lambda _ (fun i => hf i)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)]
  have hm : ∀ i : Fin n, (Pm K).map (fun (ω : Om K) (j : J) =>
      bm (row ω (e j)) (t (i.val + 1)) - bm (row ω (e j)) (t i.val)) =
      Measure.pi (fun _ : J => gaussianReal 0 (Real.toNNReal (t (i.val + 1) - t i.val))) := by
    intro i
    have h1 : (Pm K).map (fun (ω : Om K) (j : J) =>
        bm (row ω (e j)) (t (i.val + 1)) - bm (row ω (e j)) (t i.val)) =
        ((Pm K).map (fun (ω : Om K) (i : Fin n) (j : J) =>
          bm (row ω (e j)) (t (i.val + 1)) - bm (row ω (e j)) (t i.val))).map
          (fun x : Fin n → J → ℝ => x i) := by
      rw [Measure.map_map (measurable_pi_apply i) hY]
      rfl
    rw [h1, partition_law e he n t ht h0]
    exact pi_marginal (fun i : Fin n => Measure.pi (fun _ : J =>
      gaussianReal 0 (Real.toNNReal (t (i.val + 1) - t i.val)))) i
  simp_rw [hm]
  exact partition_law e he n t ht h0

theorem law_pair {K : ℕ} {J : Type*} [Fintype J] (e : J → Fin K) (he : Function.Injective e)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (Pm K).map (fun (ω : Om K) (j : J) => bm (row ω (e j)) t - bm (row ω (e j)) s) =
      (Measure.pi (fun _ : J => gaussianReal 0 1)).map
        (fun w : J → ℝ => Real.sqrt |t - s| • w) := by
  let tt : ℕ → ℝ := fun i => if i = 0 then s else t
  have htt : Monotone tt := by
    intro i i' hii
    by_cases h : i = 0
    · have : tt i = s := by simp [tt, h]
      rw [this]
      by_cases h' : i' = 0
      · simp [tt, h']
      · simp [tt, h', hst]
    · have h' : i' ≠ 0 := by omega
      simp [tt, h, h']
  have h0 : 0 ≤ tt 0 := by simp [tt, hs]
  have hP := partition_law e he 1 tt htt h0
  have hY : Measurable (fun (ω : Om K) (i : Fin 1) (j : J) =>
      bm (row ω (e j)) (tt (i.val + 1)) - bm (row ω (e j)) (tt i.val)) :=
    measurable_pi_lambda _ (fun i => measurable_incr e _ _)
  have h1 : (Pm K).map (fun (ω : Om K) (j : J) => bm (row ω (e j)) t - bm (row ω (e j)) s) =
      ((Pm K).map (fun (ω : Om K) (i : Fin 1) (j : J) =>
        bm (row ω (e j)) (tt (i.val + 1)) - bm (row ω (e j)) (tt i.val))).map
        (fun x : Fin 1 → J → ℝ => x 0) := by
    rw [Measure.map_map (measurable_pi_apply 0) hY]
    congr 1
  rw [h1, hP]
  have h2 := pi_marginal (fun i : Fin 1 => Measure.pi (fun _ : J =>
    gaussianReal 0 (Real.toNNReal (tt (i.val + 1) - tt i.val)))) 0
  rw [h2]
  have h3 : Real.toNNReal (tt ((0 : Fin 1).val + 1) - tt (0 : Fin 1).val) = Real.toNNReal (t - s) := by
    simp [tt]
  rw [h3, pi_gauss_scale]
  have h4 : Real.sqrt ((Real.toNNReal (t - s) : ℝ≥0) : ℝ) = Real.sqrt |t - s| := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hst), abs_of_nonneg (sub_nonneg.2 hst)]
  rw [h4]

theorem law_two_time {K : ℕ} {J : Type*} [Fintype J] (e : J → Fin K)
    (he : Function.Injective e) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (Pm K).map (fun (ω : Om K) (j : J) => bm (row ω (e j)) t - bm (row ω (e j)) s) =
      (Measure.pi (fun _ : J => gaussianReal 0 1)).map
        (fun w : J → ℝ => Real.sqrt |t - s| • w) := by
  rcases le_or_gt s t with hst | hts
  · exact law_pair e he hs hst
  · have h := law_pair e he ht hts.le
    have hZ : (fun (ω : Om K) (j : J) => bm (row ω (e j)) t - bm (row ω (e j)) s) =
        (fun w : J → ℝ => -w) ∘ (fun (ω : Om K) (j : J) =>
          bm (row ω (e j)) s - bm (row ω (e j)) t) := by
      funext ω j
      simp
    have hneg : Measurable (fun w : J → ℝ => -w) := measurable_neg
    have hg : Measurable (fun w : J → ℝ => Real.sqrt |s - t| • w) :=
      measurable_pi_lambda _ (fun j => (measurable_pi_apply j).const_smul _)
    rw [hZ, ← Measure.map_map hneg (measurable_incr e t s), h, Measure.map_map hneg hg]
    have hc : (fun w : J → ℝ => -w) ∘ (fun w : J → ℝ => Real.sqrt |s - t| • w) =
        (fun w : J → ℝ => Real.sqrt |t - s| • w) ∘ (fun w : J → ℝ => -w) := by
      funext w j
      have habs : |s - t| = |t - s| := abs_sub_comm s t
      simp [habs]
    have hg' : Measurable (fun w : J → ℝ => Real.sqrt |t - s| • w) := measurable_const.smul measurable_id
    rw [hc, ← Measure.map_map hg' hneg, pi_gauss_neg]

#print axioms law_V
#print axioms partition_law
#print axioms indep_incr_vec
#print axioms law_two_time
end ORRW.Theorem11.Coupling.Levy
