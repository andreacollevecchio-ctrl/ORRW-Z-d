import JumpClockLimit
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
Task 36: the jump rate of the proposal walk is positive.

`JumpClockLimit.jump_clock_inverse_limit` needs `θ > 0`. For the walk driven by `tickLaw` this is
discharged from three properties of the adjacency table `T` (`PositiveRateTable`):
 * no active label proposes a loop (`loopFree`),
 * every type has at least one active label (`neighbour`),
 * at least half of the labels are unused (`halfUnused`).

Main results.
 * `jump_prob_bounds`: for every state `s` (every prefix, every set of marks), the probability under
   `tickLaw I L a ha` that the next tick is a genuine jump lies in `[a/M, 1/2]`, `M = |L|`. A change
   of type inside one cell counts (`jumpSet`, `mem_jumpSet_of_accepted`). The next row is independent of
   the observed prefix, so this is also the conditional probability of a jump given the prefix.
 * `meanCount_succ`: `E C_{n+1} - E C_n = E[ P(jump | prefix) ]`.
 * `meanCount_rate_bounds`: `a n / M ≤ E C_n ≤ n / 2`.
 * `rate_bounds_of_expansion`: if `|E C_n - n θ| ≤ D n^0.06` then `a/M ≤ θ ≤ 1/2`.
 * `jump_clock_inverse_limit_tickLaw` (export): for `a > 0` the `θ` produced by `jump_clock_limit`
   satisfies `a/M ≤ θ ≤ 1/2`, hence `θ > 0`, and `jump_clock_inverse_limit` applies to it directly.

Mathematical inputs that remain: the splice `ClockSplice T (tickLaw I L a ha) o C` (from
`jumpCountSplice`), an iid process `X` realising the word law (`hlaw`), the three table properties.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical Topology

namespace ORRW.Theorem11.JumpClock

open ProposalArrays PathMaximum

/-! ### The table hypotheses -/

/-- The labels at type `i` that move the walk. -/
noncomputable def activeLabels {G I L : Type*} [Fintype L] (T : Table G I L) (i : I) :
    Finset L :=
  Finset.univ.filter (fun l => (T i l).isSome = true)

/-- Adjacency table with a genuine neighbour at each type, no loops, and at least half of the
labels unused. -/
structure PositiveRateTable {G I L : Type*} [AddCommGroup G] [Fintype L]
    (T : Table G I L) : Prop where
  loopFree : ∀ i l d j, T i l = some (d, j) → (d, j) ≠ ((0 : G), i)
  neighbour : ∀ i, ∃ l, (T i l).isSome = true
  halfUnused : ∀ i, 2 * (activeLabels T i).card ≤ Fintype.card L

/-! ### One tick -/

/-- The set of rows for which the next tick is a genuine jump (different cell or different type). -/
def jumpSet {G I L : Type*} [AddCommGroup G] (T : Table G I L) (s : State G I) :
    Set (Rows I L) :=
  {r | vertex s ≠ vertex (tick T r s)}

/-- An unused label holds; an active label whose coin is accepted moves to its neighbour. -/
theorem tick_vertex_hold {G I L : Type*} [AddCommGroup G] (T : Table G I L) (x : G) (i : I)
    (marks : Marks G I) (r : Rows I L) (h : T i (r i).1 = none) :
    vertex (tick T r (x, i, marks)) = vertex ((x, i, marks) : State G I) := by
  simp [vertex, tick, localTick, h]

theorem tick_vertex_move {G I L : Type*} [AddCommGroup G] (T : Table G I L) (x : G) (i : I)
    (marks : Marks G I) (r : Rows I L) (d : G) (j : I) (h : T i (r i).1 = some (d, j))
    (hb : (r i).2 = true) : vertex (tick T r (x, i, marks)) = (x + d, j) := by
  simp [vertex, tick, localTick, h, hb]

/-- Without loops, an accepted active proposal is a genuine jump. This includes a change of
type in the same cell (`d = 0`, `j ≠ i`). -/
theorem mem_jumpSet_of_accepted {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (hloop : ∀ i l d j, T i l = some (d, j) → (d, j) ≠ ((0 : G), i)) (s : State G I)
    (r : Rows I L) (hact : (T s.2.1 (r s.2.1).1).isSome = true) (hb : (r s.2.1).2 = true) :
    r ∈ jumpSet T s := by
  obtain ⟨x, i, marks⟩ := s
  obtain ⟨⟨d, j⟩, hT⟩ := Option.isSome_iff_exists.1 hact
  show vertex ((x, i, marks) : State G I) ≠ vertex (tick T r (x, i, marks))
  rw [tick_vertex_move T x i marks r d j hT hb]
  intro h
  simp only [vertex, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hd : d = 0 := by simpa using h1.symm
  exact hloop i (r i).1 d j hT (by rw [hd, h2.symm])

/-- A genuine jump needs an active label. -/
theorem active_of_mem_jumpSet {G I L : Type*} [AddCommGroup G] (T : Table G I L) (s : State G I)
    (r : Rows I L) (hr : r ∈ jumpSet T s) : (T s.2.1 (r s.2.1).1).isSome = true := by
  obtain ⟨x, i, marks⟩ := s
  rcases hT : T i (r i).1 with _ | p
  · exact (hr (tick_vertex_hold T x i marks r hT).symm).elim
  · simp [hT]

/-! ### Masses of coordinate events under the product law -/

theorem pi_coord_mass {ι α : Type*} [Fintype ι] [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] (i : ι) (B : Set α) :
    Measure.pi (fun _ : ι => ρ) {r | r i ∈ B} = ρ B := by
  have hset : {r : ι → α | r i ∈ B} =
      Set.pi Set.univ (fun k => if k = i then B else Set.univ) := by
    ext r
    simp [Set.mem_pi]
  rw [hset, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem row_mass_true {L : Type*} [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (a : ℝ≥0∞) (ha : a ≤ 1) (A : Finset L) :
    ((PMF.uniformOfFintype L).toMeasure.prod (PMF.bernoulli a ha).toMeasure)
      ((A : Set L) ×ˢ ({true} : Set Bool)) =
      (A.card : ℝ≥0∞) * (Fintype.card L : ℝ≥0∞)⁻¹ * a := by
  rw [Measure.prod_prod, PMF.toMeasure_apply_finset,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply, PMF.bernoulli_apply]

theorem row_mass_univ {L : Type*} [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (a : ℝ≥0∞) (ha : a ≤ 1) (A : Finset L) :
    ((PMF.uniformOfFintype L).toMeasure.prod (PMF.bernoulli a ha).toMeasure)
      ((A : Set L) ×ˢ (Set.univ : Set Bool)) =
      (A.card : ℝ≥0∞) * (Fintype.card L : ℝ≥0∞)⁻¹ := by
  rw [Measure.prod_prod, PMF.toMeasure_apply_finset, measure_univ, mul_one]
  simp [PMF.uniformOfFintype_apply]

/-! ### The conditional probability of a jump -/

theorem jump_prob_ennreal {G I L : Type*} [AddCommGroup G] [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table G I L)
    (hloop : ∀ i l d j, T i l = some (d, j) → (d, j) ≠ ((0 : G), i))
    (a : ℝ≥0∞) (ha : a ≤ 1) (s : State G I) :
    ((activeLabels T s.2.1).card : ℝ≥0∞) * (Fintype.card L : ℝ≥0∞)⁻¹ * a ≤
        tickLaw I L a ha (jumpSet T s) ∧
      tickLaw I L a ha (jumpSet T s) ≤
        ((activeLabels T s.2.1).card : ℝ≥0∞) * (Fintype.card L : ℝ≥0∞)⁻¹ := by
  have hprob : tickLaw I L a ha = Measure.pi (fun _ : I =>
      (PMF.uniformOfFintype L).toMeasure.prod (PMF.bernoulli a ha).toMeasure) := rfl
  have hlow : tickLaw I L a ha
      {r | r s.2.1 ∈ ((activeLabels T s.2.1 : Set L) ×ˢ ({true} : Set Bool))} =
      ((activeLabels T s.2.1).card : ℝ≥0∞) * (Fintype.card L : ℝ≥0∞)⁻¹ * a := by
    rw [hprob]
    exact (pi_coord_mass _ s.2.1 _).trans (row_mass_true a ha _)
  have hupp : tickLaw I L a ha
      {r | r s.2.1 ∈ ((activeLabels T s.2.1 : Set L) ×ˢ (Set.univ : Set Bool))} =
      ((activeLabels T s.2.1).card : ℝ≥0∞) * (Fintype.card L : ℝ≥0∞)⁻¹ := by
    rw [hprob]
    exact (pi_coord_mass _ s.2.1 _).trans (row_mass_univ a ha _)
  constructor
  · rw [← hlow]
    refine measure_mono (fun r hr => ?_)
    obtain ⟨h1, h2⟩ : (r s.2.1).1 ∈ (activeLabels T s.2.1 : Set L) ∧ (r s.2.1).2 = true := by
      simpa using hr
    exact mem_jumpSet_of_accepted T hloop s r (by simpa [activeLabels] using h1) h2
  · rw [← hupp]
    refine measure_mono (fun r hr => ?_)
    have hact := active_of_mem_jumpSet T s r hr
    exact Set.mem_prod.2 ⟨by simpa [activeLabels] using hact, Set.mem_univ _⟩

/-- **The conditional probability of a genuine jump** lies in `[a/M, 1/2]` for every state, that is
for every observed prefix and every set of marks. -/
theorem jump_prob_bounds {G I L : Type*} [AddCommGroup G] [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table G I L) (hT : PositiveRateTable T)
    (a : ℝ≥0∞) (ha : a ≤ 1) (s : State G I) :
    a.toReal / Fintype.card L ≤ (tickLaw I L a ha).real (jumpSet T s) ∧
      (tickLaw I L a ha).real (jumpSet T s) ≤ 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := jump_prob_ennreal T hT.loopFree a ha s
  have hMne : (Fintype.card L : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hMpos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hcard1 : 1 ≤ (activeLabels T s.2.1).card := by
    obtain ⟨l, hl⟩ := hT.neighbour s.2.1
    exact Finset.card_pos.2 ⟨l, by simp [activeLabels, hl]⟩
  have hcard2 := hT.halfUnused s.2.1
  constructor
  · have h1 : (Fintype.card L : ℝ≥0∞)⁻¹ * a ≤ tickLaw I L a ha (jumpSet T s) := by
      refine le_trans ?_ hlo
      calc (Fintype.card L : ℝ≥0∞)⁻¹ * a = (Fintype.card L : ℝ≥0∞)⁻¹ * (1 * a) := by
            rw [one_mul]
        _ ≤ (Fintype.card L : ℝ≥0∞)⁻¹ * (((activeLabels T s.2.1).card : ℝ≥0∞) * a) :=
            mul_le_mul_left' (mul_le_mul_right' (by exact_mod_cast hcard1) a) _
        _ = ((activeLabels T s.2.1).card : ℝ≥0∞) * (Fintype.card L : ℝ≥0∞)⁻¹ * a := by ring
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h2
    simpa [Measure.real, div_eq_inv_mul] using h2
  · have hne : ((activeLabels T s.2.1).card : ℝ≥0∞) * (Fintype.card L : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 hMne)
    have h2 := ENNReal.toReal_mono hne hhi
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast] at h2
    have h3 : (tickLaw I L a ha).real (jumpSet T s) ≤
        ((activeLabels T s.2.1).card : ℝ) * (Fintype.card L : ℝ)⁻¹ := by
      simpa [Measure.real] using h2
    refine h3.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hMpos]
    have : (2 : ℝ) * (activeLabels T s.2.1).card ≤ Fintype.card L := by exact_mod_cast hcard2
    linarith

/-! ### From the one-tick bounds to the mean of the count -/

theorem integral_head {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (g : Rows I L → ℝ) : ∫ y : Word I L 1, g (y 0) ∂words ν 1 = ∫ r, g r ∂ν :=
  (measurePreserving_funUnique ν (Fin 1)).integral_comp' g

/-- The mean count increases by the expected conditional probability of a jump. -/
theorem meanCount_succ {G I L : Type*} [AddCommGroup G] [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table G I L)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (o : I) (n : ℕ) :
    meanCount T ν o (n + 1) = meanCount T ν o n +
      ∫ w : Word I L n, ν.real (jumpSet T (run T (0, o, ∅) (List.ofFn w))) ∂words ν n := by
  have e1 : meanCount T ν o (n + 1) =
      ∫ z : Word I L n × Word I L 1, freshCount T o (List.ofFn z.1 ++ List.ofFn z.2)
        ∂(words ν n).prod (words ν 1) := wordIntegral ν n 1 (freshCount T o)
  have e2 : ∀ y : Word I L 1, List.ofFn y = [y 0] := fun y => by simp [List.ofFn_succ]
  have hind : ∀ (w : Word I L n) (r : Rows I L),
      (jump (vertex (run T (0, o, ∅) (List.ofFn w)))
        (vertex (tick T r (run T (0, o, ∅) (List.ofFn w)))) : ℝ) =
      (jumpSet T (run T (0, o, ∅) (List.ofFn w))).indicator 1 r := by
    intro w r
    by_cases h : vertex (run T (0, o, ∅) (List.ofFn w)) =
        vertex (tick T r (run T (0, o, ∅) (List.ofFn w)))
    · simp [jump, jumpSet, h]
    · simp [jump, jumpSet, h]
  have e3 : ∀ z : Word I L n × Word I L 1,
      freshCount T o (List.ofFn z.1 ++ List.ofFn z.2) = freshCount T o (List.ofFn z.1) +
        (jumpSet T (run T (0, o, ∅) (List.ofFn z.1))).indicator (1 : Rows I L → ℝ) (z.2 0) := by
    intro z
    rw [e2, freshCount_snoc, hind]
  have hmeas : ∀ w : Word I L n, MeasurableSet (jumpSet T (run T (0, o, ∅) (List.ofFn w))) :=
    fun w => (Set.toFinite _).measurableSet
  have hi1 : Integrable (fun z : Word I L n × Word I L 1 => freshCount T o (List.ofFn z.1))
      ((words ν n).prod (words ν 1)) := Integrable.of_finite
  have hi2 : Integrable (fun z : Word I L n × Word I L 1 =>
      (jumpSet T (run T (0, o, ∅) (List.ofFn z.1))).indicator (1 : Rows I L → ℝ) (z.2 0))
      ((words ν n).prod (words ν 1)) := Integrable.of_finite
  have e4 : ∫ z : Word I L n × Word I L 1,
      (jumpSet T (run T (0, o, ∅) (List.ofFn z.1))).indicator (1 : Rows I L → ℝ) (z.2 0)
        ∂(words ν n).prod (words ν 1) =
      ∫ w : Word I L n, ν.real (jumpSet T (run T (0, o, ∅) (List.ofFn w))) ∂words ν n := by
    rw [integral_prod _ hi2]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show ∫ y : Word I L 1, (jumpSet T (run T (0, o, ∅) (List.ofFn w))).indicator
        (1 : Rows I L → ℝ) (y 0) ∂words ν 1 = _
    calc ∫ y : Word I L 1, (jumpSet T (run T (0, o, ∅) (List.ofFn w))).indicator
          (1 : Rows I L → ℝ) (y 0) ∂words ν 1
        = ∫ r, (jumpSet T (run T (0, o, ∅) (List.ofFn w))).indicator (1 : Rows I L → ℝ) r ∂ν :=
          integral_head ν (fun r => (jumpSet T (run T (0, o, ∅) (List.ofFn w))).indicator
            (1 : Rows I L → ℝ) r)
      _ = ν.real (jumpSet T (run T (0, o, ∅) (List.ofFn w))) :=
          integral_indicator_one (hmeas w)
  rw [e1]
  simp only [e3]
  rw [integral_add hi1 hi2,
    integral_fst' (words ν n) (words ν 1) (fun w => freshCount T o (List.ofFn w)), e4]
  rfl

/-- If every conditional jump probability lies in `[lo, hi]`, then so does the increment of the
mean count. -/
theorem meanCount_rate_bounds {G I L : Type*} [AddCommGroup G] [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table G I L)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (o : I) (lo hi : ℝ)
    (hq : ∀ s : State G I, lo ≤ ν.real (jumpSet T s) ∧ ν.real (jumpSet T s) ≤ hi) (n : ℕ) :
    (n : ℝ) * lo ≤ meanCount T ν o n ∧ meanCount T ν o n ≤ (n : ℝ) * hi := by
  induction n with
  | zero => simp [meanCount_zero]
  | succ k ih =>
    have hinc := meanCount_succ T ν o k
    have h1 : lo ≤ ∫ w : Word I L k, ν.real (jumpSet T (run T (0, o, ∅) (List.ofFn w)))
        ∂words ν k := by
      have hmono : ∫ _ : Word I L k, lo ∂words ν k ≤
          ∫ w : Word I L k, ν.real (jumpSet T (run T (0, o, ∅) (List.ofFn w))) ∂words ν k :=
        integral_mono (integrable_const lo) Integrable.of_finite
          (fun w => (hq (run T (0, o, ∅) (List.ofFn w))).1)
      rwa [integral_const, measureReal_univ_eq_one, one_smul] at hmono
    have h2 : ∫ w : Word I L k, ν.real (jumpSet T (run T (0, o, ∅) (List.ofFn w)))
        ∂words ν k ≤ hi := by
      have hmono : ∫ w : Word I L k, ν.real (jumpSet T (run T (0, o, ∅) (List.ofFn w)))
          ∂words ν k ≤ ∫ _ : Word I L k, hi ∂words ν k :=
        integral_mono Integrable.of_finite (integrable_const hi)
          (fun w => (hq (run T (0, o, ∅) (List.ofFn w))).2)
      rwa [integral_const, measureReal_univ_eq_one, one_smul] at hmono
    rw [hinc]
    push_cast
    constructor <;> nlinarith [ih.1, ih.2, h1, h2]

/-! ### The jump rate -/

/-- Any `θ` with `|E C_n - n θ| ≤ D n^0.06` lies between the bounds on the one-tick rate. -/
theorem rate_between {m : ℕ → ℝ} {θ D lo hi : ℝ}
    (hm : ∀ n : ℕ, (n : ℝ) * lo ≤ m n ∧ m n ≤ (n : ℝ) * hi)
    (hexp : ∀ n : ℕ, |m n - (n : ℝ) * θ| ≤ D * scale n) : lo ≤ θ ∧ θ ≤ hi := by
  have hsc := scale_div_tendsto
  have hlim : Tendsto (fun n : ℕ => D * (scale n / (n : ℝ))) atTop (𝓝 (D * 0)) :=
    hsc.const_mul D
  rw [mul_zero] at hlim
  constructor
  · have hf : Tendsto (fun n : ℕ => lo - D * (scale n / (n : ℝ))) atTop (𝓝 (lo - 0)) :=
      tendsto_const_nhds.sub hlim
    rw [sub_zero] at hf
    refine le_of_tendsto hf ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := (abs_le.1 (hexp n)).2
    have h2 := (hm n).1
    have : lo - θ ≤ D * (scale n / (n : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hnR]
      nlinarith
    linarith
  · have hf : Tendsto (fun n : ℕ => hi + D * (scale n / (n : ℝ))) atTop (𝓝 (hi + 0)) :=
      tendsto_const_nhds.add hlim
    rw [add_zero] at hf
    refine ge_of_tendsto hf ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := (abs_le.1 (hexp n)).1
    have h2 := (hm n).2
    have : θ - hi ≤ D * (scale n / (n : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hnR]
      nlinarith
    linarith

/-- **Positive jump rate.** For the `tickLaw` walk on a table with a genuine neighbour at every
type, no loops and at least half the labels unused, any `θ` with the mean expansion
`|E C_n - n θ| ≤ D n^0.06` satisfies `a/M ≤ θ ≤ 1/2`. -/
theorem rate_bounds_of_expansion {G I L : Type*} [AddCommGroup G] [Fintype I] [Fintype L]
    [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table G I L)
    (hT : PositiveRateTable T) (a : ℝ≥0∞) (ha : a ≤ 1) (o : I) (θ D : ℝ)
    (hexp : ∀ n : ℕ, |meanCount T (tickLaw I L a ha) o n - (n : ℝ) * θ| ≤ D * scale n) :
    a.toReal / Fintype.card L ≤ θ ∧ θ ≤ 1 / 2 :=
  rate_between
    (meanCount_rate_bounds T (tickLaw I L a ha) o _ _ (jump_prob_bounds T hT a ha)) hexp

/-- **Export.** For `a > 0` the inverse-clock limit of `jump_clock_inverse_limit` holds for the
actual proposal walk, with `θ ∈ [a/M, 1/2]`; `θ` is the constant of `jump_clock_limit`. -/
theorem jump_clock_inverse_limit_tickLaw {G I L : Type*} [AddCommGroup G] [Fintype I] [Fintype L]
    [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table G I L)
    (hT : PositiveRateTable T) (a : ℝ≥0∞) (ha : a ≤ 1) (ha0 : a ≠ 0) (o : I) (C : ℝ)
    (hC0 : 0 ≤ C) (hC : ClockSplice T (tickLaw I L a ha) o C) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Rows I L)
    (hX : ∀ k, Measurable (X k))
    (hlaw : ∀ n, P.map (fun ω (k : Fin n) => X k ω) = words (tickLaw I L a ha) n) :
    ∃ θ : ℝ, a.toReal / Fintype.card L ≤ θ ∧ θ ≤ 1 / 2 ∧ 0 < θ ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => countAt T o X n ω / (n : ℝ)) atTop (𝓝 θ)) ∧
      ∀ᵐ ω ∂P, ∀ T' ε : ℝ, 0 ≤ T' → 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ t ∈ Set.Icc (0 : ℝ) T',
          |(invClock (fun n => countAt T o X n ω) ⌊(n : ℝ) * t⌋₊ : ℝ) / n - t / θ| ≤ ε := by
  obtain ⟨θ, D, -, hmean, -, hlim⟩ :=
    jump_clock_limit (T := T) (ν := tickLaw I L a ha) (o := o) (P := P) (X := X) C hC0 hC hX hlaw
  obtain ⟨hlo, hhi⟩ := rate_bounds_of_expansion T hT a ha o θ D hmean
  have hapos : 0 < a.toReal :=
    ENNReal.toReal_pos ha0 (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
  have hMpos : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hθ : 0 < θ := lt_of_lt_of_le (div_pos hapos hMpos) hlo
  exact ⟨θ, hlo, hhi, hθ, hlim,
    jump_clock_inverse_limit (T := T) (o := o) (P := P) (X := X) θ hθ hlim⟩

#print axioms jump_prob_bounds
#print axioms meanCount_succ
#print axioms meanCount_rate_bounds
#print axioms rate_bounds_of_expansion
#print axioms jump_clock_inverse_limit_tickLaw

end ORRW.Theorem11.JumpClock
