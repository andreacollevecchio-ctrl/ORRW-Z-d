import BrownianAnnulusLaw

/-!
# Measurability for the stopped radial identity (`DynkinAnnulus`)

`DynkinAnnulus d Ω` (in `BrownianAnnulusLaw.lean`) asks, for a standard Brownian motion `B`,
`0 < a < ‖x‖ < b`, the exit time `τ` of the annulus and `h(y) = ‖y‖^(2-d)`:

1. the inner-first event is measurable;
2. `ω ↦ h(x + B_{τ∧N})` is a.e. strongly measurable, for every natural `N`;
3. `E h(x + B_{τ∧N}) = h(x)` for every natural `N`.

## What is proved here (items 1 and 2)
* `testTimes`, `exists_test_close`: the countable set `ℚ ∩ [0,u] ∪ {u}` is dense in `[0,u]` for
  continuous functions.
* `exitBy_eq`: for a continuous path, `{∃ t ∈ [0,u], exit at t} = {∀ n, ∃ s ∈ testTimes u, f s > -1/(n+1)}`
  with `f t = max (a-‖x+B_t‖) (‖x+B_t‖-b)` (compactness of `[0,u]` for one inclusion).
* `measurableSet_exitBy`, `measurableSet_exits`, `measurable_exitTime`.
* `measurable_stoppedPosition`: `ω ↦ B_{τ∧N}(ω)` is measurable (joint measurability of a continuous
  adapted-measurable process).
* `measurableSet_innerFirst`: item 1.  `aestronglyMeasurable_stopped_radial`: item 2.
* `dynkinAnnulus_of_identity`: `DynkinAnnulus d Ω` follows from items 1–2 and the single remaining
  input `StoppedRadialIdentity d Ω` (item 3).

## What is NOT proved: item 3 (open dependency)
Item 3 is Dynkin's formula for the harmonic function `h` at the bounded stopping times `τ ∧ N`.  The
pinned mathlib has no Itô formula, no Laplacian of `‖y‖^(2-d)`, and no Brownian generator theorem.
The exact general statement that would discharge it is `BrownianStoppedGenerator` below (a `def`
of type `Prop`, used by no proof here): for `f ∈ C²` with bounded derivatives, and the same Brownian
data, `E f(x + B_σ) = f(x) + E ∫₀^σ (½ Δ f)(x + B_s) ds` for every stopping time `σ ≤ N`.  The
reduction from it to `StoppedRadialIdentity` is (a) a `C²` cutoff `f` equal to `h` on `{‖y‖ ≥ a/2}`,
(b) `Δ h = 0` on `y ≠ 0` for `d ≥ 3`, (c) the path stays in `{a < ‖x+B_s‖ < b}` before `τ`
(`path_facts`).  Those three steps are not done here, so item 3 remains open.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical BigOperators ENNReal NNReal InnerProductSpace

namespace ORRW.Theorem11.Coupling
open PathMaximum

/-! ## 1. A countable set of test times -/

/-- Rationals in `[0,u]`, together with the endpoint. -/
def testTimes (u : ℝ) : Set ℝ := {t | ∃ q : ℚ, (q:ℝ)=t ∧ 0≤t ∧ t≤u} ∪ {u}

theorem testTimes_countable (u : ℝ) : (testTimes u).Countable := by
  have sub : {t : ℝ | ∃ q : ℚ, (q:ℝ)=t ∧ 0≤t ∧ t≤u} ⊆ Set.range (fun q : ℚ => (q:ℝ)) := by
    rintro t ⟨q,rfl,_⟩
    exact ⟨q,rfl⟩
  exact ((Set.countable_range _).mono sub).union (Set.countable_singleton u)

theorem testTimes_subset {u : ℝ} (hu : 0≤u) : testTimes u⊆Icc 0 u := by
  rintro t (⟨q,rfl,h0,h1⟩ | rfl)
  · exact ⟨h0,h1⟩
  · exact ⟨hu,le_rfl⟩

/-- A continuous function is approximated from below at any point of `[0,u]` along `testTimes u`. -/
theorem exists_test_close {g : ℝ → ℝ} (hg : Continuous g) {u t : ℝ} (_hu : 0≤u) (ht : t∈Icc 0 u)
    {ε : ℝ} (hε : 0<ε) : ∃ s∈testTimes u, g t-ε<g s := by
  rcases ht.2.eq_or_lt with h | h
  · exact ⟨u,Or.inr rfl,by rw [h]; linarith⟩
  · have ev : ∀ᶠ s in 𝓝 t, g t-ε<g s :=
      (hg.tendsto t).eventually (lt_mem_nhds (sub_lt_self _ hε))
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.1 ev
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (lt_min (by linarith : t<t+δ) h)
    have hqu : (q:ℝ)≤u := (hq2.trans_le (min_le_right _ _)).le
    have hqd : (q:ℝ)<t+δ := hq2.trans_le (min_le_left _ _)
    refine ⟨q,Or.inl ⟨q,rfl,by linarith [ht.1],hqu⟩,hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-! ## 2. The exit event, measurably -/

section Meas

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `f t ω ≥ 0` exactly when `‖x + B_t‖ ≤ a` or `b ≤ ‖x + B_t‖`. -/
noncomputable def exitFn (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  max (a-‖x+B t ω‖) (‖x+B t ω‖-b)

omit [MeasurableSpace Ω] in
theorem exitFn_nonneg_iff (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ) (t : ℝ) (ω : Ω) :
    0≤exitFn B x a b t ω ↔ (‖x+B t ω‖≤a ∨ b≤‖x+B t ω‖) := by
  unfold exitFn
  rw [le_max_iff, sub_nonneg, sub_nonneg]

omit [MeasurableSpace Ω] in
theorem exitFn_continuous (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ) (ω : Ω)
    (hc : Continuous (fun t => B t ω)) : Continuous (fun t => exitFn B x a b t ω) := by
  unfold exitFn
  have hφ : Continuous (fun t => ‖x+B t ω‖) := (continuous_const.add hc).norm
  exact (continuous_const.sub hφ).max (hφ.sub continuous_const)

theorem exitFn_measurable (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ)
    (mb : ∀ t, Measurable (B t)) (t : ℝ) : Measurable (exitFn B x a b t) := by
  unfold exitFn
  have hφ : Measurable (fun ω => ‖x+B t ω‖) := (measurable_const.add (mb t)).norm
  exact (measurable_const.sub hφ).max (hφ.sub measurable_const)

omit [MeasurableSpace Ω] in
/-- Exit by time `u`, in terms of countably many test times. -/
theorem exitBy_eq (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ) (cts : ∀ ω, Continuous (fun t => B t ω))
    {u : ℝ} (hu : 0≤u) :
    {ω | ∃ t∈Icc (0:ℝ) u, 0≤exitFn B x a b t ω} =
      {ω | ∀ n : ℕ, ∃ s∈testTimes u, -(1/((n:ℝ)+1))<exitFn B x a b s ω} := by
  ext ω
  simp only [mem_setOf_eq]
  have hf := exitFn_continuous B x a b ω (cts ω)
  constructor
  · rintro ⟨t,ht,h0⟩ n
    obtain ⟨s,hs,hlt⟩ := exists_test_close hf hu ht (show (0:ℝ)<1/((n:ℝ)+1) by positivity)
    exact ⟨s,hs,by linarith⟩
  · intro h
    obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) u).Nonempty from ⟨0,le_rfl,hu⟩)
      hf.continuousOn
    refine ⟨t,ht,?_⟩
    by_contra neg
    push_neg at neg
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (neg_pos.2 neg)
    obtain ⟨s,hs,hlt⟩ := h n
    have key : exitFn B x a b s ω≤exitFn B x a b t ω :=
      isMaxOn_iff.1 hmax s (testTimes_subset hu hs)
    linarith

theorem measurableSet_exitBy (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ)
    (cts : ∀ ω, Continuous (fun t => B t ω)) (mb : ∀ t, Measurable (B t)) {u : ℝ} (hu : 0≤u) :
    MeasurableSet {ω | ∃ t∈Icc (0:ℝ) u, 0≤exitFn B x a b t ω} := by
  rw [exitBy_eq B x a b cts hu]
  have eq : {ω | ∀ n : ℕ, ∃ s∈testTimes u, -(1/((n:ℝ)+1))<exitFn B x a b s ω} =
      ⋂ n : ℕ, ⋃ s∈testTimes u, {ω | -(1/((n:ℝ)+1))<exitFn B x a b s ω} := by
    ext ω
    simp
  rw [eq]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion (testTimes_countable u) fun s _ =>
    measurableSet_lt measurable_const (exitFn_measurable B x a b mb s)

/-- The event that the path ever leaves the closed-annulus interior. -/
theorem measurableSet_exits (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ)
    (cts : ∀ ω, Continuous (fun t => B t ω)) (mb : ∀ t, Measurable (B t)) :
    MeasurableSet {ω | (exitSet B x a b ω).Nonempty} := by
  have eq : {ω | (exitSet B x a b ω).Nonempty} =
      ⋃ N : ℕ, {ω | ∃ t∈Icc (0:ℝ) (N:ℝ), 0≤exitFn B x a b t ω} := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨t,ht0,hex⟩
      obtain ⟨N,hN⟩ := exists_nat_ge t
      exact ⟨N,t,⟨ht0,hN⟩,(exitFn_nonneg_iff B x a b t ω).2 hex⟩
    · rintro ⟨N,t,ht,h0⟩
      exact ⟨t,ht.1,(exitFn_nonneg_iff B x a b t ω).1 h0⟩
  rw [eq]
  exact MeasurableSet.iUnion fun N => measurableSet_exitBy B x a b cts mb (Nat.cast_nonneg N)

theorem measurable_exitTime (B : ℝ → Ω → Cell d) (x : Cell d) {a b : ℝ}
    (zero : ∀ ω, B 0 ω=0) (cts : ∀ ω, Continuous (fun t => B t ω)) (mb : ∀ t, Measurable (B t))
    (hax : a<‖x‖) (hxb : ‖x‖<b) : Measurable (exitTime B x a b) := by
  refine measurable_of_Iic fun u => ?_
  have nonneg (ω : Ω) : 0≤exitTime B x a b ω := Real.sInf_nonneg fun t ht => ht.1
  by_cases hu : 0≤u
  · have eq : exitTime B x a b ⁻¹' Iic u =
        {ω | ∃ t∈Icc (0:ℝ) u, 0≤exitFn B x a b t ω} ∪ {ω | (exitSet B x a b ω).Nonempty}ᶜ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_union, mem_setOf_eq, mem_compl_iff]
      constructor
      · intro h
        by_cases hne : (exitSet B x a b ω).Nonempty
        · left
          have hmem := (path_facts B x ω (cts ω) (zero ω) hax hxb hne).2.1
          exact ⟨exitTime B x a b ω,⟨nonneg ω,h⟩,(exitFn_nonneg_iff B x a b _ ω).2 hmem.2⟩
        · right; exact hne
      · rintro (⟨t,ht,h0⟩ | hne)
        · have hbdd : BddBelow (exitSet B x a b ω) := ⟨0,fun s hs => hs.1⟩
          exact (csInf_le hbdd ⟨ht.1,(exitFn_nonneg_iff B x a b t ω).1 h0⟩).trans ht.2
        · have : exitSet B x a b ω=∅ := Set.not_nonempty_iff_eq_empty.1 hne
          unfold exitTime
          rw [this, Real.sInf_empty]
          exact hu
    rw [eq]
    exact (measurableSet_exitBy B x a b cts mb hu).union (measurableSet_exits B x a b cts mb).compl
  · have eq : exitTime B x a b ⁻¹' Iic u=∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.1 hu) (nonneg ω)
    rw [eq]
    exact MeasurableSet.empty

/-- The stopped position `B_{τ∧N}` is a measurable function of the sample point. -/
theorem measurable_stoppedPosition (B : ℝ → Ω → Cell d) (x : Cell d) {a b : ℝ}
    (zero : ∀ ω, B 0 ω=0) (cts : ∀ ω, Continuous (fun t => B t ω)) (mb : ∀ t, Measurable (B t))
    (hax : a<‖x‖) (hxb : ‖x‖<b) (N : ℝ) :
    Measurable (fun ω => B (min (exitTime B x a b ω) N) ω) := by
  have joint : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable cts mb
  have τm := measurable_exitTime B x zero cts mb hax hxb
  exact joint.comp ((τm.min measurable_const).prodMk measurable_id)

theorem measurableSet_innerFirst (B : ℝ → Ω → Cell d) (x : Cell d) {a b : ℝ}
    (zero : ∀ ω, B 0 ω=0) (cts : ∀ ω, Continuous (fun t => B t ω)) (mb : ∀ t, Measurable (B t))
    (hax : a<‖x‖) (hxb : ‖x‖<b) : MeasurableSet {ω | InnerFirst B x a b ω} := by
  have hab : a<b := hax.trans hxb
  have joint : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable cts mb
  have τm := measurable_exitTime B x zero cts mb hax hxb
  have pos : Measurable (fun ω => B (exitTime B x a b ω) ω) :=
    joint.comp (τm.prodMk measurable_id)
  have hit : MeasurableSet {ω | ‖x+B (exitTime B x a b ω) ω‖=a} :=
    measurableSet_eq_fun (measurable_const.add pos).norm measurable_const
  have eq : {ω | InnerFirst B x a b ω} =
      {ω | (exitSet B x a b ω).Nonempty} ∩ {ω | ‖x+B (exitTime B x a b ω) ω‖=a} := by
    ext ω
    simp only [mem_setOf_eq, mem_inter_iff]
    constructor
    · intro h
      have hne : (exitSet B x a b ω).Nonempty := by
        obtain ⟨t,ht0,hta,_⟩ := h
        exact ⟨t,ht0,Or.inl hta⟩
      exact ⟨hne,(innerFirst_iff B x ω (cts ω) (zero ω) hax hxb hab hne).1 h⟩
    · rintro ⟨hne,h⟩
      exact (innerFirst_iff B x ω (cts ω) (zero ω) hax hxb hab hne).2 h
  rw [eq]
  exact (measurableSet_exits B x a b cts mb).inter hit

theorem aestronglyMeasurable_stopped_radial {P : Measure Ω} (B : ℝ → Ω → Cell d) (x : Cell d)
    {a b : ℝ} (zero : ∀ ω, B 0 ω=0) (cts : ∀ ω, Continuous (fun t => B t ω))
    (mb : ∀ t, Measurable (B t)) (hax : a<‖x‖) (hxb : ‖x‖<b) (N : ℕ) :
    AEStronglyMeasurable (fun ω => hrad d (x+B (min (exitTime B x a b ω) N) ω)) P := by
  have pos := measurable_stoppedPosition B x zero cts mb hax hxb (N:ℝ)
  have hm : Measurable (fun y : Cell d => hrad d y) := by
    unfold hrad
    exact (measurable_norm.inv).pow_const _
  exact (hm.comp (measurable_const.add pos)).aestronglyMeasurable

end Meas

/-! ## 3. The remaining input and the reduction -/

/-- **Open input (item 3).**  `E h(x + B_{τ∧N}) = h(x)`, for the Brownian data of `DynkinAnnulus`. -/
def StoppedRadialIdentity (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] : Prop :=
  ∀ (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → Cell d),
    (∀ ω, B 0 ω=0) → (∀ ω, Continuous (fun t => B t ω)) → (∀ t, Measurable (B t)) →
    IndependentIncrements P B →
    (∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t → P.map (fun ω => ⟪u,B t ω-B s ω⟫_ℝ)=
      gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*⟨‖u‖^2,sq_nonneg _⟩)) →
    ∀ (x : Cell d) (a b : ℝ), 0<a → a<‖x‖ → ‖x‖<b →
      ∀ N : ℕ, ∫ ω, hrad d (x+B (min (exitTime B x a b ω) N) ω) ∂P=hrad d x

/-- **Open general theorem** (not used by any proof here): the stopped generator identity for `C²`
functions with bounded derivatives, `Δ f = Σ_i ∂²f/∂e_i²`.  It would give `StoppedRadialIdentity`
via a `C²` cutoff of `h` and the harmonicity of `h` off the origin. -/
def BrownianStoppedGenerator (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] : Prop :=
  ∀ (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → Cell d)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›),
    (∀ ω, B 0 ω=0) → (∀ ω, Continuous (fun t => B t ω)) → (∀ t, Measurable[ℱ t] (B t)) →
    (∀ s t : ℝ, 0≤s → s≤t →
      Indep (ℱ s) (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) P) →
    (∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t → P.map (fun ω => ⟪u,B t ω-B s ω⟫_ℝ)=
      gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*⟨‖u‖^2,sq_nonneg _⟩)) →
    ∀ (f : Cell d → ℝ), ContDiff ℝ 2 f →
      (∃ C : ℝ, ∀ y, ‖fderiv ℝ f y‖≤C ∧ ‖iteratedFDeriv ℝ 2 f y‖≤C) →
      ∀ (x : Cell d) (σ : Ω → ℝ) (N : ℝ), (∀ ω, 0≤σ ω ∧ σ ω≤N) →
        (∀ t, MeasurableSet[ℱ t] {ω | σ ω≤t}) →
        ∫ ω, f (x+B (σ ω) ω) ∂P=f x+
          ∫ ω, (∫ s in (0:ℝ)..σ ω,
            (1/2:ℝ)*∑ i : Fin d, iteratedFDeriv ℝ 2 f (x+B s ω)
              ![EuclideanSpace.single i 1,EuclideanSpace.single i 1]) ∂P

/-- `DynkinAnnulus` from the single open input: items 1 and 2 are proved above. -/
theorem dynkinAnnulus_of_identity {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hid : StoppedRadialIdentity d Ω) : DynkinAnnulus d Ω := by
  intro P _ B zero cts mb ind inc x a b ha hax hxb
  exact ⟨measurableSet_innerFirst B x zero cts mb hax hxb,
    fun N => aestronglyMeasurable_stopped_radial B x zero cts mb hax hxb N,
    fun N => hid P B zero cts mb ind inc x a b ha hax hxb N⟩

/-- The annulus law for `d ≥ 3`, from the single open input. -/
theorem standardBrownianAnnulusLaw_of_identity {d : ℕ} (hd : 3≤d) (Ω : Type*)
    [MeasurableSpace Ω] (hid : StoppedRadialIdentity d Ω) : StandardBrownianAnnulusLaw d Ω :=
  standardBrownianAnnulusLaw_of_dynkin hd Ω (dynkinAnnulus_of_identity hid)

#print axioms measurable_exitTime
#print axioms measurableSet_innerFirst
#print axioms aestronglyMeasurable_stopped_radial
#print axioms dynkinAnnulus_of_identity
#print axioms standardBrownianAnnulusLaw_of_identity

end ORRW.Theorem11.Coupling
