import PeriodicProposalRealization
import Mathlib.Probability.ProductMeasure

/-!
# Separate interior and exterior row streams preserve the ORRW law

## Statement
Let `P` be the law of the auxiliary data `ω`, and `ξⁱⁿ, ξᵒᵘᵗ : ℕ → X` two independent i.i.d.
streams with law `ν` (here `X = Rows I L`, `ν = tickLaw I L a ha`).  A *selection rule*
`G n ⊆ Ω × (Fin n → X)` (measurable) says, from the auxiliary data and the `n` rows consumed so far,
that the next row is read from the interior stream; otherwise from the exterior stream.  The
position at tick `n` is a function of `ω` and the consumed rows only, so the choice is made *before*
the row of tick `n` is read, and the "observed past" is exactly the consumed rows.

* `state G n`: the state after `n` ticks: `(ω, consumed rows, unread interior stream, unread
  exterior stream)`.  Each step reads the head of the selected stream.
* `state_mp` (**the finite-prefix law**): `state G n` pushes `P ⊗ ν^∞ ⊗ ν^∞` to
  `P ⊗ ν^n ⊗ ν^∞ ⊗ ν^∞`: the consumed rows are i.i.d. `ν`, independent of `ω` and of the *unread*
  parts of both streams.  This is proved for every horizon `n` (including `n = 0`) and every
  measurable rule, so also for paths that never touch one of the streams (`G n = univ` or `∅`).
* `consumed_law`: `(ω, consumed rows)` has law `P ⊗ ν^n`.
* `driven_law_eq`: for any measurable `Φ : Ω × (Fin n → X) → Z` (states, marks, holds, re-entries of
  a driven record are such functions), `Φ(ω, consumed rows)` has the same law as `Φ(ω, first n rows
  of one ordinary i.i.d. sequence)`.  The rule `G` is general; nothing about the child controller of
  Task 59 is imported.
* `tick_driven_law_eq`, `PeriodicGraph.tick_driven_law_eq`: the specialization to `ν = tickLaw` and
  to the periodic construction of Task 53.

## Why only consumed rows are revealed
The one-step lemma `step_mp` is a *piecewise* measure-preserving map: on `G` read the head of the
interior stream, off `G` read the head of the exterior stream; both pieces preserve the selection
coordinate `(ω, consumed rows)`, hence the piecewise map preserves the measure
(`measurePreserving_piecewise`).  Revealing a whole exterior stream in advance (as in the conditioning
argument of Task 41) would make the selection rule depend on unread rows and destroy this argument.

## Remaining hypotheses
`P` and `ν` are probability measures; `G n` measurable.  Nothing else.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

namespace ORRW.Theorem11.JumpClock.Interleaving

open ProposalArrays

/-! ## 1. Head/tail splitting of an i.i.d. sequence -/

section HeadTail

variable {X : Type*} [MeasurableSpace X]

/-- `η ↦ (η 0, (η (i+1))ᵢ)`. -/
def headTail (η : ℕ → X) : X × (ℕ → X) := (η 0, fun i => η (i + 1))

/-- The inverse of `headTail`. -/
def consSeq (p : X × (ℕ → X)) : ℕ → X
  | 0 => p.1
  | j + 1 => p.2 j

omit [MeasurableSpace X] in
theorem headTail_consSeq (p : X × (ℕ → X)) : headTail (consSeq p) = p := rfl

theorem measurable_consSeq : Measurable (consSeq : X × (ℕ → X) → ℕ → X) := by
  refine measurable_pi_iff.2 (fun i => ?_)
  cases i with
  | zero => exact measurable_fst
  | succ j => exact (measurable_pi_apply j).comp measurable_snd

theorem measurable_headTail : Measurable (headTail : (ℕ → X) → X × (ℕ → X)) :=
  Measurable.prod (measurable_pi_apply 0) (measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1))

theorem prod_succ_split (s : Finset ℕ) (f : ℕ → ℝ≥0∞) :
    ∏ i ∈ s, f i = (if 0 ∈ s then f 0 else 1) *
      ∏ j ∈ s.preimage Nat.succ Nat.succ_injective.injOn, f (j + 1) := by
  have hs : (s.preimage Nat.succ Nat.succ_injective.injOn).image Nat.succ = s.erase 0 := by
    ext i
    cases i with
    | zero => simp
    | succ j => simp [Finset.mem_preimage]
  have h1 : ∏ j ∈ s.preimage Nat.succ Nat.succ_injective.injOn, f (j + 1) =
      ∏ i ∈ s.erase 0, f i := by
    rw [← hs, Finset.prod_image Nat.succ_injective.injOn]
  rw [h1]
  by_cases h0 : 0 ∈ s
  · rw [if_pos h0, Finset.mul_prod_erase s f h0]
  · rw [if_neg h0, one_mul, Finset.erase_eq_of_not_mem h0]

/-- `ν ⊗ ν^∞` is mapped by `consSeq` to `ν^∞`. -/
theorem map_consSeq (ν : Measure X) [IsProbabilityMeasure ν] :
    (ν.prod (Measure.infinitePi (fun _ : ℕ => ν))).map consSeq =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  refine Measure.eq_infinitePi (fun _ : ℕ => ν) (fun s t ht => ?_)
  rw [Measure.map_apply measurable_consSeq (MeasurableSet.pi s.countable_toSet ht)]
  have mt : ∀ j ∈ s.preimage Nat.succ Nat.succ_injective.injOn, MeasurableSet (t (j + 1)) :=
    fun j hj => ht (j + 1) (Finset.mem_preimage (f := Nat.succ) |>.mp hj)
  rw [prod_succ_split s (fun i => ν (t i))]
  by_cases h0 : 0 ∈ s
  · have e : consSeq ⁻¹' Set.pi (↑s) t =
        t 0 ×ˢ Set.pi (↑(s.preimage Nat.succ Nat.succ_injective.injOn)) (fun j => t (j + 1)) := by
      ext ⟨x, η⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod]
      constructor
      · intro h
        exact ⟨h 0 h0, fun j hj => h (j + 1) (Finset.mem_preimage (f := Nat.succ) |>.mp hj)⟩
      · rintro ⟨hx, hη⟩ i hi
        cases i with
        | zero => exact hx
        | succ j => exact hη j (Finset.mem_preimage (f := Nat.succ) |>.mpr hi)
    rw [e, Measure.prod_prod, Measure.infinitePi_pi (fun _ : ℕ => ν) mt, if_pos h0]
  · have e : consSeq ⁻¹' Set.pi (↑s) t =
        Set.univ ×ˢ Set.pi (↑(s.preimage Nat.succ Nat.succ_injective.injOn))
          (fun j => t (j + 1)) := by
      ext ⟨x, η⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        true_and]
      constructor
      · intro h j hj
        exact h (j + 1) (Finset.mem_preimage (f := Nat.succ) |>.mp hj)
      · intro hη i hi
        cases i with
        | zero => exact absurd hi h0
        | succ j => exact hη j (Finset.mem_preimage (f := Nat.succ) |>.mpr hi)
    rw [e, Measure.prod_prod, Measure.infinitePi_pi (fun _ : ℕ => ν) mt, if_neg h0,
      measure_univ, one_mul]

/-- **Head/tail splitting**: `η ↦ (η 0, tail η)` sends `ν^∞` to `ν ⊗ ν^∞`. -/
theorem measurePreserving_headTail (ν : Measure X) [IsProbabilityMeasure ν] :
    MeasurePreserving (headTail : (ℕ → X) → X × (ℕ → X)) (Measure.infinitePi (fun _ : ℕ => ν))
      (ν.prod (Measure.infinitePi (fun _ : ℕ => ν))) := by
  refine ⟨measurable_headTail, ?_⟩
  have h := map_consSeq ν
  calc (Measure.infinitePi (fun _ : ℕ => ν)).map headTail
      = ((ν.prod (Measure.infinitePi (fun _ : ℕ => ν))).map consSeq).map headTail := by rw [h]
    _ = (ν.prod (Measure.infinitePi (fun _ : ℕ => ν))).map (headTail ∘ consSeq) :=
        Measure.map_map measurable_headTail measurable_consSeq
    _ = ν.prod (Measure.infinitePi (fun _ : ℕ => ν)) := by
        rw [show (headTail ∘ consSeq : X × (ℕ → X) → X × (ℕ → X)) = id from
          funext headTail_consSeq]
        exact Measure.map_id

/-! ### Appending a row to a finite history -/

/-- Append `x` to a history. -/
def snocM {n : ℕ} (h : Fin n → X) (x : X) : Fin (n + 1) → X :=
  Fin.snoc (α := fun _ => X) h x

omit [MeasurableSpace X] in
theorem snocM_castSucc {n : ℕ} (h : Fin n → X) (x : X) (i : Fin n) :
    snocM h x i.castSucc = h i := by
  simp [snocM]

omit [MeasurableSpace X] in
theorem snocM_init {n : ℕ} (h : Fin n → X) (x : X) :
    (fun i : Fin n => snocM h x i.castSucc) = h :=
  funext (snocM_castSucc h x)

theorem measurable_snocM (n : ℕ) : Measurable (fun p : (Fin n → X) × X => snocM p.1 p.2) := by
  refine measurable_pi_iff.2 (fun i => ?_)
  refine Fin.lastCases (motive := fun i => Measurable fun p : (Fin n → X) × X => snocM p.1 p.2 i)
    ?_ (fun j => ?_) i
  · simp only [snocM, Fin.snoc_last]
    exact measurable_snd
  · simp only [snocM, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- `ν^n ⊗ ν` is mapped by appending to `ν^{n+1}`. -/
theorem map_snocM (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ) :
    ((Measure.pi (fun _ : Fin n => ν)).prod ν).map (fun p => snocM p.1 p.2) =
      Measure.pi (fun _ : Fin (n + 1) => ν) := by
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply (measurable_snocM n) (MeasurableSet.univ_pi hs)]
  have e : (fun p : (Fin n → X) × X => snocM p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun i : Fin n => s i.castSucc) ×ˢ s (Fin.last n) := by
    ext ⟨h, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    rw [Fin.forall_fin_succ']
    simp [snocM]
  rw [e, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

end HeadTail

/-! ## 2. A piecewise measure-preserving map -/

section Piecewise

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Two measure-preserving maps that both preserve a selection coordinate (`f ⁻¹' G' = G`,
`g ⁻¹' G' = G`) glue along `G` to a measure-preserving map. -/
theorem measurePreserving_piecewise {μ : Measure α} {ν : Measure β} {f g : α → β} {G : Set α}
    {G' : Set β} (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g μ ν)
    (hG : MeasurableSet G) (hG' : MeasurableSet G') (hfG : f ⁻¹' G' = G) (hgG : g ⁻¹' G' = G) :
    MeasurePreserving (G.piecewise f g) μ ν := by
  have hmeas : Measurable (G.piecewise f g) := Measurable.piecewise hG hf.measurable hg.measurable
  refine ⟨hmeas, ?_⟩
  ext B hB
  rw [Measure.map_apply hmeas hB]
  have hf' : ∀ z, f z ∈ G' ↔ z ∈ G := fun z => Set.ext_iff.1 hfG z
  have hg' : ∀ z, g z ∈ G' ↔ z ∈ G := fun z => Set.ext_iff.1 hgG z
  have e1 : G.piecewise f g ⁻¹' B ∩ G = f ⁻¹' (B ∩ G') := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rw [Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ h2] at h1
      exact ⟨h1, (hf' z).2 h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : z ∈ G := (hf' z).1 h2
      refine ⟨?_, h3⟩
      rw [Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ h3]
      exact h1
  have e2 : G.piecewise f g ⁻¹' B \ G = g ⁻¹' (B \ G') := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rw [Set.mem_preimage, Set.piecewise_eq_of_not_mem _ _ _ h2] at h1
      exact ⟨h1, fun h => h2 ((hg' z).1 h)⟩
    · rintro ⟨h1, h2⟩
      have h3 : z ∉ G := fun h => h2 ((hg' z).2 h)
      refine ⟨?_, h3⟩
      rw [Set.mem_preimage, Set.piecewise_eq_of_not_mem _ _ _ h3]
      exact h1
  rw [← measure_inter_add_diff (G.piecewise f g ⁻¹' B) hG, e1, e2,
    hf.measure_preimage (hB.inter hG').nullMeasurableSet,
    hg.measure_preimage (hB.diff hG').nullMeasurableSet, measure_inter_add_diff B hG']

end Piecewise

/-! ## 3. The interleaved simulation -/

section Interleave

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The state after `n` ticks: auxiliary data, the `n` consumed rows, the unread interior stream,
the unread exterior stream. -/
abbrev St (Ω X : Type*) (n : ℕ) := Ω × (Fin n → X) × (ℕ → X) × (ℕ → X)

/-- Read the head of the interior stream. -/
def stepIn (n : ℕ) (z : St Ω X n) : St Ω X (n + 1) :=
  (z.1, snocM z.2.1 (z.2.2.1 0), fun i => z.2.2.1 (i + 1), z.2.2.2)

/-- Read the head of the exterior stream. -/
def stepOut (n : ℕ) (z : St Ω X n) : St Ω X (n + 1) :=
  (z.1, snocM z.2.1 (z.2.2.2 0), z.2.2.1, fun i => z.2.2.2 (i + 1))

/-- Exchange the two streams. -/
def swapSt (n : ℕ) (z : St Ω X n) : St Ω X n := (z.1, z.2.1, z.2.2.2, z.2.2.1)

/-- Selection rule: `(ω, h) ∈ G n` means that, after the consumed rows `h`, the next row is read
from the interior stream. -/
noncomputable def step (G : ∀ n, Set (Ω × (Fin n → X))) (n : ℕ) : St Ω X n → St Ω X (n + 1) :=
  Set.piecewise {z : St Ω X n | (z.1, z.2.1) ∈ G n} (stepIn n) (stepOut n)

/-- The interleaved simulation: the state after `n` ticks from `(ω, ξⁱⁿ, ξᵒᵘᵗ)`. -/
noncomputable def state (G : ∀ n, Set (Ω × (Fin n → X))) :
    (n : ℕ) → Ω × (ℕ → X) × (ℕ → X) → St Ω X n
  | 0, z => (z.1, fun i => i.elim0, z.2.1, z.2.2)
  | n + 1, z => step G n (state G n z)

/-- The chronological sequence of the first `n` consumed rows. -/
noncomputable def hist (G : ∀ n, Set (Ω × (Fin n → X))) (n : ℕ) (z : Ω × (ℕ → X) × (ℕ → X)) :
    Fin n → X := (state G n z).2.1

omit [MeasurableSpace Ω] [MeasurableSpace X] in
/-- The consumed rows of `n + 1` ticks extend those of `n` ticks. -/
theorem hist_castSucc (G : ∀ n, Set (Ω × (Fin n → X))) (n : ℕ) (z : Ω × (ℕ → X) × (ℕ → X))
    (i : Fin n) : hist G (n + 1) z i.castSucc = hist G n z i := by
  show (step G n (state G n z)).2.1 i.castSucc = (state G n z).2.1 i
  unfold step
  by_cases h : (((state G n z).1, (state G n z).2.1) ∈ G n)
  · rw [Set.piecewise_eq_of_mem _ _ _ (show state G n z ∈ {z : St Ω X n | (z.1, z.2.1) ∈ G n}
      from h)]
    exact snocM_castSucc _ _ _
  · rw [Set.piecewise_eq_of_not_mem _ _ _ (show state G n z ∉ {z : St Ω X n | (z.1, z.2.1) ∈ G n}
      from h)]
    exact snocM_castSucc _ _ _

omit [MeasurableSpace Ω] [MeasurableSpace X] in
theorem state_aux (G : ∀ n, Set (Ω × (Fin n → X))) (n : ℕ) (z : Ω × (ℕ → X) × (ℕ → X)) :
    (state G n z).1 = z.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (step G n (state G n z)).1 = _
    unfold step
    by_cases h : ((state G n z).1, (state G n z).2.1) ∈ G n <;>
      simpa [Set.piecewise, h, stepIn, stepOut] using ih

variable (P : Measure Ω) (ν : Measure X)

/-- The law `P ⊗ ν^n ⊗ ν^∞ ⊗ ν^∞` of the state after `n` ticks. -/
noncomputable def lawSt [IsProbabilityMeasure ν] (n : ℕ) : Measure (St Ω X n) :=
  P.prod ((Measure.pi (fun _ : Fin n => ν)).prod
    ((Measure.infinitePi (fun _ : ℕ => ν)).prod (Measure.infinitePi (fun _ : ℕ => ν))))

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

theorem swapSt_mp (n : ℕ) : MeasurePreserving (swapSt (Ω := Ω) (X := X) n) (lawSt P ν n)
    (lawSt P ν n) :=
  (MeasurePreserving.id P).prod
    ((MeasurePreserving.id (Measure.pi (fun _ : Fin n => ν))).prod Measure.measurePreserving_swap)

/-- Reading the interior stream preserves the law. -/
theorem stepIn_mp (n : ℕ) :
    MeasurePreserving (stepIn (Ω := Ω) (X := X) n) (lawSt P ν n) (lawSt P ν (n + 1)) := by
  have hA : MeasurePreserving
      (fun z : St Ω X n => ((z.1, z.2.1, headTail z.2.2.1, z.2.2.2) :
        Ω × (Fin n → X) × ((X × (ℕ → X)) × (ℕ → X)))) (lawSt P ν n)
      (P.prod ((Measure.pi (fun _ : Fin n => ν)).prod
        ((ν.prod (Measure.infinitePi (fun _ : ℕ => ν))).prod
          (Measure.infinitePi (fun _ : ℕ => ν))))) :=
    (MeasurePreserving.id P).prod ((MeasurePreserving.id (Measure.pi (fun _ : Fin n => ν))).prod
      ((measurePreserving_headTail ν).prod (MeasurePreserving.id _)))
  have hB1 : MeasurePreserving
      (fun q : (Fin n → X) × ((X × (ℕ → X)) × (ℕ → X)) =>
        ((q.1, q.2.1.1, (q.2.1.2, q.2.2)) : (Fin n → X) × (X × ((ℕ → X) × (ℕ → X)))))
      ((Measure.pi (fun _ : Fin n => ν)).prod
        ((ν.prod (Measure.infinitePi (fun _ : ℕ => ν))).prod (Measure.infinitePi (fun _ : ℕ => ν))))
      ((Measure.pi (fun _ : Fin n => ν)).prod
        (ν.prod ((Measure.infinitePi (fun _ : ℕ => ν)).prod
          (Measure.infinitePi (fun _ : ℕ => ν))))) :=
    (MeasurePreserving.id (Measure.pi (fun _ : Fin n => ν))).prod
      (measurePreserving_prodAssoc ν (Measure.infinitePi (fun _ : ℕ => ν))
        (Measure.infinitePi (fun _ : ℕ => ν)))
  have hB2 : MeasurePreserving
      (fun q : (Fin n → X) × (X × ((ℕ → X) × (ℕ → X))) =>
        (((q.1, q.2.1), q.2.2) : ((Fin n → X) × X) × ((ℕ → X) × (ℕ → X))))
      ((Measure.pi (fun _ : Fin n => ν)).prod
        (ν.prod ((Measure.infinitePi (fun _ : ℕ => ν)).prod
          (Measure.infinitePi (fun _ : ℕ => ν)))))
      (((Measure.pi (fun _ : Fin n => ν)).prod ν).prod
        ((Measure.infinitePi (fun _ : ℕ => ν)).prod (Measure.infinitePi (fun _ : ℕ => ν)))) :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc (Measure.pi (fun _ : Fin n => ν)) ν
        ((Measure.infinitePi (fun _ : ℕ => ν)).prod (Measure.infinitePi (fun _ : ℕ => ν))))
  have hB : MeasurePreserving
      (fun z : Ω × (Fin n → X) × ((X × (ℕ → X)) × (ℕ → X)) =>
        ((z.1, (z.2.1, z.2.2.1.1), (z.2.2.1.2, z.2.2.2)) :
          Ω × ((Fin n → X) × X) × ((ℕ → X) × (ℕ → X))))
      (P.prod ((Measure.pi (fun _ : Fin n => ν)).prod
        ((ν.prod (Measure.infinitePi (fun _ : ℕ => ν))).prod
          (Measure.infinitePi (fun _ : ℕ => ν)))))
      (P.prod (((Measure.pi (fun _ : Fin n => ν)).prod ν).prod
        ((Measure.infinitePi (fun _ : ℕ => ν)).prod (Measure.infinitePi (fun _ : ℕ => ν))))) :=
    (MeasurePreserving.id P).prod (hB2.comp hB1)
  have hC : MeasurePreserving
      (fun z : Ω × ((Fin n → X) × X) × ((ℕ → X) × (ℕ → X)) =>
        ((z.1, snocM z.2.1.1 z.2.1.2, z.2.2) : St Ω X (n + 1)))
      (P.prod (((Measure.pi (fun _ : Fin n => ν)).prod ν).prod
        ((Measure.infinitePi (fun _ : ℕ => ν)).prod (Measure.infinitePi (fun _ : ℕ => ν)))))
      (lawSt P ν (n + 1)) := by
    have hs : MeasurePreserving (fun p : (Fin n → X) × X => snocM p.1 p.2)
        ((Measure.pi (fun _ : Fin n => ν)).prod ν) (Measure.pi (fun _ : Fin (n + 1) => ν)) :=
      ⟨measurable_snocM n, map_snocM ν n⟩
    exact (MeasurePreserving.id P).prod
      (hs.prod (MeasurePreserving.id ((Measure.infinitePi (fun _ : ℕ => ν)).prod
        (Measure.infinitePi (fun _ : ℕ => ν)))))
  exact hC.comp (hB.comp hA)

/-- Reading the exterior stream preserves the law. -/
theorem stepOut_mp (n : ℕ) :
    MeasurePreserving (stepOut (Ω := Ω) (X := X) n) (lawSt P ν n) (lawSt P ν (n + 1)) := by
  have h := (swapSt_mp P ν (n + 1)).comp ((stepIn_mp P ν n).comp (swapSt_mp P ν n))
  exact h

theorem measurable_sel (G : ∀ n, Set (Ω × (Fin n → X))) (hG : ∀ n, MeasurableSet (G n)) (n : ℕ) :
    MeasurableSet {z : St Ω X n | (z.1, z.2.1) ∈ G n} := by
  have hm : Measurable (fun z : St Ω X n => (z.1, z.2.1)) :=
    Measurable.prod measurable_fst (measurable_fst.comp measurable_snd)
  exact hm (hG n)

theorem measurable_sel'(G : ∀ n, Set (Ω × (Fin n → X))) (hG : ∀ n, MeasurableSet (G n))
    (n : ℕ) :
    MeasurableSet {z : St Ω X (n + 1) | (z.1, fun i : Fin n => z.2.1 i.castSucc) ∈ G n} := by
  have hm : Measurable (fun z : St Ω X (n + 1) => (z.1, fun i : Fin n => z.2.1 i.castSucc)) :=
    Measurable.prod measurable_fst
      (measurable_pi_iff.2 fun i => (measurable_pi_apply i.castSucc).comp
        (measurable_fst.comp measurable_snd))
  exact hm (hG n)

/-- **One tick of the interleaved simulation preserves the law.** -/
theorem step_mp (G : ∀ n, Set (Ω × (Fin n → X))) (hG : ∀ n, MeasurableSet (G n)) (n : ℕ) :
    MeasurePreserving (step G n) (lawSt P ν n) (lawSt P ν (n + 1)) := by
  unfold step
  refine measurePreserving_piecewise (stepIn_mp P ν n) (stepOut_mp P ν n)
    (measurable_sel G hG n) (measurable_sel' G hG n) ?_ ?_
  · ext z
    show (z.1, fun i : Fin n => snocM z.2.1 (z.2.2.1 0) i.castSucc) ∈ G n ↔ (z.1, z.2.1) ∈ G n
    rw [snocM_init]
  · ext z
    show (z.1, fun i : Fin n => snocM z.2.1 (z.2.2.2 0) i.castSucc) ∈ G n ↔ (z.1, z.2.1) ∈ G n
    rw [snocM_init]

/-- The initial state. -/
theorem state_zero_mp (G : ∀ n, Set (Ω × (Fin n → X))) :
    MeasurePreserving (state G 0)
      (P.prod ((Measure.infinitePi (fun _ : ℕ => ν)).prod (Measure.infinitePi (fun _ : ℕ => ν))))
      (lawSt P ν 0) := by
  have hd : MeasurePreserving
      (fun r : (ℕ → X) × (ℕ → X) => (((fun i : Fin 0 => i.elim0) : Fin 0 → X), r))
      ((Measure.infinitePi (fun _ : ℕ => ν)).prod (Measure.infinitePi (fun _ : ℕ => ν)))
      ((Measure.pi (fun _ : Fin 0 => ν)).prod
        ((Measure.infinitePi (fun _ : ℕ => ν)).prod (Measure.infinitePi (fun _ : ℕ => ν)))) := by
    refine ⟨measurable_prodMk_left, ?_⟩
    rw [Measure.pi_of_empty (fun _ : Fin 0 => ν) (fun i => i.elim0), Measure.dirac_prod]
  exact (MeasurePreserving.id P).prod hd

/-- **The finite-prefix law, for every horizon and every measurable selection rule.**  After `n`
ticks of the interleaved simulation, the consumed rows are i.i.d. `ν`, independent of the auxiliary
data and of the unread parts of the two streams. -/
theorem state_mp (G : ∀ n, Set (Ω × (Fin n → X))) (hG : ∀ n, MeasurableSet (G n)) (n : ℕ) :
    MeasurePreserving (state G n)
      (P.prod ((Measure.infinitePi (fun _ : ℕ => ν)).prod (Measure.infinitePi (fun _ : ℕ => ν))))
      (lawSt P ν n) := by
  induction n with
  | zero => exact state_zero_mp P ν G
  | succ n ih => exact (step_mp P ν G hG n).comp ih

/-- `(ω, consumed rows)` has law `P ⊗ ν^n`: the consumed rows are i.i.d. and independent of `ω`. -/
theorem consumed_law (G : ∀ n, Set (Ω × (Fin n → X))) (hG : ∀ n, MeasurableSet (G n)) (n : ℕ) :
    (P.prod ((Measure.infinitePi (fun _ : ℕ => ν)).prod
        (Measure.infinitePi (fun _ : ℕ => ν)))).map (fun z => (z.1, hist G n z)) =
      P.prod (Measure.pi (fun _ : Fin n => ν)) := by
  have hfst : MeasurePreserving
      (Prod.fst : (Fin n → X) × ((ℕ → X) × (ℕ → X)) → (Fin n → X))
      ((Measure.pi (fun _ : Fin n => ν)).prod
        ((Measure.infinitePi (fun _ : ℕ => ν)).prod (Measure.infinitePi (fun _ : ℕ => ν))))
      (Measure.pi (fun _ : Fin n => ν)) := ⟨measurable_fst, by simp⟩
  have hq : MeasurePreserving (fun s : St Ω X n => (s.1, s.2.1)) (lawSt P ν n)
      (P.prod (Measure.pi (fun _ : Fin n => ν))) :=
    (MeasurePreserving.id P).prod hfst
  simpa only [Function.comp_def, state_aux, hist] using (hq.comp (state_mp P ν G hG n)).map_eq

/-- Paths that use only the interior stream (`G n = univ`) are covered. -/
theorem consumed_law_interior_only (n : ℕ) :
    (P.prod ((Measure.infinitePi (fun _ : ℕ => ν)).prod
        (Measure.infinitePi (fun _ : ℕ => ν)))).map
        (fun z => (z.1, hist (fun n => (Set.univ : Set (Ω × (Fin n → X)))) n z)) =
      P.prod (Measure.pi (fun _ : Fin n => ν)) :=
  consumed_law P ν _ (fun _ => MeasurableSet.univ) n

/-- Paths that use only the exterior stream (`G n = ∅`) are covered. -/
theorem consumed_law_exterior_only (n : ℕ) :
    (P.prod ((Measure.infinitePi (fun _ : ℕ => ν)).prod
        (Measure.infinitePi (fun _ : ℕ => ν)))).map
        (fun z => (z.1, hist (fun n => (∅ : Set (Ω × (Fin n → X)))) n z)) =
      P.prod (Measure.pi (fun _ : Fin n => ν)) :=
  consumed_law P ν _ (fun _ => MeasurableSet.empty) n

/-- **Equality in law of driven records.**  Let `Φ` be a measurable function of the auxiliary data
and the first `n` rows (a state, the marks, the holds, the re-entry times, ... of the driven record).
Its law along the interleaved simulation equals its law along one ordinary i.i.d. proposal
sequence. -/
theorem driven_law_eq {Z : Type*} [MeasurableSpace Z] (G : ∀ n, Set (Ω × (Fin n → X)))
    (hG : ∀ n, MeasurableSet (G n)) (n : ℕ) {Φ : Ω × (Fin n → X) → Z} (hΦ : Measurable Φ) :
    (P.prod ((Measure.infinitePi (fun _ : ℕ => ν)).prod
        (Measure.infinitePi (fun _ : ℕ => ν)))).map (fun z => Φ (z.1, hist G n z)) =
      (P.prod (Measure.infinitePi (fun _ : ℕ => ν))).map
        (fun z => Φ (z.1, fun i : Fin n => z.2 i)) := by
  have hq : Measurable (fun s : St Ω X n => (s.1, s.2.1)) :=
    Measurable.prod measurable_fst (measurable_fst.comp measurable_snd)
  have hmeas : Measurable (fun z : Ω × (ℕ → X) × (ℕ → X) => (z.1, hist G n z)) :=
    by simpa only [Function.comp_def, state_aux, hist] using hq.comp (state_mp P ν G hG n).measurable
  have hL : (P.prod ((Measure.infinitePi (fun _ : ℕ => ν)).prod
        (Measure.infinitePi (fun _ : ℕ => ν)))).map (fun z => Φ (z.1, hist G n z)) =
      (P.prod (Measure.pi (fun _ : Fin n => ν))).map Φ := by
    rw [← consumed_law P ν G hG n, Measure.map_map hΦ hmeas]
    rfl
  have htrunc : Measurable (fun (ω : ℕ → X) (k : Fin n) => ω k) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply (k : ℕ))
  have hR : (P.prod (Measure.infinitePi (fun _ : ℕ => ν))).map
        (fun z => Φ (z.1, fun i : Fin n => z.2 i)) =
      (P.prod (Measure.pi (fun _ : Fin n => ν))).map Φ := by
    have hc : MeasurePreserving (fun (ω : ℕ → X) (k : Fin n) => ω k)
        (Measure.infinitePi (fun _ : ℕ => ν)) (Measure.pi (fun _ : Fin n => ν)) :=
      ⟨htrunc, coordinate_law ν n⟩
    have hmp : MeasurePreserving (fun z : Ω × (ℕ → X) => (z.1, fun i : Fin n => z.2 i))
        (P.prod (Measure.infinitePi (fun _ : ℕ => ν))) (P.prod (Measure.pi (fun _ : Fin n => ν))) :=
      (MeasurePreserving.id P).prod hc
    rw [← hmp.map_eq, Measure.map_map hΦ hmp.measurable]
    rfl
  rw [hL, hR]

end Interleave

/-! ## 4. The ORRW proposal law -/

section Tick

variable {I L : Type*} [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
  {Ω : Type*} [MeasurableSpace Ω]

/-- **Interleaving with `tickLaw`.**  With `ν = tickLaw I L a ha` (independent rows, uniform label,
Bernoulli(a) acceptance bit), the chronological rows consumed from two independent `tickLaw`
streams, selected by a measurable rule on `(ω, consumed rows)`, drive any measurable record with the
same law as the ordinary i.i.d. proposal sequence `Measure.infinitePi (fun _ => tickLaw I L a ha)`. -/
theorem tick_driven_law_eq (P : Measure Ω) [IsProbabilityMeasure P] (a : ℝ≥0∞) (ha : a ≤ 1)
    {Z : Type*} [MeasurableSpace Z] (G : ∀ n, Set (Ω × (Fin n → Rows I L)))
    (hG : ∀ n, MeasurableSet (G n)) (n : ℕ) {Φ : Ω × (Fin n → Rows I L) → Z} (hΦ : Measurable Φ) :
    (P.prod ((Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha)).prod
        (Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha)))).map
        (fun z => Φ (z.1, hist G n z)) =
      (P.prod (Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha))).map
        (fun z => Φ (z.1, fun i : Fin n => z.2 i)) :=
  driven_law_eq P (tickLaw I L a ha) G hG n hΦ

/-- The consumed `tickLaw` rows are i.i.d. `tickLaw`, independent of the auxiliary data. -/
theorem tick_consumed_law (P : Measure Ω) [IsProbabilityMeasure P] (a : ℝ≥0∞) (ha : a ≤ 1)
    (G : ∀ n, Set (Ω × (Fin n → Rows I L))) (hG : ∀ n, MeasurableSet (G n)) (n : ℕ) :
    (P.prod ((Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha)).prod
        (Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha)))).map
        (fun z => (z.1, hist G n z)) =
      P.prod (Measure.pi (fun _ : Fin n => tickLaw I L a ha)) :=
  consumed_law P (tickLaw I L a ha) G hG n

end Tick

/-- **The periodic construction (Task 53).**  For the manuscript's graph with `M = 2Δ` labels, the
interleaved simulation from two independent `tickLaw` streams has, for every measurable record `Φ` of
`(ω, consumed rows)`, the same law as the record driven by the single i.i.d. sequence used in
`jump_clock_graph_limit`. -/
theorem graph_tick_driven_law_eq {G₀ I : Type*} [AddCommGroup G₀] [Fintype I] [Nonempty I]
    (Γ : PeriodicGraph G₀ I) [NeZero (2 * Γ.Δ)] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a : ℝ≥0∞) (ha : a ≤ 1) {Z : Type*}
    [MeasurableSpace Z] (G : ∀ n, Set (Ω × (Fin n → Rows I (Fin (2 * Γ.Δ)))))
    (hG : ∀ n, MeasurableSet (G n)) (n : ℕ) {Φ : Ω × (Fin n → Rows I (Fin (2 * Γ.Δ))) → Z}
    (hΦ : Measurable Φ) :
    (P.prod ((Measure.infinitePi (fun _ : ℕ => tickLaw I (Fin (2 * Γ.Δ)) a ha)).prod
        (Measure.infinitePi (fun _ : ℕ => tickLaw I (Fin (2 * Γ.Δ)) a ha)))).map
        (fun z => Φ (z.1, hist G n z)) =
      (P.prod (Measure.infinitePi (fun _ : ℕ => tickLaw I (Fin (2 * Γ.Δ)) a ha))).map
        (fun z => Φ (z.1, fun i : Fin n => z.2 i)) :=
  tick_driven_law_eq P a ha G hG n hΦ

#print axioms ORRW.Theorem11.JumpClock.Interleaving.map_consSeq
#print axioms ORRW.Theorem11.JumpClock.Interleaving.measurePreserving_headTail
#print axioms ORRW.Theorem11.JumpClock.Interleaving.map_snocM
#print axioms ORRW.Theorem11.JumpClock.Interleaving.measurePreserving_piecewise
#print axioms ORRW.Theorem11.JumpClock.Interleaving.step_mp
#print axioms ORRW.Theorem11.JumpClock.Interleaving.state_mp
#print axioms ORRW.Theorem11.JumpClock.Interleaving.consumed_law
#print axioms ORRW.Theorem11.JumpClock.Interleaving.driven_law_eq
#print axioms ORRW.Theorem11.JumpClock.Interleaving.tick_driven_law_eq
#print axioms ORRW.Theorem11.JumpClock.Interleaving.graph_tick_driven_law_eq

end ORRW.Theorem11.JumpClock.Interleaving
