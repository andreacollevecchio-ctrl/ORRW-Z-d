/-
  Task 60.  The stopped Brownian comparison (`LogOccupationInputs.cmp`) for the actual padded policy record.
  UNCHECKED: not compiled.

  What is proved here (everything except the one marked-to-fresh estimate `PolicyOffsetRetry`):
  * history transport: `occupationStop (fun s w => policyHist R w s) σ` is a `ProposalStoppingRule`,
    `observedAt` for `policyHist` is `stoppedProposalHistory`, and on an atom the policy state, its type
    and its marks are constant (`atom_take_eq`);
  * padding: `restrictWord`, `map_cond_restrictWord` (the conditional law of the padded word on the lifted
    atom projects back to the conditional law on the original atom) and `padded_fresh_coupling`
    (the stopped Brownian coupling for `σ w + m > M`, fresh walk of any start type `i₀`);
  * the policy follows ordinary ticks inside the child ball (`policyAt_append_run`, `policyPath_eq_run`)
    and hence `Y v (s+j) - Y v s = pos + recordedOffset` (`policyPath_sub_eq`);
  * one `OccupationBrownian` law for all starts and window lengths (`occupationBrownianOf`, fixed
    reference horizon `n = 4R²`, rate `horizonForm T ν G.root n`);
  * `policy_stoppedComparison_of_offsetRetry`: `StoppedOccupationComparison` on the concrete policy
    process from `PolicyOffsetRetry`, and `cmp_of_offsetRetry`, the use at the `cmp` field.
  The open input is `PolicyOffsetRetry` (see its docstring).
-/
import PolicyLogOccupation
import StoppedCouplingAtType
import RecordedComparisonFailure
import BrownianRealization

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators InnerProductSpace

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
open ORRW.ParentWindowLocal (WindowInputs)

universe uRef

/-! ## 1. Padding: restriction of a longer word to its first `M` rows -/

/-- The first `M` rows of a word with `M' ≥ M` rows. -/
def restrictWord {A : Type*} {M M' : ℕ} (hM : M ≤ M') (u : Fin M' → A) : Fin M → A :=
  fun k => u (Fin.castLE hM k)

theorem ofFn_restrictWord_take {A : Type*} {M M' : ℕ} (hM : M ≤ M') (u : Fin M' → A) (k : ℕ)
    (hk : k ≤ M) :
    (List.ofFn (restrictWord hM u)).take k = (List.ofFn u).take k := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
    omega
  · intro i hi hi'
    simp only [List.getElem_take, List.getElem_ofFn, restrictWord]
    all_goals rfl

theorem restrictWord_measurePreserving {I L : Type*} [MeasurableSpace L] (ν : Measure (Rows I L))
    [IsProbabilityMeasure ν] {M M' : ℕ} (hM : M ≤ M') :
    MeasurePreserving (restrictWord (A := Rows I L) hM) (words ν M') (words ν M) :=
  selectRows ν ⟨Fin.castLE hM, Fin.castLE_injective hM⟩

/-- **Projection back to the original conditional law.**  Conditioning the longer word on the lifted
atom and keeping its first `M` rows gives the conditional law on the atom. -/
theorem map_cond_restrictWord {I L : Type*} [MeasurableSpace L] (ν : Measure (Rows I L))
    [IsProbabilityMeasure ν] {M M' : ℕ} (hM : M ≤ M') (E : Set (Fin M → Rows I L))
    (hE : MeasurableSet E) :
    (ProbabilityTheory.cond (words ν M') (restrictWord hM ⁻¹' E)).map (restrictWord hM) =
      ProbabilityTheory.cond (words ν M) E := by
  have mp := restrictWord_measurePreserving ν hM
  have pre : ∀ X : Set (Fin M → Rows I L), MeasurableSet X →
      (words ν M') (restrictWord hM ⁻¹' X) = (words ν M) X := by
    intro X hX
    rw [← Measure.map_apply mp.measurable hX, mp.map_eq]
  ext B hB
  rw [Measure.map_apply mp.measurable hB, ProbabilityTheory.cond_apply (mp.measurable hE),
    ProbabilityTheory.cond_apply hE, ← Set.preimage_inter, pre E hE, pre (E ∩ B) (hE.inter hB)]

theorem pos_suffix_le {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (s : I) {M : ℕ}
    (v : Fin M → Rows I L) (b m : ℕ) (fit : b + m ≤ M) (j : ℕ) (hj : j ≤ m) :
    pos T s (List.ofFn (proposalSuffix b m fit v)) j = pos T s ((List.ofFn v).drop b) j := by
  unfold pos
  have h := suffix_take v b m fit
  have h2 : (List.ofFn (proposalSuffix b m fit v)).take j = ((List.ofFn v).drop b).take j := by
    have h3 := congrArg (List.take j) h
    rw [List.take_take, List.take_take, min_eq_left hj] at h3
    exact h3.symm
  rw [h2]

theorem pos_drop_restrict {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i₀ : I) {M M' : ℕ}
    (hM : M ≤ M') (u : Fin M' → Rows I L) (s j : ℕ) (h : s + j ≤ M) :
    pos T i₀ ((List.ofFn (restrictWord hM u)).drop s) j = pos T i₀ ((List.ofFn u).drop s) j := by
  unfold pos
  have e : ((List.ofFn (restrictWord hM u)).drop s).take j = ((List.ofFn u).drop s).take j := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro k hk hk'
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, restrictWord]
      all_goals rfl
  rw [e]

/-- The exceptional set of a fresh walk against a Brownian path: some tick `j ≤ m` with `s + j ≤ M`
at which the two are further than `m^0.49` apart. -/
def freshBad {X : Type*} (δ : X → ℕ → ℝ) (m s M : ℕ) : Set X :=
  ⋃ (j : ℕ) (_ : j ≤ m ∧ s + j ≤ M), {p | (m : ℝ) ^ (0.49 : ℝ) < δ p j}

/-- **`stoppedBrownianCoupling` with the unread rows padded.**  Same atom, same conditional law,
fresh walk from an arbitrary type `i₀`, but only `σ w ≤ M` rows are required to exist: the word
is extended by `m` rows, coupled there (`stoppedBrownianCoupling_atType`), and projected back to the first
`M` rows with `map_cond_restrictWord`.  The Brownian side is the fixed `P`, `U` of the realization. -/
theorem padded_fresh_coupling {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m → ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ N, m ≤ N →
      Splices T (tickLaw I L a ha) N →
      ∀ (M : ℕ) (σ : (Fin M → Rows I L) → ℕ), ProposalStoppingRule σ →
      ∀ (w : Fin M → Rows I L), σ w ≤ M → ∀ (i₀ : I),
      (words (tickLaw I L a ha) M)
        (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0 →
      ∀ (Ω : Type uRef) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (U : ℝ → Ω → (Fin N → Rows I L) → ℝ),
        (∀ z, U 0 z = 0) → (∀ z j, Continuous (fun t => U t z j)) → (∀ t, Measurable (U t)) →
        IndependentIncrements P U →
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P.map (fun z => U t z - U s z) =
          (standardNormals (Fin N → Rows I L)).map (fun w => Real.sqrt |t - s| • w)) →
        ∃ π : Measure ((Fin M → Rows I L) × Ω), IsProbabilityMeasure π ∧
          MeasurePreserving Prod.fst π (ProbabilityTheory.cond (words (tickLaw I L a ha) M)
            (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w})) ∧
          MeasurePreserving Prod.snd π P ∧
          MeasurableSet (freshBad (fun (p : (Fin M → Rows I L) × Ω) (j : ℕ) =>
            dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
              (weightedPath (words (tickLaw I L a ha) N)
                (centeredWord T (tickLaw I L a ha) G.root N) U (j : ℝ) p.2)) m (σ w) M) ∧
          π.real (freshBad (fun (p : (Fin M → Rows I L) × Ω) (j : ℕ) =>
            dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
              (weightedPath (words (tickLaw I L a ha) N)
                (centeredWord T (tickLaw I L a ha) G.root N) U (j : ℝ) p.2)) m (σ w) M)
            ≤ (m : ℝ) ^ (-15 : ℝ) := by
  classical
  obtain ⟨m₀, couple⟩ := stoppedBrownianCoupling_atType (I := I) (L := L) (F := F) G
  refine ⟨m₀, ?_⟩
  intro m hm a ha weak N mN splice M σ hrule w hsM i₀ hpos Ω _ _ _ P _ U hU0 hcont hobs hind hlaw
  haveI : Nonempty (Rows I L) := ⟨fun _ => (Classical.arbitrary L, false)⟩
  have hM : M ≤ M + m := Nat.le_add_right M m
  have hmp : MeasurePreserving (restrictWord (A := Rows I L) hM) (words (tickLaw I L a ha) (M + m))
      (words (tickLaw I L a ha) M) := restrictWord_measurePreserving _ hM
  -- the lifted stopping rule and an extension of `w`
  have hrule' : ProposalStoppingRule (fun u : Fin (M + m) → Rows I L => σ (restrictWord hM u)) :=
    fun u v huv => hrule (restrictWord hM u) (restrictWord hM v)
      (fun j hj => huv (Fin.castLE hM j) hj)
  let w₀ : Fin (M + m) → Rows I L :=
    fun k => if h : k.val < M then w ⟨k.val, h⟩ else Classical.arbitrary (Rows I L)
  have hext : restrictWord hM w₀ = w := by
    funext k
    simp [restrictWord, w₀]
  have hσw₀ : σ (restrictWord hM w₀) = σ w := by rw [hext]
  have e0 : (List.ofFn w₀).take (σ w) = (List.ofFn w).take (σ w) := by
    have h1 := (ofFn_restrictWord_take hM w₀ (σ w) hsM).symm
    rw [hext] at h1
    exact h1
  have hatom : stoppedProposalHistory (fun u : Fin (M + m) → Rows I L => σ (restrictWord hM u)) ⁻¹'
        {stoppedProposalHistory (fun u : Fin (M + m) → Rows I L => σ (restrictWord hM u)) w₀} =
      restrictWord hM ⁻¹' (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) := by
    ext u
    show (σ (restrictWord hM u), (List.ofFn u).take (σ (restrictWord hM u))) =
        (σ (restrictWord hM w₀), (List.ofFn w₀).take (σ (restrictWord hM w₀))) ↔
      (σ (restrictWord hM u), (List.ofFn (restrictWord hM u)).take (σ (restrictWord hM u))) =
        (σ w, (List.ofFn w).take (σ w))
    rw [hσw₀, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1] at h2 ⊢
      rw [ofFn_restrictWord_take hM u (σ w) hsM, h2, e0]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1] at h2 ⊢
      rw [← ofFn_restrictWord_take hM u (σ w) hsM, h2, e0]
  have hEm : MeasurableSet (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) :=
    (Set.to_countable _).measurableSet
  have hpos' : (words (tickLaw I L a ha) (M + m))
      (stoppedProposalHistory (fun u : Fin (M + m) → Rows I L => σ (restrictWord hM u)) ⁻¹'
        {stoppedProposalHistory (fun u : Fin (M + m) → Rows I L => σ (restrictWord hM u)) w₀}) ≠ 0 := by
    rw [hatom, ← Measure.map_apply hmp.measurable hEm, hmp.map_eq]
    exact hpos
  have fit : σ (restrictWord hM w₀) + m ≤ M + m := by
    rw [hσw₀]
    omega
  obtain ⟨π₀, prob, hsnd, hPm, _, _, _, _, _, _, fail⟩ :=
    couple m hm a ha weak N mN splice (M + m) (fun u => σ (restrictWord hM u)) hrule' w₀ fit i₀
      hpos' Ω P U hU0 hcont hobs hind hlaw
  haveI : IsProbabilityMeasure π₀ := prob
  rw [hatom] at hsnd
  have hρ : Measurable (restrictWord (A := Rows I L) hM) := hmp.measurable
  let g : ((((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω) ×
      (Fin (M + m) → Rows I L)) → (Fin M → Rows I L) × Ω :=
    fun z => (restrictWord hM z.2, z.1.2)
  have hg : Measurable g :=
    (hρ.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  have specs := brownianFromStandard (words (tickLaw I L a ha) N)
    (centeredWord T (tickLaw I L a ha) G.root N) P U hobs hcont hlaw
  have hS : MeasurableSet (freshBad (fun (p : (Fin M → Rows I L) × Ω) (j : ℕ) =>
      dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
        (weightedPath (words (tickLaw I L a ha) N)
          (centeredWord T (tickLaw I L a ha) G.root N) U (j : ℝ) p.2)) m (σ w) M) := by
    unfold freshBad
    refine MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => ?_))
    have h1 : Measurable (fun p : (Fin M → Rows I L) × Ω =>
        pos T i₀ ((List.ofFn p.1).drop (σ w)) j) :=
      (measurable_of_countable (fun v : Fin M → Rows I L =>
        pos T i₀ ((List.ofFn v).drop (σ w)) j)).comp measurable_fst
    have h2 : Measurable (fun p : (Fin M → Rows I L) × Ω =>
        weightedPath (words (tickLaw I L a ha) N)
          (centeredWord T (tickLaw I L a ha) G.root N) U (j : ℝ) p.2) :=
      (specs.2.1 (j : ℝ)).comp measurable_snd
    exact measurableSet_lt measurable_const (h1.dist h2)
  refine ⟨π₀.map g, ?_, ?_, ?_, hS, ?_⟩
  · exact ⟨by rw [Measure.map_apply hg MeasurableSet.univ]; simp⟩
  · refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_map measurable_fst hg]
    have e : (Prod.fst ∘ g) = restrictWord hM ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map hρ measurable_snd, hsnd.map_eq,
      map_cond_restrictWord _ hM _ hEm]
  · refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd hg]
    exact hPm.map_eq
  · have e : (π₀.map g).real (freshBad (fun (p : (Fin M → Rows I L) × Ω) (j : ℕ) =>
          dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
            (weightedPath (words (tickLaw I L a ha) N)
              (centeredWord T (tickLaw I L a ha) G.root N) U (j : ℝ) p.2)) m (σ w) M) =
        π₀.real (g ⁻¹' freshBad (fun (p : (Fin M → Rows I L) × Ω) (j : ℕ) =>
          dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
            (weightedPath (words (tickLaw I L a ha) N)
              (centeredWord T (tickLaw I L a ha) G.root N) U (j : ℝ) p.2)) m (σ w) M) := by
      rw [Measure.real, Measure.real, Measure.map_apply hg hS]
    rw [e]
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) fail
    intro z hz
    have hz2 : g z ∈ freshBad (fun (p : (Fin M → Rows I L) × Ω) (j : ℕ) =>
        dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
          (weightedPath (words (tickLaw I L a ha) N)
            (centeredWord T (tickLaw I L a ha) G.root N) U (j : ℝ) p.2)) m (σ w) M := hz
    unfold freshBad at hz2
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop] at hz2
    obtain ⟨j, ⟨hjm, hjM⟩, hlt⟩ := hz2
    have hlt' : (m : ℝ) ^ (0.49 : ℝ) <
        dist (pos T i₀ ((List.ofFn (restrictWord hM z.2)).drop (σ w)) j)
          (weightedPath (words (tickLaw I L a ha) N)
            (centeredWord T (tickLaw I L a ha) G.root N) U (j : ℝ) z.1.2) := hlt
    refine ⟨(j : ℝ), ⟨Nat.cast_nonneg j, by exact_mod_cast hjm⟩, ?_⟩
    change (m : ℝ) ^ (0.49 : ℝ) < ‖proposalPath T i₀
      (proposalSuffix (σ (restrictWord hM w₀)) m fit z.2) (j : ℝ) -
        weightedPath (words (tickLaw I L a ha) N)
          (centeredWord T (tickLaw I L a ha) G.root N) U (j : ℝ) z.1.2‖
    rw [← dist_eq_norm, proposalPath_natCast, pos_suffix_le T i₀ z.2 _ m fit j hjm, hσw₀,
      ← pos_drop_restrict T i₀ hM z.2 (σ w) j hjM]
    exact hlt'

/-! ## 2. Histories and atoms of the policy word -/

theorem stoppingRule_of_policyOccupationStop {I L : Type*} {N : ℕ} (R : ℕ)
    (σ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
    (h : occupationStop (fun s w => policyHist R w s) σ) : ProposalStoppingRule σ := by
  intro w v hv
  apply h w v
  show (List.ofFn w).take (σ w) = (List.ofFn v).take (σ w)
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
  · intro k hk hk'
    simp only [List.length_take, List.length_ofFn] at hk
    have hk2 : k < σ w := by omega
    simp only [List.getElem_take, List.getElem_ofFn]
    exact hv ⟨k, by omega⟩ hk2

theorem observedAt_policyHist {I L : Type*} {N : ℕ} (R : ℕ)
    (σ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ) :
    observedAt (fun s w => policyHist R w s) σ = stoppedProposalHistory σ := rfl

/-- On a history atom the stopping tick and the first `σ w` rows are those of `w`; hence the policy
state at the stopping tick (position, type and marks) is the same for every word of the atom. -/
theorem atom_take_eq {A : Type*} {M : ℕ} (σ : (Fin M → A) → ℕ) {w v : Fin M → A}
    (h : v ∈ stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) :
    σ v = σ w ∧ (List.ofFn v).take (σ w) = (List.ofFn w).take (σ w) := by
  have h' : stoppedProposalHistory σ v = stoppedProposalHistory σ w := h
  have h1 : σ v = σ w := congrArg Prod.fst h'
  refine ⟨h1, ?_⟩
  have h2 : (List.ofFn v).take (σ v) = (List.ofFn w).take (σ w) := congrArg Prod.snd h'
  rwa [h1] at h2

/-! ## 3. While landings stay in the child ball the policy is the ordinary marked run -/

theorem run_snoc {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (s : Cell d × I × Marks (Cell d) I)
    (q : List (Rows I L)) (r : Rows I L) : run T s (q ++ [r]) = tick T r (run T s q) := by
  simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The policy follows ordinary ticks.**  If every policy position along `p ++ q.take k`, `k < q.length`,
lies within `ρ` of the centre `c`, and one step moves at most `Jt` with `ρ + Jt ≤ 4R`, then each landing
is in the child ball `closedBall c (4R)`, so `policyAt_step` applies at every tick and the policy state after
`p ++ q` is the ordinary marked run of `q` from the state after `p` (marks included). -/
theorem policyAt_append_run {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I) (R N : ℕ)
    (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C) (Jt ρ : ℝ)
    (hJ : ∀ (r : Rows I L) z, dist (tick T r z).1 z.1 ≤ Jt) (hρ : ρ + Jt ≤ 4 * (R : ℝ))
    (p : List (Rows I L)) :
    ∀ q : List (Rows I L),
      (∀ k < q.length, dist (policyAt policy (p ++ q.take k)).1.1 c ≤ ρ) →
      (policyAt policy (p ++ q)).1 = run T (policyAt policy p).1 q := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro _
    simp [run]
  | append_singleton q r ih =>
    intro hq
    have hq' : ∀ k < q.length, dist (policyAt policy (p ++ q.take k)).1.1 c ≤ ρ := by
      intro k hk
      have h := hq k (by simp only [List.length_append, List.length_singleton]; omega)
      rwa [List.take_append_of_le_length hk.le] at h
    have e := ih hq'
    have hlast : dist (policyAt policy (p ++ q)).1.1 c ≤ ρ := by
      have h := hq q.length (by simp)
      rwa [List.take_append_of_le_length le_rfl, List.take_length] at h
    have hland : (tick T r (policyAt policy (p ++ q)).1).1 ∈ Metric.closedBall c (4 * (R : ℝ)) := by
      rw [Metric.mem_closedBall]
      calc dist (tick T r (policyAt policy (p ++ q)).1).1 c
          ≤ dist (tick T r (policyAt policy (p ++ q)).1).1 (policyAt policy (p ++ q)).1.1 +
              dist (policyAt policy (p ++ q)).1.1 c := dist_triangle _ _ _
        _ ≤ Jt + ρ := add_le_add (hJ _ _) hlast
        _ ≤ 4 * (R : ℝ) := by linarith
    have step := policyAt_step (freshSetup T (Metric.closedBall c (4 * (R : ℝ)))) _ _ policy
      (p ++ q) r hland
    have e2 : (policyAt policy (p ++ (q ++ [r]))).1 = tick T r (run T (policyAt policy p).1 q) := by
      rw [← List.append_assoc]
      exact step.trans (congrArg (tick T r) e)
    rw [e2, run_snoc]

/-- The record of the policy at tick `s + j` is the ordinary run of the next `j` rows from the policy
state at tick `s`, provided the record stays in `closedBall 0 ρ` at the ticks `s, …, s + j - 1`. -/
theorem policyPath_eq_run {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I) (R N : ℕ)
    (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C) (Jt ρ : ℝ)
    (hJ : ∀ (r : Rows I L) z, dist (tick T r z).1 z.1 ≤ Jt) (hρ : ρ + Jt ≤ 4 * (R : ℝ))
    (v : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) (s j : ℕ)
    (hj : ∀ k < j, ‖policyPath T i R N c C policy v (s + k)‖ ≤ ρ) :
    policyPath T i R N c C policy v (s + j) =
      (run T (policyAt policy ((List.ofFn v).take s)).1
        (((List.ofFn v).drop s).take j)).1 - c := by
  have key := policyAt_append_run T i R N c C policy Jt ρ hJ hρ ((List.ofFn v).take s)
    (((List.ofFn v).drop s).take j) (by
      intro k hk
      simp only [List.length_take, List.length_drop, List.length_ofFn] at hk
      have hk' : k < j := by omega
      have h1 := hj k hk'
      have e1 : (List.ofFn v).take s ++ (((List.ofFn v).drop s).take j).take k =
          (List.ofFn v).take (s + k) := by
        rw [List.take_take, min_eq_left hk'.le, ← List.take_add]
      rw [e1]
      unfold policyPath at h1
      rwa [← dist_eq_norm] at h1)
  unfold policyPath
  rw [List.take_add, key]

/-- **The displacement of the policy record from tick `s` is the fresh displacement plus the marked offset.**
With `s₀` the policy state after `s` rows and `q = (ofFn v).drop s`:
`Y (s+j) - (Y s + pos T s₀.type q j) = recordedOffset T s₀ q j`. -/
theorem policyPath_sub_eq {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I) (R N : ℕ)
    (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C) (Jt ρ : ℝ)
    (hJ : ∀ (r : Rows I L) z, dist (tick T r z).1 z.1 ≤ Jt) (hρ : ρ + Jt ≤ 4 * (R : ℝ))
    (v : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) (s j : ℕ)
    (hj : ∀ k < j, ‖policyPath T i R N c C policy v (s + k)‖ ≤ ρ) :
    dist (policyPath T i R N c C policy v (s + j))
      (policyPath T i R N c C policy v s +
        pos T (policyAt policy ((List.ofFn v).take s)).1.2.1 ((List.ofFn v).drop s) j) =
    ‖recordedOffset T (policyAt policy ((List.ofFn v).take s)).1 ((List.ofFn v).drop s) j‖ := by
  rw [policyPath_eq_run T i R N c C policy Jt ρ hJ hρ v s j hj, dist_eq_norm]
  unfold recordedOffset policyPath
  congr 1
  abel

/-! ## 4. One Brownian law for all starts and window lengths -/

/-- **The `OccupationBrownian` of the comparison.**  It is the horizon Brownian motion
`weightedPath (words ν n) (centeredWord T ν G.root n) U` at one reference horizon `n` on the probability
space `(Ω₀, P)` of a standard realization; the covariance is the single form `horizonForm T ν G.root n`.
Every stopped coupling of `padded_fresh_coupling` (any start, any `m ≤ n`) has this very `P` as its
Brownian marginal and this very `weightedPath` as its Brownian side, so `B.law` and `B.path` do not
depend on the start `σ` or on `m`.  The spectrum `0.9 ‖u‖² ≤ horizonForm ≤ 1.1 ‖u‖²` is the hypothesis `spec`
(`periodicHorizonSpectrum` proves it in whitened coordinates under the splice hypotheses). -/
noncomputable def occupationBrownianOf {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (n : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) (hP : IsProbabilityMeasure P)
    (U : ℝ → Ω₀ → (Fin n → Rows I L) → ℝ) (hU0 : ∀ z, U 0 z = 0)
    (hcont : ∀ z j, Continuous (fun t => U t z j)) (hobs : ∀ t, Measurable (U t))
    (hind : IndependentIncrements P U)
    (hlaw : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P.map (fun z => U t z - U s z) =
      (standardNormals (Fin n → Rows I L)).map (fun w => Real.sqrt |t - s| • w))
    (spec : ∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤ (horizonForm T ν G.root n u : ℝ) ∧
      (horizonForm T ν G.root n u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) :
    OccupationBrownian d Ω₀ := by
  haveI := hP
  have specs := brownianFromStandard (words ν n) (centeredWord T ν G.root n) P U hobs hcont hlaw
  exact
  { law := P
    probability := hP
    path := fun t z => weightedPath (words ν n) (centeredWord T ν G.root n) U t z
    rate := horizonForm T ν G.root n
    spectrum := spec
    zero := fun z => by
      simp only [weightedPath, gaussianCopy, hU0 z, Pi.zero_apply, mul_zero, zero_smul,
        Finset.sum_const_zero]
    continuousPath := fun z => specs.1 z
    measurablePath := fun t => specs.2.1 t
    independent := by
      intro n' t mono non
      have a := (hind n' t mono non).comp
        (fun _ => gaussianCopy (words ν n) (centeredWord T ν G.root n)) (fun _ => measurableCopy ..)
      change iIndepFun (fun (j : Fin n') (z : Ω₀) =>
        gaussianCopy (words ν n) (centeredWord T ν G.root n)
          (U (t (j.val + 1)) z - U (t j.val) z)) P at a
      simpa only [copySub, weightedPath] using a
    gaussian := fun u s t hs ht => specs.2.2.1 u s t hs ht }

/-! ## 5. The reduction of `cmp` to the marked-to-fresh offset estimate -/

/-- **The open obligation.**  The marked-to-fresh retry estimate for the policy process at an observed atom.
For every history-stopping start `σ` allowed by `occupationStop`, every `w` with `σ w < Tstop w` and
`Y w (σ w) ∈ region`, every atom of positive mass and every `m ∈ [r², 4R²]`, there is a set `D` of
conditional mass at most `m^{-100}` outside which, for all `v` of the atom, the marked policy record from the policy
state at tick `σ w` (marks included) stays within `m^0.05` of the fresh walk of the same type driven by the
same rows, up to the first tick that is not strictly inside `region` before `σ w + j ≤ Tstop v`.
`recordedOffset` is the marked displacement minus the fresh displacement, as in `recorded_atom_probability`. -/
def PolicyOffsetRetry {d : ℕ} {I L : Type*} [MeasurableSpace L] (T : Table (Cell d) I L) (i : I)
    (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
    (ν : Measure (Rows I L))
    (Tstop : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ) (region : Set (Cell d))
    (r : ℕ) : Prop :=
  ∀ σ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ,
    occupationStop (fun s w => policyHist R w s) σ →
    ∀ w, σ w < Tstop w → policyPath T i R N c C policy w (σ w) ∈ region →
      (words ν (N + 1 + (hScale (R : ℝ) + 1)))
        (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0 →
      ∀ m : ℕ, r ^ 2 ≤ m → m ≤ 4 * R ^ 2 →
        ∃ D : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L),
          (ProbabilityTheory.cond (words ν (N + 1 + (hScale (R : ℝ) + 1)))
            (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w})).real D ≤
              (m : ℝ) ^ (-100 : ℝ) ∧
          ∀ v ∈ stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}, v ∉ D →
            ∀ j ≤ m, σ w + j ≤ Tstop v →
              (∀ k < j, policyPath T i R N c C policy v (σ w + k) ∈ region) →
              ‖recordedOffset T (policyAt policy ((List.ofFn w).take (σ w))).1
                  ((List.ofFn v).drop (σ w)) j‖ ≤ (m : ℝ) ^ (0.05 : ℝ)

/-- The two error budgets with the conditional retry mass `m^{-100}`. -/
theorem occupationComparisonScales100 : ∀ᶠ m : ℕ in Filter.atTop,
    (m : ℝ) ^ (0.05 : ℝ) + (m : ℝ) ^ (0.49 : ℝ) ≤ (m : ℝ) ^ (0.492 : ℝ) ∧
    (m : ℝ) ^ (-100 : ℝ) + (m : ℝ) ^ (-15 : ℝ) ≤ (m : ℝ) ^ (-6 : ℝ) := by
  have growth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.002)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [growth.eventually_ge_atTop 2, Filter.eventually_ge_atTop 2] with m grow m2
  change (2 : ℝ) ≤ (m : ℝ) ^ (0.002 : ℝ) at grow
  have two : (2 : ℝ) ≤ m := by exact_mod_cast m2
  have one : (1 : ℝ) ≤ m := by linarith
  have mp : 0 < (m : ℝ) := by linarith
  have mono (a b : ℝ) (h : a ≤ b) := Real.rpow_le_rpow_of_exponent_le one h
  constructor
  · rw [show (0.492 : ℝ) = 0.49 + 0.002 by norm_num, Real.rpow_add mp]
    linarith only [mono 0.05 0.49 (by norm_num),
      mul_le_mul_of_nonneg_left grow (Real.rpow_nonneg mp.le (0.49 : ℝ))]
  · have huge : (2 : ℝ) ≤ (m : ℝ) ^ (9 : ℝ) :=
      two.trans (by simpa only [Real.rpow_one] using mono 1 9 (by norm_num))
    rw [show (-6 : ℝ) = -15 + 9 by norm_num, Real.rpow_add mp]
    linarith only [mono (-100) (-15) (by norm_num),
      mul_le_mul_of_nonneg_left huge (Real.rpow_nonneg mp.le (-15 : ℝ))]

/-- **`StoppedOccupationComparison` on the concrete policy process from `PolicyOffsetRetry`.**
`∃ m₂` is `max m₀ m₁` of the stopped coupling and of the error budgets.  The Brownian side is built from a
standard realization at the reference horizon `4R²`; the coupling is `padded_fresh_coupling`; the policy
follows ordinary ticks (`policyPath_sub_eq`); the failure set is `fst ⁻¹' (D ∪ Eᶜ) ∪ freshBad`. -/
theorem policy_stoppedComparison_of_offsetRetry {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L]
    [Nonempty L] [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₂ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
      ∀ (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
        (Tstop : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
        (_hTstop : ∀ v, Tstop v ≤ N + 2) (region : Set (Cell d)) (ρ Jt : ℝ)
        (_hreg : ∀ y ∈ region, ‖y‖ ≤ ρ)
        (_hJ : ∀ (r : Rows I L) z, dist (tick T r z).1 z.1 ≤ Jt) (_hρ : ρ + Jt ≤ 4 * (R : ℝ))
        (r : ℕ), m₂ ≤ r ^ 2 →
        Splices T (tickLaw I L a ha) (4 * R ^ 2) →
        (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤
            (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ∧
          (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
        PolicyOffsetRetry T i R N c C policy (tickLaw I L a ha) Tstop region r →
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
          StoppedOccupationComparison
            (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
            (fun s w => policyHist R w s) (policyPath T i R N c C policy) Tstop region r R B := by
  classical
  obtain ⟨m₀, pcouple⟩ := padded_fresh_coupling (I := I) (L := L) (F := F) G
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.1 occupationComparisonScales100
  refine ⟨max m₀ m₁, ?_⟩
  intro a ha weak i R N c C policy Tstop hTstop region ρ Jt hreg hJ hρ r hr splice spec retry
  have hreal := Levy.standardRealizationAt_all I L (4 * R ^ 2)
  unfold StandardRealizationAt at hreal
  obtain ⟨Ω₀, mΩ, _, _, P, hP, U, hU0, hcont, hobs, hind, hlaw⟩ := hreal
  let B := occupationBrownianOf G (tickLaw I L a ha) (4 * R ^ 2) P hP U hU0 hcont hobs hind hlaw spec
  refine ⟨Ω₀, mΩ, B, ?_⟩
  unfold StoppedOccupationComparison
  intro σ hσ w hlt hmem _ hE m hrm hm4
  have hm₀ : m₀ ≤ m := (le_max_left _ _).trans (hr.trans hrm)
  have hm₁' : m₁ ≤ m := (le_max_right _ _).trans (hr.trans hrm)
  obtain ⟨herr, hmass⟩ := hm₁ m hm₁'
  have hrule := stoppingRule_of_policyOccupationStop R σ hσ
  have hsM : σ w ≤ N + 1 + (hScale (R : ℝ) + 1) := by
    have h1 := hTstop w
    omega
  let i₀ : I := (policyAt policy ((List.ofFn w).take (σ w))).1.2.1
  obtain ⟨π, prob, hfst, hsnd, hSm, hSr⟩ :=
    pcouple m hm₀ a ha weak (4 * R ^ 2) hm4 splice (N + 1 + (hScale (R : ℝ) + 1)) σ hrule w hsM i₀
      hE Ω₀ P U hU0 hcont hobs hind hlaw
  obtain ⟨D, hD, hclose⟩ := retry σ hσ w hlt hmem hE m hrm hm4
  haveI : IsProbabilityMeasure π := prob
  let Eset : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) :=
    stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}
  have hEm : MeasurableSet Eset := (Set.to_countable _).measurableSet
  let D' : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) := D ∪ Esetᶜ
  have hD'm : MeasurableSet D' := (Set.to_countable _).measurableSet
  have hcondE : (ProbabilityTheory.cond (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
      Eset).real Esetᶜ = 0 := by
    rw [Measure.real, ProbabilityTheory.cond_apply hEm]
    simp
  have hDmass : (ProbabilityTheory.cond (words (tickLaw I L a ha)
      (N + 1 + (hScale (R : ℝ) + 1))) Eset).real D' ≤ (m : ℝ) ^ (-100 : ℝ) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [hcondE, add_zero]
    exact hD
  refine ⟨π, prob, hfst, ?_, Prod.fst ⁻¹' D' ∪ freshBad (fun (p : (Fin (N + 1 + (hScale (R : ℝ) + 1)) →
      Rows I L) × Ω₀) (j : ℕ) => dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
        (weightedPath (words (tickLaw I L a ha) (4 * R ^ 2))
          (centeredWord T (tickLaw I L a ha) G.root (4 * R ^ 2)) U (j : ℝ) p.2)) m (σ w)
      (N + 1 + (hScale (R : ℝ) + 1)), ?_, ?_, ?_⟩
  · exact hsnd
  · exact (measurable_fst hD'm).union hSm
  · refine (measureReal_union_le _ _).trans ?_
    have h1 := measureReal_preimage_le_of_preserving hfst D'
    exact (add_le_add (h1.trans hDmass) hSr).trans hmass
  · intro p hp j hjm hjt hreg'
    have hp1 : p.1 ∉ D' := fun h => hp (Or.inl h)
    have hp2 : p ∉ freshBad (fun (p : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) × Ω₀)
        (j : ℕ) => dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
          (weightedPath (words (tickLaw I L a ha) (4 * R ^ 2))
            (centeredWord T (tickLaw I L a ha) G.root (4 * R ^ 2)) U (j : ℝ) p.2)) m (σ w)
        (N + 1 + (hScale (R : ℝ) + 1)) := fun h => hp (Or.inr h)
    have hvE : p.1 ∈ Eset := by
      by_contra h
      exact hp1 (Or.inr h)
    have hvD : p.1 ∉ D := fun h => hp1 (Or.inl h)
    have hjM : σ w + j ≤ N + 1 + (hScale (R : ℝ) + 1) := by
      have h1 := hTstop p.1
      omega
    -- the Brownian side
    have hbrown : dist (pos T i₀ ((List.ofFn p.1).drop (σ w)) j)
        (weightedPath (words (tickLaw I L a ha) (4 * R ^ 2))
          (centeredWord T (tickLaw I L a ha) G.root (4 * R ^ 2)) U (j : ℝ) p.2) ≤
        (m : ℝ) ^ (0.49 : ℝ) := by
      by_contra hlt'
      exact hp2 (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨⟨hjm, hjM⟩, not_le.1 hlt'⟩⟩)
    -- the marked side
    have hreg2 : ∀ k < j, ‖policyPath T i R N c C policy p.1 (σ w + k)‖ ≤ ρ :=
      fun k hk => hreg _ (hreg' k hk)
    have hoff := hclose p.1 hvE hvD j hjm hjt hreg'
    have htake := (atom_take_eq σ hvE).2
    have hsub := policyPath_sub_eq T i R N c C policy Jt ρ hJ hρ p.1 (σ w) j hreg2
    rw [htake] at hsub
    change dist (policyPath T i R N c C policy p.1 (σ w + j))
      (policyPath T i R N c C policy p.1 (σ w) +
        weightedPath (words (tickLaw I L a ha) (4 * R ^ 2))
          (centeredWord T (tickLaw I L a ha) G.root (4 * R ^ 2)) U (j : ℝ) p.2) ≤
      (m : ℝ) ^ (0.492 : ℝ)
    refine (dist_triangle _ (policyPath T i R N c C policy p.1 (σ w) +
      pos T i₀ ((List.ofFn p.1).drop (σ w)) j) _).trans ?_
    rw [dist_add_left]
    refine le_trans (add_le_add ?_ hbrown) herr
    exact hsub.le.trans hoff

/-- **The `cmp` field.**  With `Y := policyPath …`, `history := fun s w => policyHist R w s`,
`T := violationStop sc Y (policyHorizon …) centres` and the region of the field, the comparison is
`policy_stoppedComparison_of_offsetRetry` (the table-step bound `Jt` is `finite_step_bound`; the region lies
in `closedBall 0 ((t+ξ)R)` and `(t+ξ)R + Jt ≤ 4R`). -/
theorem cmp_of_offsetRetry {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L]
    [Nonempty L] [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₂ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
      ∀ (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
        (sc : OccScale) (centres : Finset (EuclideanSpace ℝ (Fin d))) (Jt : ℝ)
        (_hJ : ∀ (r : Rows I L) z, dist (tick T r z).1 z.1 ≤ Jt)
        (t ξ : ℝ) (_hρ : (t + ξ) * (R : ℝ) + Jt ≤ 4 * (R : ℝ)) (r : ℕ), m₂ ≤ r ^ 2 →
        Splices T (tickLaw I L a ha) (4 * R ^ 2) →
        (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤
            (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ∧
          (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
        PolicyOffsetRetry T i R N c C policy (tickLaw I L a ha)
          (violationStop sc (policyPath T i R N c C policy) (policyHorizon T i R N c C policy) centres)
          (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r →
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
          StoppedOccupationComparison
            (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
            (fun s w => policyHist R w s) (policyPath T i R N c C policy)
            (violationStop sc (policyPath T i R N c C policy) (policyHorizon T i R N c C policy) centres)
            (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B := by
  obtain ⟨m₂, h⟩ := policy_stoppedComparison_of_offsetRetry G
  refine ⟨m₂, ?_⟩
  intro a ha weak i R N c C policy sc centres Jt hJ t ξ hρ r hr splice spec retry
  refine h a ha weak i R N c C policy
    (violationStop sc (policyPath T i R N c C policy) (policyHorizon T i R N c C policy) centres)
    (fun v => (violationStop_le sc _ _ centres v).trans (policyHorizon_le T i R N c C policy v))
    (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r))
    ((t + ξ) * (R : ℝ)) Jt ?_ hJ hρ r hr splice spec retry
  intro y hy
  have h1 := hy.1
  rwa [Metric.mem_closedBall, dist_zero_right] at h1

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms padded_fresh_coupling
#print axioms policyAt_append_run
#print axioms policyPath_sub_eq
#print axioms occupationBrownianOf
#print axioms policy_stoppedComparison_of_offsetRetry
#print axioms cmp_of_offsetRetry
end ORRW.Theorem11.Coupling
