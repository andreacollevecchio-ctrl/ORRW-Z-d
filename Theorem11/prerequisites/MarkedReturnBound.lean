import MarkedGreenVisits
import MarkedRestart
import Mathlib.Probability.ProbabilityMassFunction.Integrals

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal

namespace ORRW.Theorem11.Occupation

open ProposalArrays Coupling TypeSynchronization

variable {G I L : Type*} [AddCommGroup G]

private abbrev State (G I : Type*) := G × I × Marks G I

private def vertex (z : State G I) : G × I := (z.1, z.2.1)

private noncomputable def absoluteMarks (z : State G I) : Marks G I :=
  transportedMarks (-z.1) z.2.2

private noncomputable def newCrossing (T : Table G I L) (z : State G I)
    (r : Rows I L) : Option (Sym2 (G × I)) :=
  match T z.2.1 (r z.2.1).1 with
  | none => none
  | some (d, i) =>
    if (r z.2.1).2 = true ∧ s((0,z.2.1),(d,i)) ∉ z.2.2 then
      some s(vertex z,(z.1+d,i))
    else none

private theorem transportedMarks_insert (x : G) (u v : G × I) (H : Marks G I) :
    transportedMarks x (insert s(u,v) H) =
      insert s((u.1-x,u.2),(v.1-x,v.2)) (transportedMarks x H) := by
  unfold transportedMarks
  rw [Finset.image_insert]
  rfl

/-- An accepted proposal adds a new edge in absolute coordinates precisely
when its acceptance bit is true and its edge was unmarked. -/
private theorem absoluteMarks_tick (T : Table G I L) (z : State G I) (r : Rows I L) :
    absoluteMarks (tick T r z) =
      (newCrossing T z r).elim (absoluteMarks z) (fun e => insert e (absoluteMarks z)) := by
  rcases z with ⟨x,i,H⟩
  cases ht : T i (r i).1 with
  | none => simp [absoluteMarks, newCrossing, tick, localTick, ht]
  | some p =>
    rcases p with ⟨d,j⟩
    let e : Sym2 (G × I) := s((0,i),(d,j))
    have transported :
        transportedMarks (-(x+d)) (transportedMarks d (insert e H)) =
          transportedMarks (-x) (insert e H) := by
      rw [transportedMarks_add, show d + -(x+d) = -x by abel]
    by_cases old : e ∈ H
    · simpa [absoluteMarks, newCrossing, tick, localTick, ht, e, old,
        Finset.insert_eq_of_mem old, transportedMarks] using transported
    · by_cases yes : (r i).2 = true
      · simpa [absoluteMarks, newCrossing, tick, localTick, ht, vertex, e, old, yes,
          transportedMarks_insert, sub_neg_eq_add, add_comm d x] using transported
      · simp [absoluteMarks, newCrossing, tick, localTick, ht, e, old, yes]

private theorem absoluteMarks_mono_tick (T : Table G I L) (z : State G I) (r : Rows I L) :
    absoluteMarks z ⊆ absoluteMarks (tick T r z) := by
  rw [absoluteMarks_tick]
  cases newCrossing T z r
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert _ _

private theorem newCrossing_spec (T : Table G I L) (z : State G I) (r : Rows I L)
    (e : Sym2 (G × I)) (cross : newCrossing T z r = some e) :
    e = s(vertex z,vertex (tick T r z)) ∧
      e ∉ absoluteMarks z ∧ e ∈ absoluteMarks (tick T r z) := by
  rcases z with ⟨x,i,H⟩
  cases ht : T i (r i).1 with
  | none => simp [newCrossing, ht] at cross
  | some p =>
    rcases p with ⟨d,j⟩
    by_cases old : s((0,i),(d,j)) ∈ H
    · simp [newCrossing, ht, old] at cross
    · by_cases yes : (r i).2 = true
      · have eq : s((x,i),(x+d,j)) = e := by
          simpa [newCrossing, vertex, ht, old, yes] using cross
        have out : e ∉ absoluteMarks (x,i,H) := by
          intro mem
          have inv : transportedMarks x (transportedMarks (-x) H) = H := by
            rw [transportedMarks_add, neg_add_cancel, transportedMarks_zero]
          change e ∈ transportedMarks (-x) H at mem
          have inside :=
            Finset.mem_image_of_mem (Sym2.map fun v : G × I => (v.1-x,v.2)) mem
          rw [← eq] at inside
          change s((x-x,i),(x+d-x,j)) ∈ transportedMarks x (transportedMarks (-x) H) at inside
          exact old (by simpa [inv, add_sub_cancel_left] using inside)
        refine ⟨?_, out, ?_⟩
        · simpa [vertex, tick, localTick, ht, yes] using eq.symm
        · rw [absoluteMarks_tick, cross]
          exact Finset.mem_insert_self _ _
      · simp [newCrossing, ht, old, yes] at cross

/-- Absolute difference of potential across an undirected edge. -/
def cellPotentialGradient (g : G × I → ℝ) : Sym2 (G × I) → ℝ :=
  Sym2.lift ⟨fun u v => |g v-g u|, fun _ _ => abs_sub_comm _ _⟩

/-- An edge represented by an adjacency-table entry at a translated vertex. -/
def IsProposalEdge (T : Table G I L) (e : Sym2 (G × I)) : Prop :=
  ∃ (x : G) (i : I) (l : L) (d : G) (j : I),
    T i l = some (d,j) ∧ e = s((x,i),(x+d,j))

/-- The unreinforced Green potential for a cell. The energy counts each
undirected edge once. The finite-set formulation allows an infinite graph. -/
structure CellGreenPotential (T : Table G I L) [Fintype L] (u : G) (B E : ℝ) where
  value : G × I → ℝ
  bounded : ∀ v, |value v| ≤ B
  laplacian : ∀ x i, (∑ l : L,
    match T i l with
    | none => 0
    | some (d,j) => value (x+d,j) - value (x,i)) = -(if x = u then 1 else 0)
  energy : ∀ S : Finset (Sym2 (G × I)),
    (∀ e ∈ S, IsProposalEdge T e) →
    (∑ e ∈ S, (cellPotentialGradient value e)^2) ≤ E

/-- Summing the vertex Green potentials at the finitely many types in a
cell gives a cell Green potential with uniform value and energy bounds. -/
noncomputable def cellGreenPotentialOfVertexPotentials [Fintype I] [Fintype L]
    (T : Table G I L) (u : G) (B E : ℝ) (g : I → G × I → ℝ)
    (bounded : ∀ i v, |g i v| ≤ B)
    (laplacian : ∀ i x j, (∑ l : L,
      match T j l with
      | none => 0
      | some (d,k) => g i (x+d,k) - g i (x,j)) = -(if (x,j) = (u,i) then 1 else 0))
    (energy : ∀ i (S : Finset (Sym2 (G × I))), (∀ e ∈ S, IsProposalEdge T e) →
      (∑ e ∈ S, (cellPotentialGradient (g i) e)^2) ≤ E) :
    CellGreenPotential T u (Fintype.card I * B) ((Fintype.card I : ℝ)^2 * E) := by
  refine ⟨fun v => ∑ i, g i v, ?_, ?_, ?_⟩
  · intro v
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => bounded i v))
  · intro x j
    calc
      _ = ∑ i : I, ∑ l : L, (match T j l with
        | none => 0
        | some (d,k) => g i (x+d,k)-g i (x,j)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l _
          cases T j l with
          | none => simp
          | some p => simp [Finset.sum_sub_distrib]
      _ = ∑ i : I, -(if (x,j) = (u,i) then (1:ℝ) else 0) :=
        Finset.sum_congr rfl (fun i _ => laplacian i x j)
      _ = _ := by
        rw [Finset.sum_neg_distrib]
        by_cases h : x = u <;> simp [h]
  · intro S hS
    have point (e : Sym2 (G × I)) :
        (cellPotentialGradient (fun v => ∑ i, g i v) e)^2 ≤
          (Fintype.card I : ℝ) * ∑ i, (cellPotentialGradient (g i) e)^2 := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        simpa [cellPotentialGradient, Sym2.lift_mk, sq_abs, Finset.sum_sub_distrib] using
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1:ℝ))
            (fun i => g i y-g i x))
    calc
      _ ≤ ∑ e ∈ S, (Fintype.card I : ℝ) * ∑ i, (cellPotentialGradient (g i) e)^2 :=
        Finset.sum_le_sum (fun e _ => point e)
      _ = (Fintype.card I : ℝ) * ∑ i, ∑ e ∈ S, (cellPotentialGradient (g i) e)^2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (Fintype.card I : ℝ) * ∑ _ : I, E :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => energy i S hS)) (Nat.cast_nonneg _)
      _ = _ := by simp; ring

private noncomputable def markedCorrection (T : Table G I L) (g : G × I → ℝ)
    (b : ℝ) (z : State G I) (r : Rows I L) : ℝ :=
  (newCrossing T z r).elim 0 (fun _ => (b⁻¹-1)*(g (vertex (tick T r z))-g (vertex z)))

private theorem newCrossing_in_table (T : Table G I L) (z : State G I) (r : Rows I L)
    (e : Sym2 (G × I)) (cross : newCrossing T z r = some e) : IsProposalEdge T e := by
  cases ht : T z.2.1 (r z.2.1).1 with
  | none => simp [newCrossing, ht] at cross
  | some p =>
    rcases p with ⟨d,j⟩
    by_cases h : (r z.2.1).2 = true ∧ s((0,z.2.1),(d,j)) ∉ z.2.2
    · refine ⟨z.1,z.2.1,(r z.2.1).1,d,j,ht,?_⟩
      simpa [newCrossing, ht, h, vertex, eq_comm] using cross
    · simp [newCrossing, ht, h] at cross

section RowLaw

variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

private theorem tick_potential_mean (T : Table G I L) (g : G × I → ℝ)
    (a : ℝ≥0∞) (ha : a ≤ 1) (apos : 0 < a.toReal) (z : State G I) :
    (∫ r, g (vertex (tick T r z))-g (vertex z) +
      markedCorrection T g a.toReal z r ∂tickLaw I L a ha) =
    (∑ l : L, match T z.2.1 l with
      | none => 0
      | some (d,j) => g (z.1+d,j)-g (vertex z)) / Fintype.card L := by
  let P := (PMF.uniformOfFintype L).toMeasure
  let Q := (PMF.bernoulli a ha).toMeasure
  let score (p : L × Bool) :=
    g (vertex (tick T (fun _ => p) z))-g (vertex z) +
      markedCorrection T g a.toReal z (fun _ => p)
  have selected (r : Rows I L) :
      g (vertex (tick T r z))-g (vertex z) + markedCorrection T g a.toReal z r =
        score (r z.2.1) := by
    rcases z with ⟨x,i,H⟩
    rfl
  have mean (l : L) : (∫ b, score (l,b) ∂Q) =
      match T z.2.1 l with
      | none => 0
      | some (d,j) => g (z.1+d,j)-g (vertex z) := by
    dsimp only [Q]
    rw [PMF.integral_eq_sum, show (Finset.univ : Finset Bool) = {true,false} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [PMF.bernoulli_apply, Bool.cond_true, Bool.cond_false, smul_eq_mul,
      ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top, ENNReal.toReal_one]
    rcases z with ⟨x,i,H⟩
    cases ht : T i l with
    | none => simp [score, markedCorrection, newCrossing, vertex, tick, localTick, ht]
    | some p =>
      rcases p with ⟨d,j⟩
      by_cases old : s((0,i),(d,j)) ∈ H
      · simp [score, markedCorrection, newCrossing, vertex, tick, localTick, ht, old]
        ring
      · simp [score, markedCorrection, newCrossing, vertex, tick, localTick, ht, old]
        field_simp [apos.ne']
        ring
  have pres : MeasurePreserving (fun r : Rows I L => r z.2.1) (tickLaw I L a ha) (P.prod Q) :=
    coordinateLaw (P.prod Q) z.2.1
  simp_rw [selected]
  rw [← integral_map pres.measurable.aemeasurable (measurable_of_countable score).aestronglyMeasurable,
    pres.map_eq]
  rw [integral_prod score Integrable.of_finite]
  simp_rw [mean]
  change (∫ l, (match T z.2.1 l with
      | none => 0 | some (d,j) => g (z.1+d,j)-g (vertex z))
      ∂(PMF.uniformOfFintype L).toMeasure) = _
  rw [PMF.integral_eq_sum, div_eq_inv_mul, Finset.mul_sum]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, smul_eq_mul]

end RowLaw

private noncomputable def markedState (T : Table G I L) (z : State G I)
    {N : ℕ} (w : Fin N → Rows I L) (t : ℕ) : State G I :=
  run T z ((List.ofFn w).take t)

private theorem markedState_succ (T : Table G I L) (z : State G I)
    {N : ℕ} (w : Fin N → Rows I L) (j : Fin N) :
    markedState T z w (j.val+1) = tick T (w j) (markedState T z w j.val) := by
  simp [markedState, List.take_succ_eq_append_getElem (show j.val < (List.ofFn w).length by simp),
    run, List.foldl_append]

private noncomputable def wordCrossing (T : Table G I L) (z : State G I)
    {N : ℕ} (w : Fin N → Rows I L) (j : ℕ) : Option (Sym2 (G × I)) :=
  if hj : j < N then newCrossing T (markedState T z w j) (w ⟨j,hj⟩) else none

private noncomputable def wordCorrection (T : Table G I L) (z : State G I) (g : G × I → ℝ)
    (b : ℝ) {N : ℕ} (w : Fin N → Rows I L) (j : ℕ) : ℝ :=
  (wordCrossing T z w j).elim 0
    (fun _ => (b⁻¹-1)*(g (vertex (markedState T z w (j+1)))-g (vertex (markedState T z w j))))

private theorem wordCorrection_eq_tick (T : Table G I L) (z : State G I)
    (g : G × I → ℝ) (b : ℝ) {N : ℕ} (w : Fin N → Rows I L) (j : Fin N) :
    wordCorrection T z g b w j.val = markedCorrection T g b (markedState T z w j.val) (w j) := by
  simp [wordCorrection, wordCrossing, j.isLt, markedState_succ T z w j, markedCorrection]

private theorem wordMarks_mono (T : Table G I L) (z : State G I)
    {N : ℕ} (w : Fin N → Rows I L) {i j : ℕ} (ij : i ≤ j) (bound : j ≤ N) :
    absoluteMarks (markedState T z w i) ⊆ absoluteMarks (markedState T z w j) := by
  induction j, ij using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ j ij ih =>
    let k : Fin N := ⟨j, by omega⟩
    have next := absoluteMarks_mono_tick T (markedState T z w j) (w k)
    rw [← markedState_succ T z w k] at next
    exact (ih (by omega)).trans next

private theorem wordCrossing_spec (T : Table G I L) (z : State G I)
    {N : ℕ} (w : Fin N → Rows I L) {j : ℕ} (hj : j < N) (e : Sym2 (G × I))
    (cross : wordCrossing T z w j = some e) :
    e = s(vertex (markedState T z w j),vertex (markedState T z w (j+1))) ∧
      e ∉ absoluteMarks (markedState T z w j) ∧
      e ∈ absoluteMarks (markedState T z w (j+1)) := by
  let k : Fin N := ⟨j,hj⟩
  have h := newCrossing_spec T (markedState T z w j) (w k) e
    (by simpa [wordCrossing, hj, k] using cross)
  rwa [← markedState_succ T z w k] at h

/-- Along one proposal word, any selected subset of the fresh crossings
has total squared correction bounded by the energy of the unreinforced
potential. In particular this holds after discarding the observed prefix. -/
private theorem word_correction_energy [Fintype L] {T : Table G I L} {u : G} {B E : ℝ}
    (p : CellGreenPotential T u B E) (z : State G I) (b : ℝ) (half : 1/2 ≤ b) (one : b ≤ 1)
    {N n : ℕ} (w : Fin N → Rows I L) (hn : n ≤ N) (active : ℕ → Prop) :
    (∑ j ∈ Finset.range n,
      (if active j then wordCorrection T z p.value b w j else 0)^2) ≤ E := by
  let first := (Finset.range n).filter (fun j => active j ∧ (wordCrossing T z w j).isSome)
  let edge (j : ℕ) := (wordCrossing T z w j).getD s(vertex z,vertex z)
  let grad (e : Sym2 (G × I)) := if IsProposalEdge T e then cellPotentialGradient p.value e else 0
  have inside : first ⊆ Finset.range n := Finset.filter_subset _ _
  have enabled (j : ℕ) (hj : j ∈ first) : active j := (Finset.mem_filter.mp hj).2.1
  have someEdge (j : ℕ) (hj : j ∈ first) : wordCrossing T z w j = some (edge j) := by
    have issue := (Finset.mem_filter.mp hj).2.2
    cases hc : wordCrossing T z w j with
    | none => simp [hc] at issue
    | some e => simp [edge, hc]
  have atEdge (j : ℕ) (hj : j ∈ first) :=
    wordCrossing_spec T z w ((Finset.mem_range.mp (inside hj)).trans_le hn) (edge j) (someEdge j hj)
  have inTable (j : ℕ) (hj : j ∈ first) : IsProposalEdge T (edge j) := by
    have hjN := (Finset.mem_range.mp (inside hj)).trans_le hn
    apply newCrossing_in_table T (markedState T z w j) (w ⟨j,hjN⟩)
    simpa [wordCrossing, hjN] using someEdge j hj
  have earlier (i j : ℕ) (hi : i ∈ first) (hj : j ∈ first) (ij : i < j) :
      edge i ≠ edge j := by
    intro eq
    have mem := wordMarks_mono T z w ij (le_trans (Finset.mem_range.mp (inside hj)).le hn)
      (atEdge i hi).2.2
    exact (atEdge j hj).2.1 (eq ▸ mem)
  apply firstCrossingEnergy n first edge _ grad E inside
  · intro i hi j hj eq
    change i ∈ first at hi
    change j ∈ first at hj
    rcases lt_trichotomy i j with lt | rfl | lt
    · exact (earlier i j hi hj lt eq).elim
    · rfl
    · exact (earlier j i hj hi lt eq.symm).elim
  · intro j hj no
    by_cases h : active j
    · cases hc : wordCrossing T z w j with
      | none => simp [wordCorrection, h, hc]
      | some e => exact (no (Finset.mem_filter.mpr ⟨hj,h,by simp [hc]⟩)).elim
    · simp [h]
  · intro j hj
    rw [if_pos (enabled j hj), wordCorrection, someEdge j hj, show grad (edge j) =
      cellPotentialGradient p.value (edge j) by simp [grad, inTable j hj], (atEdge j hj).1]
    simpa [cellPotentialGradient, Sym2.lift_mk, abs_abs] using correctionSize b
      (p.value (vertex (markedState T z w (j+1))) - p.value (vertex (markedState T z w j))) half one
  · intro S
    have eq : (∑ e ∈ S, (grad e)^2) =
        ∑ e ∈ S.filter (IsProposalEdge T), (cellPotentialGradient p.value e)^2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : IsProposalEdge T e <;> simp [grad,h]
    rw [eq]
    exact p.energy _ (fun _ h => (Finset.mem_filter.mp h).2)

section Windows

private theorem integral_cond_prefix_zero {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (ν : Measure A) [IsProbabilityMeasure ν]
    {N j : ℕ} (hj : j < N) (C : Set (Fin j → A)) (f : (Fin j → A) → A → ℝ)
    (mean : ∀ q, (∫ r, f q r ∂ν) = 0) :
    (∫ w, f (proposalPrefix j hj.le w) (w ⟨j,hj⟩)
      ∂ProbabilityTheory.cond (iid ν N) (proposalPrefix j hj.le ⁻¹' C)) = 0 := by
  let E := proposalPrefix j hj.le ⁻¹' C
  let F (q : (Fin j → A) × (Fin 1 → A)) := if q.1 ∈ C then f q.1 (q.2 0) else 0
  have sel := proposalSplitLaw ν N j 1 (by omega : j+1 ≤ N)
  have hsplit :
      (∫ w, E.indicator (fun v => f (proposalPrefix j hj.le v) (v ⟨j,hj⟩)) w ∂iid ν N) =
      ∫ q, F q ∂(iid ν j).prod (iid ν 1) := by
    rw [← sel.map_eq, integral_map sel.measurable.aemeasurable
      (measurable_of_countable F).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with w
    rw [Set.indicator_apply]
    rfl
  have inner (q : Fin j → A) : (∫ b, F (q,b) ∂iid ν 1) = 0 := by
    by_cases hc : q ∈ C
    · simp only [F, hc, if_true]
      have eval : MeasurePreserving (fun b : Fin 1 → A => b 0) (iid ν 1) ν :=
        coordinateLaw ν 0
      calc
        _ = ∫ b, f q b ∂(iid ν 1).map (fun b : Fin 1 → A => b 0) :=
          (integral_map eval.measurable.aemeasurable (measurable_of_countable (f q)).aestronglyMeasurable).symm
        _ = ∫ b, f q b ∂ν := congrArg (fun μ : Measure A => ∫ b, f q b ∂μ) eval.map_eq
        _ = 0 := mean q
    · simp [F, hc]
  change (∫ w, f (proposalPrefix j hj.le w) (w ⟨j,hj⟩)
    ∂ProbabilityTheory.cond (iid ν N) E) = 0
  rw [ProbabilityTheory.cond, integral_smul_measure,
    ← integral_indicator (Set.to_countable E).measurableSet, hsplit,
    integral_prod F Integrable.of_finite]
  simp [inner]

variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

private theorem potential_row_compensated (T : Table G I L) {u : G} {B E : ℝ}
    (p : CellGreenPotential T u B E) (a : ℝ≥0∞) (ha : a ≤ 1) (apos : 0 < a.toReal)
    (z : State G I) :
    (∫ r, p.value (vertex (tick T r z)) - p.value (vertex z) +
      markedCorrection T p.value a.toReal z r +
      (if z.1 = u then 1 else 0) / Fintype.card L
      ∂tickLaw I L a ha) = 0 := by
  rw [integral_add Integrable.of_finite (integrable_const _), tick_potential_mean T p.value a ha apos z]
  simp only [vertex]
  rw [p.laplacian z.1 z.2.1]
  simp [neg_div]

/-- Cell coordinate at tick `t`, retaining the arbitrary initial marks. -/
noncomputable def markedProposalCell (T : Table G I L) (z : G × I × Marks G I)
    {N : ℕ} (w : Fin N → Rows I L) (t : ℕ) : G :=
  (markedState T z w t).1

private theorem marked_proposal_window (T : Table G I L) (z : State G I)
    (a : ℝ≥0∞) (ha : a ≤ 1) (half : 1/2 ≤ a.toReal)
    {N n : ℕ} (hn : n ≤ N) (τ : (Fin N → Rows I L) → ℕ) (stop : ProposalStoppingRule τ)
    (w₀ : Fin N → Rows I L) {u : G} {B E : ℝ}
    (p : CellGreenPotential T u B E) :
    Nonempty (PotentialWindow
      (ProbabilityTheory.cond (iid (tickLaw I L a ha) N)
        (stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}))
      (fun j => if τ w₀ < j then {w | markedProposalCell T z w j = u} else ∅)
      n (Fintype.card L) B E) := by
  let s := τ w₀
  let hit (j : ℕ) : Set (Fin N → Rows I L) :=
    if s < j then {w | markedProposalCell T z w j = u} else ∅
  let value (j : ℕ) (w : Fin N → Rows I L) :=
    p.value (vertex (markedState T z w (max j (s+1))))
  let correction (j : ℕ) (w : Fin N → Rows I L) :=
    if s < j then wordCorrection T z p.value a.toReal w j else 0
  let ν := tickLaw I L a ha
  let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
  let P := ProbabilityTheory.cond (iid ν N) S
  have a₁ : a.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have apos : 0 < a.toReal := lt_of_lt_of_le (by norm_num) half
  have clockPos : (0:ℝ) < Fintype.card L := by
    exact_mod_cast Fintype.card_pos
  refine ⟨⟨value, correction, fun _ _ => Fintype.card L,
    fun _ _ _ => ⟨clockPos, le_rfl⟩, ?_, ?_, ?_⟩⟩
  · intro w
    have lo := neg_le_of_abs_le (p.bounded (vertex (markedState T z w (max n (s+1)))))
    have hi := le_of_abs_le (p.bounded (vertex (markedState T z w (max 0 (s+1)))))
    change value 0 w - value n w ≤ 2*B
    dsimp only [value]
    linarith
  · intro w
    convert word_correction_energy p z a.toReal half a₁ w hn (s < ·) using 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : s < j <;> simp [correction, hj]
  · intro j hj
    change (∫ w, value (j+1) w-value j w+correction j w +
      (hit j).indicator (fun _ => (1:ℝ)) w / Fintype.card L ∂P) = 0
    by_cases h : s < j
    · have hjN := hj.trans_le hn
      let k : Fin N := ⟨j,hjN⟩
      have hS : S = proposalPrefix j hjN.le ⁻¹'
          {q | proposalPrefix s h.le q = proposalPrefix s (h.le.trans hjN.le) w₀} := by
        rw [show S = _ from stoppedHistoryAtom τ stop w₀ (h.le.trans hjN.le)]
        rfl
      let f (q : Fin j → Rows I L) (r : Rows I L) :=
        let v := run T z (List.ofFn q)
        p.value (vertex (tick T r v)) - p.value (vertex v) +
          markedCorrection T p.value a.toReal v r +
          (if v.1 = u then 1 else 0) / Fintype.card L
      have ef (w : Fin N → Rows I L) :
          value (j+1) w-value j w+correction j w +
          (hit j).indicator (fun _ => (1:ℝ)) w / Fintype.card L =
          f (proposalPrefix j hjN.le w) (w k) := by
        simp only [value, max_eq_left (by omega : s+1 ≤ j), max_eq_left (by omega : s+1 ≤ j+1),
          correction, h, if_true, hit, Set.indicator_apply, Set.mem_setOf_eq, markedProposalCell,
          f, prefixList]
        rw [show markedState T z w (j+1) = tick T (w k) (markedState T z w j)
          from markedState_succ T z w k,
          show wordCorrection T z p.value a.toReal w j =
            markedCorrection T p.value a.toReal (markedState T z w j) (w k)
            from wordCorrection_eq_tick T z p.value a.toReal w k]
        rfl
      rw [integral_congr_ae (ae_of_all P ef)]
      dsimp only [P]
      rw [hS]
      exact integral_cond_prefix_zero ν hjN _ f
        (fun q => potential_row_compensated T p a ha apos (run T z (List.ofFn q)))
    · simp [value, max_eq_right (by omega : j+1 ≤ s+1), max_eq_right (by omega : j ≤ s+1),
        correction, hit, h]

/-- Expected visits strictly after an observed stopping tick, under its
positive-mass history. No comparison to a fresh walk is needed. -/
theorem markedProposalReturnBound (T : Table G I L) (z : G × I × Marks G I)
    (a : ℝ≥0∞) (ha : a ≤ 1) (half : 1/2 ≤ a.toReal)
    {N n : ℕ} (hn : n ≤ N) (τ : (Fin N → Rows I L) → ℕ) (stop : ProposalStoppingRule τ)
    (w₀ : Fin N → Rows I L) {u : G} {B E : ℝ} (p : CellGreenPotential T u B E) (E0 : 0 ≤ E)
    (pos : iid (tickLaw I L a ha) N
      (stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}) ≠ 0) :
    let P := ProbabilityTheory.cond (iid (tickLaw I L a ha) N)
      (stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀})
    (∑ j ∈ Finset.range n, if τ w₀ < j then P.real {w | markedProposalCell T z w j = u} else 0) ≤
      (Fintype.card L : ℝ)*(2*B+Real.sqrt (n*E)) := by
  let P := ProbabilityTheory.cond (iid (tickLaw I L a ha) N)
    (stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀})
  letI : IsProbabilityMeasure P := cond_isProbabilityMeasure pos
  obtain ⟨data⟩ := marked_proposal_window T z a ha half hn τ stop w₀ p
  refine (le_of_eq (Finset.sum_congr rfl ?_)).trans
    (PotentialWindow.green (Q := P) data (Nat.cast_nonneg _) E0)
  intro j _
  by_cases hj : τ w₀ < j <;> simp [hj, P]

/-- Lemma 3.4 on the actual iid proposal arrays, uniformly over the initial
marked state. The last counted tick is included. Its departure uses the
last unread row of the word in the potential calculation. -/
theorem lemma34ForMarkedProposalsUniform (T : Table G I L)
    (B E A : ℝ) (B0 : 0 ≤ B) (E0 : 0 ≤ E)
    (potentials : ∀ u : G, Nonempty (CellGreenPotential T u B E)) :
    ∀ᶠ h : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1/2 ≤ a.toReal → ∀ z : G × I × Marks G I,
      (iid (tickLaw I L a ha) (h+1)).real
        {w | ∃ u, (h:ℝ)^(0.6:ℝ) <
          (cellVisits (markedProposalCell T z w) u (h+1) : ℝ)} ≤ (h:ℝ)^(-A) := by
  filter_upwards [lemma34FromPotential (Fintype.card L) B E A (Nat.cast_nonneg _) B0 E0] with h hh
  intro a ha half z
  let ν := tickLaw I L a ha
  let hist (s : ℕ) := stoppedProposalHistory (fun _ : Fin (h+1) → Rows I L => s)
  apply hh (iid ν (h+1)) hist (markedProposalCell T z)
  · intro s w v past j hj
    have eq := congrArg Prod.snd past
    have take := congrArg (List.take j) eq
    simpa [hist, stoppedProposalHistory, List.take_take, min_eq_left hj,
      markedProposalCell, markedState] using congrArg (fun rows => (run T z rows).1) take
  · intro s _ w S _
    obtain ⟨p⟩ := potentials (markedProposalCell T z w s)
    exact marked_proposal_window T z a ha half le_rfl (fun _ => s) (fun _ _ _ => rfl) w p

/-- The fixed-parameter form of the uniform visit bound. -/
theorem lemma34ForMarkedProposals (T : Table G I L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (half : 1/2 ≤ a.toReal)
    (B E A : ℝ) (B0 : 0 ≤ B) (E0 : 0 ≤ E)
    (potentials : ∀ u : G, Nonempty (CellGreenPotential T u B E)) :
    ∀ᶠ h : ℕ in atTop, ∀ z : G × I × Marks G I,
      (iid (tickLaw I L a ha) (h+1)).real
        {w | ∃ u, (h:ℝ)^(0.6:ℝ) <
          (cellVisits (markedProposalCell T z w) u (h+1) : ℝ)} ≤ (h:ℝ)^(-A) := by
  filter_upwards [lemma34ForMarkedProposalsUniform T B E A B0 E0 potentials] with h hh
  exact hh a ha half

omit [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem markedState_suffix (T : Table G I L) (z : State G I)
    {N k m : ℕ} (fit : k+m ≤ N) (w : Fin N → Rows I L) (t : ℕ) (ht : t ≤ m) :
    markedState T z w (k+t) =
      markedState T (markedState T z w k) (proposalSuffix k m fit w) t := by
  have hs : List.ofFn (proposalSuffix k m fit w) = ((List.ofFn w).drop k).take m := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_take, List.length_drop]
      omega
    · intro j hj hj'
      simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
      rfl
  simp only [markedState, hs, List.take_take, min_eq_left ht, run, List.take_add, List.foldl_append]

private theorem cellVisits_prefix_congr {X : Type*} (Y Z : ℕ → X) (u : X) (n : ℕ)
    (agree : ∀ j < n, Y j = Z j) : cellVisits Y u n = cellVisits Z u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cellVisits, cellVisits, ih (fun j hj => agree j (by omega)), agree n (by omega)]

/-- Lemma 3.4 after any observed proposal stopping start, under each
positive-mass history. The remaining proposal word has its original
law and runs from the full marked state recorded at the stop. -/
theorem lemma34AfterMarkedProposalStopUniform (T : Table G I L)
    (B E A : ℝ) (B0 : 0 ≤ B) (E0 : 0 ≤ E)
    (potentials : ∀ u : G, Nonempty (CellGreenPotential T u B E)) :
    ∀ᶠ h : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1/2 ≤ a.toReal → ∀ (z : G × I × Marks G I) (N : ℕ)
      (τ : (Fin N → Rows I L) → ℕ), ProposalStoppingRule τ →
      ∀ (w₀ : Fin N → Rows I L), τ w₀+(h+1) ≤ N →
        let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
        iid (tickLaw I L a ha) N S ≠ 0 →
        (ProbabilityTheory.cond (iid (tickLaw I L a ha) N) S).real
          {w | ∃ u, (h:ℝ)^(0.6:ℝ) <
            (cellVisits (fun t => markedProposalCell T z w (τ w+t)) u (h+1) : ℝ)}
          ≤ (h:ℝ)^(-A) := by
  filter_upwards [lemma34ForMarkedProposalsUniform T B E A B0 E0 potentials] with h hh
  intro a ha half z N τ stop w₀ fit S pos
  let s := τ w₀
  let ν := tickLaw I L a ha
  let P := ProbabilityTheory.cond (iid ν N) S
  let read := proposalSuffix (A := Rows I L) s (h+1) fit
  let start := markedState T z w₀ s
  let bad : Set (Fin (h+1) → Rows I L) :=
    {w | ∃ u, (h:ℝ)^(0.6:ℝ) < (cellVisits (markedProposalCell T start w) u (h+1) : ℝ)}
  let main : Set (Fin N → Rows I L) :=
    {w | ∃ u, (h:ℝ)^(0.6:ℝ) <
      (cellVisits (fun t => markedProposalCell T z w (τ w+t)) u (h+1) : ℝ)}
  have pres : MeasurePreserving read P (iid ν (h+1)) := stoppedSuffixLaw ν τ stop w₀ fit pos
  have agree : ∀ᵐ w ∂P, w ∈ main ↔ w ∈ read ⁻¹' bad := by
    filter_upwards [ae_cond_mem (Set.to_countable S).measurableSet] with w hw
    have hist : stoppedProposalHistory τ w = stoppedProposalHistory τ w₀ := hw
    have time : τ w = s := congrArg Prod.fst hist
    have rows : (List.ofFn w).take s = (List.ofFn w₀).take s := by
      simpa only [stoppedProposalHistory, time] using congrArg Prod.snd hist
    have same : markedState T z w s = start := by simp only [markedState, start, rows]
    have path (j : ℕ) (hj : j < h+1) :
        markedProposalCell T z w (τ w+j) = markedProposalCell T start (read w) j := by
      rw [time, markedProposalCell, markedState_suffix T z fit w j hj.le, same]
      rfl
    change (∃ u, _ < (cellVisits (fun t => markedProposalCell T z w (τ w+t)) u (h+1) : ℝ)) ↔
      (∃ u, _ < (cellVisits (markedProposalCell T start (read w)) u (h+1) : ℝ))
    simp_rw [cellVisits_prefix_congr _ _ _ (h+1) path]
  change (P main).toReal ≤ _
  have aeEq : main =ᵐ[P] read ⁻¹' bad := agree.mono (fun _ h => propext h)
  rw [measure_congr aeEq, ← Measure.map_apply pres.measurable (Set.to_countable bad).measurableSet,
    pres.map_eq]
  exact hh a ha half start

/-- The fixed-parameter form of the uniform visit bound. -/
theorem lemma34AfterMarkedProposalStop (T : Table G I L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (half : 1/2 ≤ a.toReal)
    (B E A : ℝ) (B0 : 0 ≤ B) (E0 : 0 ≤ E)
    (potentials : ∀ u : G, Nonempty (CellGreenPotential T u B E)) :
    ∀ᶠ h : ℕ in atTop, ∀ (z : G × I × Marks G I) (N : ℕ)
      (τ : (Fin N → Rows I L) → ℕ), ProposalStoppingRule τ →
      ∀ (w₀ : Fin N → Rows I L), τ w₀+(h+1) ≤ N →
        let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
        iid (tickLaw I L a ha) N S ≠ 0 →
        (ProbabilityTheory.cond (iid (tickLaw I L a ha) N) S).real
          {w | ∃ u, (h:ℝ)^(0.6:ℝ) <
            (cellVisits (fun t => markedProposalCell T z w (τ w+t)) u (h+1) : ℝ)}
          ≤ (h:ℝ)^(-A) := by
  filter_upwards [lemma34AfterMarkedProposalStopUniform T B E A B0 E0 potentials] with h hh
  exact hh a ha half

end Windows

#print axioms cellGreenPotentialOfVertexPotentials
#print axioms markedProposalReturnBound
#print axioms lemma34ForMarkedProposals
#print axioms lemma34AfterMarkedProposalStop

end ORRW.Theorem11.Occupation
