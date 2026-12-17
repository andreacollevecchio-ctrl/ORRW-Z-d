import PositiveJumpRate
import Mathlib.Probability.ProductMeasure

/-!
# Realization of the periodic proposal table and the infinite iid tick law

## What is proved
* `PeriodicGraph`: the graph data used (neighbours of `(0, i)`, no loop, at least one neighbour per
  type); `Δ = max_i deg(0,i)`, `M = 2Δ`.
* `table`: label the neighbours of each type injectively by `Fin M` (`lab`), use `none` for unused
  labels.  The table depends only on the type, i.e. it is repeated at each cell translate.
  `table_eq_some` characterises it.
* `positiveRate`: the three fields of `PositiveRateTable` (`loopFree`, `neighbour`, `halfUnused`).
* `edge_genuine`: an edge from `(x,i)` to `(x,j)`, `i ≠ j`, accepted at a tick is a genuine jump
  (`jumpSet`).
* `coordinate_law`: on `Measure.infinitePi (fun _ => ν)` the first `n` coordinate rows have law
  `Measure.pi (fun _ : Fin n => ν)`, for every `n`, including `n = 0`.  Coordinates are measurable.
* `jump_clock_graph_limit`: `jump_clock_inverse_limit_tickLaw` applied to this construction: for
  `a > 0`, `a/(2Δ) ≤ θ ≤ 1/2`, the a.s. jump-count limit, and the locally uniform inverse-clock limit.

## Inputs that remain hypotheses
`ClockSplice Γ.table (tickLaw I (Fin (2Δ)) a ha) o C` (from `jumpCountSplice`, with its retry
hypotheses) and `0 ≤ C`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical Topology

namespace ORRW.Theorem11.JumpClock

open ProposalArrays

/-- Neighbours of the vertex `(0, i)` for each type `i`; the graph is repeated at every cell. -/
structure PeriodicGraph (G I : Type*) [AddCommGroup G] where
  nbr : I → Finset (G × I)
  loopFree : ∀ i, ((0 : G), i) ∉ nbr i
  hasNbr : ∀ i, (nbr i).Nonempty

namespace PeriodicGraph

variable {G I : Type*} [AddCommGroup G] [Fintype I] (Γ : PeriodicGraph G I)

/-- `Δ = max_i deg(0, i)`. -/
noncomputable def Δ : ℕ := Finset.univ.sup (fun i => (Γ.nbr i).card)

theorem card_le (i : I) : (Γ.nbr i).card ≤ Γ.Δ :=
  Finset.le_sup (f := fun i => (Γ.nbr i).card) (Finset.mem_univ i)

theorem Δ_pos [Nonempty I] : 0 < Γ.Δ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact lt_of_lt_of_le (Finset.card_pos.2 (Γ.hasNbr i)) (Γ.card_le i)

theorem two_Δ_ne_zero [Nonempty I] : 2 * Γ.Δ ≠ 0 := by
  have := Γ.Δ_pos
  omega

/-- An injective labelling of the neighbours of type `i` by `Fin (2Δ)`. -/
noncomputable def lab (i : I) : {v // v ∈ Γ.nbr i} ↪ Fin (2 * Γ.Δ) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, Fintype.card_fin]
    have := Γ.card_le i
    omega))

/-- The proposal table: label `l` at type `i` proposes the neighbour it labels, `none` if unused. -/
noncomputable def table : Table G I (Fin (2 * Γ.Δ)) := fun i l =>
  if h : ∃ v : {v // v ∈ Γ.nbr i}, Γ.lab i v = l then some (Classical.choose h).1 else none

theorem table_eq_some {i : I} {l : Fin (2 * Γ.Δ)} {w : G × I} :
    Γ.table i l = some w ↔ ∃ v : {v // v ∈ Γ.nbr i}, Γ.lab i v = l ∧ v.1 = w := by
  unfold table
  by_cases h : ∃ v : {v // v ∈ Γ.nbr i}, Γ.lab i v = l
  · rw [dif_pos h]
    have hs := Classical.choose_spec h
    constructor
    · intro e
      exact ⟨Classical.choose h, hs, Option.some.inj e⟩
    · rintro ⟨v, hv, rfl⟩
      have : Classical.choose h = v := (Γ.lab i).injective (hs.trans hv.symm)
      rw [this]
  · rw [dif_neg h]
    constructor
    · intro e
      cases e
    · rintro ⟨v, hv, -⟩
      exact absurd ⟨v, hv⟩ h

/-- The three fields of `PositiveRateTable`. -/
theorem positiveRate : PositiveRateTable Γ.table where
  loopFree := by
    intro i l d j h heq
    obtain ⟨v, -, hv⟩ := Γ.table_eq_some.1 h
    have h1 : v.1 = ((0 : G), i) := hv.trans heq
    have hmem : ((0 : G), i) ∈ Γ.nbr i := by
      have h2 := v.2
      rwa [h1] at h2
    exact Γ.loopFree i hmem
  neighbour := by
    intro i
    obtain ⟨w, hw⟩ := Γ.hasNbr i
    refine ⟨Γ.lab i ⟨w, hw⟩, ?_⟩
    have : Γ.table i (Γ.lab i ⟨w, hw⟩) = some w := Γ.table_eq_some.2 ⟨⟨w, hw⟩, rfl, rfl⟩
    rw [this]
    rfl
  halfUnused := by
    intro i
    have hsub : activeLabels Γ.table i ⊆ Finset.univ.image (Γ.lab i) := by
      intro l hl
      simp only [activeLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hl
      obtain ⟨v, hv, -⟩ := Γ.table_eq_some.1 hw
      exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, hv⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_coe] at h1
    have h2 := Γ.card_le i
    rw [Fintype.card_fin]
    omega

/-- An edge from `(x, i)` to `(x, j)`, `i ≠ j`, accepted at a tick is a genuine jump. -/
theorem edge_genuine {i j : I} (hij : i ≠ j) (hj : ((0 : G), j) ∈ Γ.nbr i) (x : G)
    (marks : Marks G I) (r : Rows I (Fin (2 * Γ.Δ)))
    (hl : (r i).1 = Γ.lab i ⟨(0, j), hj⟩) (hb : (r i).2 = true) :
    r ∈ jumpSet Γ.table ((x, i, marks) : State G I) := by
  have h : Γ.table i (r i).1 = some (0, j) := by
    rw [hl]
    exact Γ.table_eq_some.2 ⟨⟨_, hj⟩, rfl, rfl⟩
  have hv := tick_vertex_move Γ.table x i marks r 0 j h hb
  show vertex ((x, i, marks) : State G I) ≠ vertex (tick Γ.table r (x, i, marks))
  rw [hv]
  intro heq
  exact hij (by simpa [vertex] using congrArg Prod.snd heq)

end PeriodicGraph

/-! ## The infinite iid tick law -/

/-- On the infinite product of `ν`, the first `n` coordinates have law `words ν n` (the finite
product law), for every `n`, including `n = 0`. -/
theorem coordinate_law {R : Type*} [MeasurableSpace R] (ν : Measure R) [IsProbabilityMeasure ν]
    (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (fun ω (k : Fin n) => ω k) =
      Measure.pi (fun _ : Fin n => ν) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hmeas : Measurable (fun (ω : ℕ → R) (k : Fin n) => ω k) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply _)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set R := fun k => if h : k < n then s ⟨k, h⟩ else Set.univ
  have hpre : (fun (ω : ℕ → R) (k : Fin n) => ω k) ⁻¹' (Set.univ.pi s) =
      Set.pi (↑(Finset.range n)) t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_range,
      Set.mem_Iio]
    constructor
    · intro h k hk
      simp only [t, dif_pos hk]
      exact h ⟨k, hk⟩
    · intro h k
      have := h k.1 k.2
      simpa only [t, dif_pos k.2] using this
  have mt : ∀ k ∈ Finset.range n, MeasurableSet (t k) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.1 hk
    simp only [t, dif_pos hk']
    exact hs _
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ => ν) mt, Finset.prod_range (fun k => ν (t k))]
  apply Finset.prod_congr rfl
  intro k _
  simp only [t, dif_pos k.2]

theorem coordinate_measurable {R : Type*} [MeasurableSpace R] (k : ℕ) :
    Measurable (fun ω : ℕ → R => ω k) := measurable_pi_apply k

/-! ## The graph-level limit theorem -/

/-- **Graph-level jump-clock limit.**  For the manuscript's graph, `M = 2Δ` labels, the table `Γ.table`
and the infinite iid product of `tickLaw` (`X_k` the `k`-th coordinate row), for `a > 0` there is
`θ ∈ [a/(2Δ), 1/2]`, the jump count over `n` ticks divided by `n` tends to `θ` a.s., and the
inverse clock converges locally uniformly to `t/θ`.  `ClockSplice` is the remaining input. -/
theorem jump_clock_graph_limit {G I : Type*} [AddCommGroup G] [Fintype I] [Nonempty I]
    (Γ : PeriodicGraph G I) [NeZero (2 * Γ.Δ)] (a : ℝ≥0∞) (ha : a ≤ 1) (ha0 : a ≠ 0) (o : I)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ClockSplice Γ.table (tickLaw I (Fin (2 * Γ.Δ)) a ha) o C) :
    ∃ θ : ℝ, a.toReal / (2 * Γ.Δ : ℕ) ≤ θ ∧ θ ≤ 1 / 2 ∧ 0 < θ ∧
      (∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => tickLaw I (Fin (2 * Γ.Δ)) a ha)),
        Tendsto (fun n : ℕ =>
          countAt Γ.table o (fun (k : ℕ) (ω' : ℕ → Rows I (Fin (2 * Γ.Δ))) => ω' k) n ω / (n : ℝ))
          atTop (𝓝 θ)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => tickLaw I (Fin (2 * Γ.Δ)) a ha)),
        ∀ T' ε : ℝ, 0 ≤ T' → 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ t ∈ Set.Icc (0 : ℝ) T',
            |(invClock (fun n => countAt Γ.table o
                (fun (k : ℕ) (ω' : ℕ → Rows I (Fin (2 * Γ.Δ))) => ω' k) n ω) ⌊(n : ℝ) * t⌋₊ : ℝ) / n
              - t / θ| ≤ ε := by
  have h := jump_clock_inverse_limit_tickLaw (T := Γ.table) Γ.positiveRate a ha ha0 o C hC0 hC
    (P := Measure.infinitePi (fun _ : ℕ => tickLaw I (Fin (2 * Γ.Δ)) a ha))
    (X := fun (k : ℕ) (ω' : ℕ → Rows I (Fin (2 * Γ.Δ))) => ω' k)
    (fun k => coordinate_measurable k)
    (fun n => coordinate_law (tickLaw I (Fin (2 * Γ.Δ)) a ha) n)
  simpa [Fintype.card_fin] using h

#print axioms ORRW.Theorem11.JumpClock.PeriodicGraph.positiveRate
#print axioms ORRW.Theorem11.JumpClock.PeriodicGraph.edge_genuine
#print axioms ORRW.Theorem11.JumpClock.coordinate_law
#print axioms ORRW.Theorem11.JumpClock.jump_clock_graph_limit

end ORRW.Theorem11.JumpClock
