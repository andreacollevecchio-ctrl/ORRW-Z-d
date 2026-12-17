import RecordedFreshCentreBound
import PositiveCovariance
import MarkedReturnBound
import PeriodicGreenPotential
import PeriodicGraphStoppedVisits

/-!
# The marked-site estimate on a periodic real-cell table

`T : Table (Cell d) I L` has all displacements in `ℤ^d ⊂ ℝ^d` (`LatticeTable T`).  We pull it back to the
integer table `latticePullback T : Table (Fin d → ℤ) I L` with the *same* labels, so the proposal
law `tickLaw I L a ha` is literally the same measure on both sides (no relabelling, no change of law).

For an arbitrary real start `z = (x, i, H)` (`x` not necessarily a lattice point, `H` an arbitrary finite
set of marked edges, possibly containing edges that are not lattice edges) the integer start is
`(0, i, H.preimage liftEdge)`.  The invariant `Related x z z₁`
  * `z.1 = x + latticePoint z₁.1`,   * same type,   * `liftEdge e ∈ z.2.2 ↔ e ∈ z₁.2.2` for every integer edge `e`
is preserved by every tick (`related_tick`): the accept/reject test `e ∈ marks ∨ coin` only ever looks at
the lattice-edge `e` of the current proposal, and the relative shift of marks commutes with `liftEdge`.
Hence the real walk is `x + latticePoint (integer walk)` and its visit counts at `u` equal the integer
visit counts at the corresponding lattice cell (and vanish at cells outside `x + ℤ^d`).
The Green potentials of the integer table come from `periodicCellGreenPotential`, and
`lemma34ForMarkedProposalsUniform` finishes the estimate.

Nothing from the final ORRW Green bound is used.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.Theorem11.Occupation

/-! ## 1. Lattice coordinates -/

section Lattice
variable {d : ℕ}

theorem latticePoint_injective : Function.Injective (latticePoint : (Fin d → ℤ) → Cell d) := by
  intro x y h
  funext j
  have h' := congrArg (fun v : Cell d => v j) h
  simpa [latticePoint] using h'

theorem latticePoint_neg (x : Fin d → ℤ) : latticePoint (-x) = -latticePoint x := by
  ext j
  simp [latticePoint]

/-- Integer coordinates of a lattice point (a junk value off the lattice). -/
noncomputable def latticeCoord (d : ℕ) : Cell d → (Fin d → ℤ) := Function.invFun latticePoint

theorem latticeCoord_point (x : Fin d → ℤ) : latticeCoord d (latticePoint x) = x :=
  Function.leftInverse_invFun latticePoint_injective x

theorem latticeCoord_zero : latticeCoord d 0 = 0 := by
  simpa using latticeCoord_point (0 : Fin d → ℤ)

end Lattice

/-! ## 2. The integer pullback of a lattice table -/

section Pullback
variable {d : ℕ} {I L : Type*}

/-- The table in integer coordinates, with the same labels. -/
noncomputable def latticePullback (T : Table (Cell d) I L) (i : I) (l : L) :
    Option ((Fin d → ℤ) × I) :=
  (T i l).map (fun p => (latticeCoord d p.1, p.2))

theorem pullback_none {T : Table (Cell d) I L} {i : I} {l : L}
    (h : latticePullback T i l = none) : T i l = none := by
  cases hT : T i l with
  | none => rfl
  | some p => simp [latticePullback, hT] at h

theorem pullback_some {T : Table (Cell d) I L} (lat : LatticeTable T) {i : I} {l : L}
    {δ : Fin d → ℤ} {j : I} (h : latticePullback T i l = some (δ, j)) :
    T i l = some (latticePoint δ, j) := by
  cases hT : T i l with
  | none => simp [latticePullback, hT] at h
  | some p =>
    obtain ⟨w, hw⟩ := lat i l p.1 p.2 hT
    have e0 : latticePullback T i l = some (w, p.2) := by
      simp [latticePullback, hT, hw, latticeCoord_point]
    rw [e0] at h
    have e1 : w = δ ∧ p.2 = j := by simpa using h
    obtain ⟨e2, e3⟩ := e1
    subst e2
    subst e3
    exact congrArg some (Prod.ext hw rfl)

theorem move_lattice {T : Table (Cell d) I L} (lat : LatticeTable T) (i : I) (l : L) :
    ∃ w : Fin d → ℤ, (move T i l).1 = latticePoint w := by
  cases h : T i l with
  | none => exact ⟨0, by simp [move, h]⟩
  | some p =>
    obtain ⟨w, hw⟩ := lat i l p.1 p.2 h
    exact ⟨w, by simp [move, h, hw]⟩

theorem move_pullback (T : Table (Cell d) I L) (i : I) (l : L) :
    move (latticePullback T) i l = (latticeCoord d (move T i l).1, (move T i l).2) := by
  cases h : T i l with
  | none => simp [move, latticePullback, h, latticeCoord_zero]
  | some p => simp [move, latticePullback, h]

end Pullback

/-! ## 3. Ticks of the pulled-back table -/

section TickLemmas
variable {G : Type*} [AddCommGroup G] {I L : Type*}

theorem tick_none {T : Table G I L} {r : Rows I L} {x : G} {i : I} {H : Marks G I}
    (ht : T i (r i).1 = none) : tick T r (x, i, H) = (x, i, H) := by
  simp [tick, localTick, ht]

/-- Relative shift of an edge when the base cell moves by `g`. -/
def edgeShift (J : Type*) (g : G) : Sym2 (G × J) → Sym2 (G × J) :=
  Sym2.map (fun v => (v.1 - g, v.2))

/-- Inverse of `edgeShift`. -/
def edgeUnshift (J : Type*) (g : G) : Sym2 (G × J) → Sym2 (G × J) :=
  Sym2.map (fun v => (v.1 + g, v.2))

theorem tick_yes {T : Table G I L} {r : Rows I L} {x : G} {i : I} {H : Marks G I} {δ : G} {j : I}
    (ht : T i (r i).1 = some (δ, j)) (yes : s((0, i), (δ, j)) ∈ H ∨ (r i).2 = true) :
    tick T r (x, i, H) = (x + δ, j, (insert s((0, i), (δ, j)) H).image (edgeShift I δ)) := by
  simp [tick, localTick, ht, yes, edgeShift]

theorem tick_no {T : Table G I L} {r : Rows I L} {x : G} {i : I} {H : Marks G I} {δ : G} {j : I}
    (ht : T i (r i).1 = some (δ, j)) (no : ¬ (s((0, i), (δ, j)) ∈ H ∨ (r i).2 = true)) :
    tick T r (x, i, H) = (x, i, H) := by
  simp [tick, localTick, ht, no]

theorem edgeShift_edgeUnshift (g : G) (a : Sym2 (G × I)) :
    edgeShift I g (edgeUnshift I g a) = a := by
  unfold edgeShift edgeUnshift
  rw [Sym2.map_map]
  have e : ((fun v : G × I => (v.1 - g, v.2)) ∘ (fun v : G × I => (v.1 + g, v.2))) = id := by
    funext v
    simp
  rw [e]
  exact congrFun Sym2.map_id a

theorem edgeUnshift_edgeShift (g : G) (a : Sym2 (G × I)) :
    edgeUnshift I g (edgeShift I g a) = a := by
  unfold edgeShift edgeUnshift
  rw [Sym2.map_map]
  have e : ((fun v : G × I => (v.1 + g, v.2)) ∘ (fun v : G × I => (v.1 - g, v.2))) = id := by
    funext v
    simp
  rw [e]
  exact congrFun Sym2.map_id a

end TickLemmas

/-! ## 4. The simulation invariant -/

section Simulation
variable {d : ℕ} {I L : Type*}

/-- Lattice vertices embedded in real cells. -/
noncomputable def liftVertex {d : ℕ} {I : Type*} (v : (Fin d → ℤ) × I) : Cell d × I := (latticePoint v.1, v.2)

/-- Lattice edges embedded in real cells. -/
noncomputable def liftEdge {d : ℕ} {I : Type*} : Sym2 ((Fin d → ℤ) × I) → Sym2 (Cell d × I) :=
  Sym2.map liftVertex

theorem liftVertex_injective : Function.Injective (liftVertex : (Fin d → ℤ) × I → Cell d × I) := by
  intro a b h
  have h' := Prod.mk.inj h
  exact Prod.ext (latticePoint_injective h'.1) h'.2

theorem liftEdge_injective : Function.Injective (liftEdge : Sym2 ((Fin d → ℤ) × I) → Sym2 (Cell d × I)) :=
  Sym2.map.injective liftVertex_injective

theorem liftEdge_pair (a b : (Fin d → ℤ) × I) :
    liftEdge s(a, b) = s((latticePoint a.1, a.2), (latticePoint b.1, b.2)) :=
  Sym2.map_pair_eq liftVertex a b

theorem liftEdge_edgeShift (δ : Fin d → ℤ) (e : Sym2 ((Fin d → ℤ) × I)) :
    liftEdge (edgeShift I δ e) = edgeShift I (latticePoint δ) (liftEdge e) := by
  unfold liftEdge edgeShift
  rw [Sym2.map_map, Sym2.map_map]
  congr 1
  funext v
  simp [liftVertex, latticePoint_sub]

theorem liftEdge_edgeUnshift (δ : Fin d → ℤ) (e : Sym2 ((Fin d → ℤ) × I)) :
    liftEdge (edgeUnshift I δ e) = edgeUnshift I (latticePoint δ) (liftEdge e) := by
  unfold liftEdge edgeUnshift
  rw [Sym2.map_map, Sym2.map_map]
  congr 1
  funext v
  simp [liftVertex, latticePoint_add]

/-- The real state `s` is the lattice state `s₁` seen from the base point `x₀`, with the marks of `s`
restricted to lattice edges equal to the marks of `s₁`. -/
abbrev Related (x₀ : Cell d) (s : Cell d × I × Marks (Cell d) I)
    (s₁ : (Fin d → ℤ) × I × Marks (Fin d → ℤ) I) : Prop :=
  s.1 = x₀ + latticePoint s₁.1 ∧ s.2.1 = s₁.2.1 ∧
    ∀ e : Sym2 ((Fin d → ℤ) × I), liftEdge e ∈ s.2.2 ↔ e ∈ s₁.2.2

theorem related_tick {T : Table (Cell d) I L} (lat : LatticeTable T) (r : Rows I L)
    {x₀ : Cell d} {s : Cell d × I × Marks (Cell d) I}
    {s₁ : (Fin d → ℤ) × I × Marks (Fin d → ℤ) I} (h : Related x₀ s s₁) :
    Related x₀ (tick T r s) (tick (latticePullback T) r s₁) := by
  obtain ⟨x, i, H⟩ := s
  obtain ⟨y, j₁, H₁⟩ := s₁
  obtain ⟨hx, hi, hm⟩ := h
  have hx' : x = x₀ + latticePoint y := hx
  have hi' : i = j₁ := hi
  have hm' : ∀ e : Sym2 ((Fin d → ℤ) × I), liftEdge e ∈ H ↔ e ∈ H₁ := hm
  subst hi'
  cases h1 : latticePullback T i (r i).1 with
  | none =>
    have h0 : T i (r i).1 = none := pullback_none h1
    rw [tick_none (T := T) h0, tick_none (T := latticePullback T) h1]
    exact ⟨hx', rfl, hm'⟩
  | some q =>
    obtain ⟨δ, j⟩ := q
    have h2 : T i (r i).1 = some (latticePoint δ, j) := pullback_some lat h1
    have he : liftEdge s(((0 : Fin d → ℤ), i), (δ, j)) = s(((0 : Cell d), i), (latticePoint δ, j)) := by
      rw [liftEdge_pair]
      simp
    have yesIff : (s(((0 : Cell d), i), (latticePoint δ, j)) ∈ H ∨ (r i).2 = true) ↔
        (s(((0 : Fin d → ℤ), i), (δ, j)) ∈ H₁ ∨ (r i).2 = true) := by
      rw [← he]
      exact or_congr_left (hm' _)
    by_cases yes : s(((0 : Fin d → ℤ), i), (δ, j)) ∈ H₁ ∨ (r i).2 = true
    · have yes' : s(((0 : Cell d), i), (latticePoint δ, j)) ∈ H ∨ (r i).2 = true := yesIff.2 yes
      rw [tick_yes (T := T) h2 yes', tick_yes (T := latticePullback T) h1 yes]
      refine ⟨?_, rfl, ?_⟩
      · change x + latticePoint δ = x₀ + latticePoint (y + δ)
        rw [hx', latticePoint_add]
        abel
      · intro e
        simp only [Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨a, ha, hae⟩
          have ha1 : a = liftEdge (edgeUnshift I δ e) := by
            rw [liftEdge_edgeUnshift, ← hae, edgeUnshift_edgeShift]
          refine ⟨edgeUnshift I δ e, ?_, edgeShift_edgeUnshift _ _⟩
          rcases ha with ha | ha
          · left
            apply liftEdge_injective
            rw [← ha1, ha, he]
          · right
            exact (hm' (edgeUnshift I δ e)).1 (by rw [← ha1]; exact ha)
        · rintro ⟨a₁, ha₁, hae⟩
          refine ⟨liftEdge a₁, ?_, ?_⟩
          · rcases ha₁ with ha₁ | ha₁
            · left
              rw [ha₁, he]
            · right
              exact (hm' _).2 ha₁
          · rw [← liftEdge_edgeShift, hae]
    · have no' : ¬ (s(((0 : Cell d), i), (latticePoint δ, j)) ∈ H ∨ (r i).2 = true) :=
        fun hh => yes (yesIff.1 hh)
      rw [tick_no (T := T) h2 no', tick_no (T := latticePullback T) h1 yes]
      exact ⟨hx', rfl, hm'⟩

theorem related_run {T : Table (Cell d) I L} (lat : LatticeTable T) (rows : List (Rows I L))
    {x₀ : Cell d} {s : Cell d × I × Marks (Cell d) I}
    {s₁ : (Fin d → ℤ) × I × Marks (Fin d → ℤ) I} (h : Related x₀ s s₁) :
    Related x₀ (run T s rows) (run (latticePullback T) s₁ rows) := by
  induction rows generalizing s s₁ with
  | nil => exact h
  | cons r rs ih => exact ih (related_tick lat r h)

/-- The integer start corresponding to an arbitrary real start: the origin cell, the same type, and the
marks that lie in the image of the lattice. -/
noncomputable def pullbackStart (z : Cell d × I × Marks (Cell d) I) :
    (Fin d → ℤ) × I × Marks (Fin d → ℤ) I :=
  (0, z.2.1, z.2.2.preimage liftEdge liftEdge_injective.injOn)

theorem related_start (z : Cell d × I × Marks (Cell d) I) : Related z.1 z (pullbackStart z) := by
  refine ⟨?_, rfl, ?_⟩
  · simp [pullbackStart]
  · intro e
    exact (Finset.mem_preimage (hf := liftEdge_injective.injOn) (x := e)).symm

/-- The real walk is the base point plus the lattice image of the integer walk. -/
theorem markedProposalCell_pullback {T : Table (Cell d) I L} (lat : LatticeTable T)
    (z : Cell d × I × Marks (Cell d) I) {N : ℕ} (w : Fin N → Rows I L) (t : ℕ) :
    markedProposalCell T z w t =
      z.1 + latticePoint (markedProposalCell (latticePullback T) (pullbackStart z) w t) :=
  (related_run lat ((List.ofFn w).take t) (related_start z)).1

end Simulation

/-! ## 5. Visit counts -/

section Visits

theorem cellVisits_comp_inj {X Y : Type*} (f : X → Y) (hf : Function.Injective f) (Z : ℕ → X)
    (u : X) (n : ℕ) : cellVisits (fun t => f (Z t)) (f u) n = cellVisits Z u n := by
  induction n with
  | zero => simp [cellVisits]
  | succ n ih => simp [cellVisits, ih, hf.eq_iff]

theorem cellVisits_zero_of_ne {X : Type*} (Y : ℕ → X) (u : X) (h : ∀ t, Y t ≠ u) (n : ℕ) :
    cellVisits Y u n = 0 := by
  induction n with
  | zero => simp [cellVisits]
  | succ n ih => simp [cellVisits, ih, h n]

/-- A walk `x + latticePoint (Z t)` visiting some real cell more than `c ≥ 0` times visits some lattice
cell more than `c` times (cells off `x + ℤ^d` are never visited). -/
theorem exists_visits_pullback {d : ℕ} (x : Cell d) (Z : ℕ → Fin d → ℤ) (c : ℝ) (hc : 0 ≤ c) (n : ℕ)
    (h : ∃ u : Cell d, c < (cellVisits (fun t => x + latticePoint (Z t)) u n : ℝ)) :
    ∃ u₁ : Fin d → ℤ, c < (cellVisits Z u₁ n : ℝ) := by
  obtain ⟨u, hu⟩ := h
  by_cases hrange : ∃ u₁, u = x + latticePoint u₁
  · obtain ⟨u₁, rfl⟩ := hrange
    refine ⟨u₁, ?_⟩
    have inj : Function.Injective (fun p : Fin d → ℤ => x + latticePoint p) :=
      fun a b hab => latticePoint_injective (add_left_cancel hab)
    have e : cellVisits (fun t => x + latticePoint (Z t)) (x + latticePoint u₁) n =
        cellVisits Z u₁ n := cellVisits_comp_inj (fun p => x + latticePoint p) inj Z u₁ n
    rwa [e] at hu
  · have zero : cellVisits (fun t => x + latticePoint (Z t)) u n = 0 :=
      cellVisits_zero_of_ne _ u (fun t ht => hrange ⟨Z t, ht.symm⟩) n
    rw [zero, Nat.cast_zero] at hu
    exact absurd hu (not_lt.2 hc)

end Visits

/-! ## 6. The estimate from integer Green potentials -/

section Estimate
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
  [MeasurableSingletonClass L]

/-- The marked-cell maximum estimate on the real-cell periodic table, uniformly over the real starting
point and the finite initial marking, from bounded finite-energy integer Green potentials of the pulled-back
table.  The threshold in `h` comes before `a` and `z`; no factor `a^{-|H|}` appears. -/
theorem marked_site_of_pullback_potentials {T : Table (Cell d) I L} (lat : LatticeTable T)
    (B E A : ℝ) (B0 : 0 ≤ B) (E0 : 0 ≤ E)
    (potentials : ∀ u : Fin d → ℤ, Nonempty (CellGreenPotential (latticePullback T) u B E)) :
    ∀ᶠ h : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1 / 2 ≤ a.toReal →
      ∀ z : Cell d × I × Marks (Cell d) I,
        (iid (tickLaw I L a ha) (h + 1)).real
          {w | ∃ u, (h : ℝ) ^ (0.6 : ℝ) < (cellVisits (markedProposalCell T z w) u (h + 1) : ℝ)} ≤
          (h : ℝ) ^ (-A) := by
  filter_upwards [lemma34ForMarkedProposalsUniform (latticePullback T) B E A B0 E0 potentials] with h hh
  intro a ha half z
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hh a ha half (pullbackStart z))
  intro w hw
  obtain ⟨u, hu⟩ := hw
  have e : markedProposalCell T z w = fun t => z.1 +
      latticePoint (markedProposalCell (latticePullback T) (pullbackStart z) w t) :=
    funext (markedProposalCell_pullback lat z w)
  rw [e] at hu
  exact exists_visits_pullback z.1 (fun t => markedProposalCell (latticePullback T) (pullbackStart z) w t)
    ((h : ℝ) ^ (0.6 : ℝ)) (Real.rpow_nonneg (Nat.cast_nonneg h) _) (h + 1) ⟨u, hu⟩

end Estimate

/-! ## 7. Integer Green potentials of the pulled-back periodic table -/

section ReversalData
variable {d : ℕ} {I L : Type*}

/-- Reverse proposal labels of a periodic table: an involution of `I × L` sending a label to the label
of the reverse edge.  (For `Γ.table` this is `Γ.reverseLabel`, see `periodicReversal`.) -/
structure PeriodicReversal (T : Table (Cell d) I L) where
  rev : I × L ≃ I × L
  involutive : Function.Involutive rev
  reverseType : ∀ p : I × L, (rev p).1 = (move T p.1 p.2).2
  reverseMove : ∀ p : I × L, (move T (rev p).1 (rev p).2).1 = -(move T p.1 p.2).1

end ReversalData

section Potentials
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]

/-- Bounded finite-energy Green potentials, at every cell, for the integer pullback of a connected,
reversible lattice table (dimension `d ≥ 3`). -/
theorem pullback_potentials (hd : 3 ≤ d) {T : Table (Cell d) I L} (lat : LatticeTable T)
    (connected : LatticeConnected T) (rv : PeriodicReversal T) :
    ∃ B E : ℝ, 0 ≤ B ∧ 0 ≤ E ∧
      ∀ u : Fin d → ℤ, Nonempty (CellGreenPotential (latticePullback T) u B E) := by
  have rt' : ∀ p : I × L, (rv.rev p).1 = (move (latticePullback T) p.1 p.2).2 := by
    intro p
    rw [move_pullback]
    exact rv.reverseType p
  have rd' : ∀ p : I × L, (move (latticePullback T) (rv.rev p).1 (rv.rev p).2).1 =
      -(move (latticePullback T) p.1 p.2).1 := by
    intro p
    obtain ⟨w, hw⟩ := move_lattice lat p.1 p.2
    rw [move_pullback, move_pullback]
    change latticeCoord d (move T (rv.rev p).1 (rv.rev p).2).1 = -latticeCoord d (move T p.1 p.2).1
    rw [rv.reverseMove p, hw, ← latticePoint_neg, latticeCoord_point, latticeCoord_point]
  have conn : ProposalTableConnected (latticePullback T) := by
    intro x y
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) (connected x y)
    obtain ⟨l, hl⟩ := hab
    refine ⟨l, ?_⟩
    have h1 : latticePullback T a.2 l = some (b.1 - a.1, b.2) := by
      unfold latticePullback
      rw [hl, ← latticePoint_sub]
      simp [latticeCoord_point]
    simp [proposalEndpoint, h1]
  exact periodicCellGreenPotential hd
    (reversibleProposalOfLabelReversal (latticePullback T) rv.rev rv.involutive rt' rd')
    (fun i j => proposalTranslationPathOfConnected conn i (periodicUnit j))

end Potentials

/-! ## 8. Reverse labels of a periodic graph table -/

section GraphReversal
variable {d : ℕ} {I : Type*} [Fintype I]
open ORRW.Theorem11.JumpClock

theorem reverseLabel_move' (Γ : PeriodicGraph (Cell d) I) (hs : Γ.Undirected)
    (p : I × Fin (2 * Γ.Δ)) :
    (Γ.reverseLabel hs p).1 = (move Γ.table p.1 p.2).2 ∧
      (move Γ.table (Γ.reverseLabel hs p).1 (Γ.reverseLabel hs p).2).1 =
        -(move Γ.table p.1 p.2).1 := by
  obtain ⟨i, l⟩ := p
  cases e : Γ.table i l with
  | none => simp [Γ.reverseLabel_unused hs i l e, move, e]
  | some w =>
    obtain ⟨⟨⟨δ, j⟩, hw⟩, rfl, rfl⟩ := Γ.table_eq_some.1 e
    simp [Γ.reverseLabel_used hs hw, move, Γ.table_lab, e]

/-- The reverse-label data of the proposal table of an undirected periodic graph on real cells
(the manuscript call site's `undirected` hypothesis). -/
noncomputable def periodicReversal (Γ : PeriodicGraph (Cell d) I)
    (undirected : ∀ i g j, (g, j) ∈ Γ.nbr i → (-g, i) ∈ Γ.nbr j) : PeriodicReversal Γ.table :=
  let hs : Γ.Undirected := fun i j δ h => undirected i δ j h
  { rev := (Γ.reverseLabel_involutive hs).toPerm (Γ.reverseLabel hs)
    involutive := Γ.reverseLabel_involutive hs
    reverseType := fun p => (reverseLabel_move' Γ hs p).1
    reverseMove := fun p => (reverseLabel_move' Γ hs p).2 }

end GraphReversal

#print axioms latticePoint_injective
#print axioms related_tick
#print axioms markedProposalCell_pullback
#print axioms exists_visits_pullback
#print axioms marked_site_of_pullback_potentials
#print axioms pullback_potentials
#print axioms periodicReversal

end ORRW.Theorem11.Coupling
