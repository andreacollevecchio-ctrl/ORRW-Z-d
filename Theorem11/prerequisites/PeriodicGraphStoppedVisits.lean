import PeriodicProposalRealization
import PeriodicGreenPotential
import Mathlib.Combinatorics.SimpleGraph.Path

/-!
# Visits to a cell after a stopping time on an undirected periodic graph

The neighbours of a vertex are labelled independently at each type. The label for a
reverse edge can therefore differ from the forward label. Unused labels give holds
and are fixed by reversal. The final estimate uses one lower cutoff for the window
length throughout the reinforcement interval and for every finite initial marking.
-/

open Filter MeasureTheory
open scoped Classical ENNReal

namespace ORRW.Theorem11.JumpClock.PeriodicGraph

open ORRW.Theorem11 ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Occupation
open ORRW.Theorem11.Coupling ORRW.Theorem11.TypeSynchronization

variable {G I : Type*} [AddCommGroup G] (Γ : PeriodicGraph G I)

/-- A neighbour at displacement δ gives a neighbour in the opposite direction
after translating the endpoint back to the origin cell. -/
def Undirected : Prop :=
  ∀ (i j : I) (δ : G), (δ, j) ∈ Γ.nbr i → (-δ, i) ∈ Γ.nbr j

/-- The undirected periodic graph with the prescribed origin-cell neighbour lists. -/
def toSimpleGraph (hs : Γ.Undirected) : SimpleGraph (G × I) where
  Adj v w := (w.1 - v.1, w.2) ∈ Γ.nbr v.2
  symm := by
    intro v w hvw
    simpa only [neg_sub] using hs v.2 w.2 (w.1 - v.1) hvw
  loopless := by
    intro v
    simpa only [sub_self] using Γ.loopFree v.2

/-- Simultaneous translation of both cell coordinates preserves adjacency. -/
def TranslationInvariant (g : SimpleGraph (G × I)) : Prop :=
  ∀ (z : G) (v w : G × I), g.Adj v w → g.Adj (z + v.1, v.2) (z + w.1, w.2)

/-- Read the neighbour lists directly from the graph at its origin cell.
Connectedness on a nontrivial vertex set rules out isolated vertices. -/
noncomputable def ofSimpleGraph (g : SimpleGraph (G × I)) [g.LocallyFinite] [Nontrivial (G × I)]
    (hc : g.Connected) : PeriodicGraph G I where
  nbr i := g.neighborFinset (0, i)
  loopFree i := g.not_mem_neighborFinset_self (0, i)
  hasNbr i := by
    obtain ⟨y, hy⟩ := exists_ne ((0 : G), i)
    obtain ⟨path⟩ := hc ((0 : G), i) y
    cases path with
    | nil => exact (hy rfl).elim
    | cons hedge _ => exact ⟨_, (g.mem_neighborFinset _ _).2 hedge⟩

theorem ofSimpleGraph_undirected (g : SimpleGraph (G × I)) [g.LocallyFinite] [Nontrivial (G × I)]
    (hc : g.Connected) (htrans : TranslationInvariant g) : (ofSimpleGraph g hc).Undirected := by
  intro i j δ h
  apply (g.mem_neighborFinset _ _).2
  have hadj := (g.mem_neighborFinset (0, i) (δ, j)).1 h
  simpa using htrans (-δ) (δ, j) (0, i) hadj.symm

/-- Reconstructing the periodic graph from its origin-cell lists recovers the given graph. -/
theorem toSimpleGraph_ofSimpleGraph (g : SimpleGraph (G × I)) [g.LocallyFinite]
    [Nontrivial (G × I)] (hc : g.Connected) (htrans : TranslationInvariant g) :
    (ofSimpleGraph g hc).toSimpleGraph (ofSimpleGraph_undirected g hc htrans) = g := by
  ext v w
  change ((w.1 - v.1, w.2) ∈ g.neighborFinset (0, v.2)) ↔ g.Adj v w
  rw [g.mem_neighborFinset]
  constructor
  · intro h
    simpa [sub_eq_add_neg, add_left_comm, add_comm, add_assoc] using
      htrans v.1 (0, v.2) (w.1 - v.1, w.2) h
  · intro h
    simpa [sub_eq_add_neg, add_comm] using htrans (-v.1) v w h

variable [Fintype I]

theorem table_lab (i : I) {w : G × I} (hw : w ∈ Γ.nbr i) :
    Γ.table i (Γ.lab i ⟨w, hw⟩) = some w :=
  Γ.table_eq_some.2 ⟨⟨w, hw⟩, rfl, rfl⟩

private theorem neighbour_of_table {i : I} {l : Fin (2 * Γ.Δ)} {w : G × I}
    (h : Γ.table i l = some w) : w ∈ Γ.nbr i := by
  obtain ⟨v, _, rfl⟩ := Γ.table_eq_some.1 h
  exact v.property

/-- Return the reverse edge label, or the very same label for a hold. -/
noncomputable def reverseLabel (hs : Γ.Undirected) (p : I × Fin (2 * Γ.Δ)) :
    I × Fin (2 * Γ.Δ) :=
  match h : Γ.table p.1 p.2 with
  | none => p
  | some (δ, j) => (j, Γ.lab j ⟨(-δ, p.1), hs p.1 j δ (Γ.neighbour_of_table h)⟩)

theorem reverseLabel_unused (hs : Γ.Undirected) (i : I) (l : Fin (2 * Γ.Δ))
    (h : Γ.table i l = none) : Γ.reverseLabel hs (i, l) = (i, l) := by
  unfold reverseLabel
  split <;> simp_all

theorem reverseLabel_used (hs : Γ.Undirected) {i j : I} {δ : G} (hw : (δ, j) ∈ Γ.nbr i) :
    Γ.reverseLabel hs (i, Γ.lab i ⟨(δ, j), hw⟩) =
      (j, Γ.lab j ⟨(-δ, i), hs i j δ hw⟩) := by
  have h := Γ.table_lab i hw
  unfold reverseLabel
  split
  next he => simp_all
  next δ' j' he =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans h))
    rfl

theorem reverseLabel_involutive (hs : Γ.Undirected) :
    Function.Involutive (Γ.reverseLabel hs) := by
  rintro ⟨i, l⟩
  cases e : Γ.table i l with
  | none => rw [Γ.reverseLabel_unused hs i l e, Γ.reverseLabel_unused hs i l e]
  | some w =>
    obtain ⟨⟨⟨δ, j⟩, hw⟩, rfl, rfl⟩ := Γ.table_eq_some.1 e
    rw [Γ.reverseLabel_used hs hw, Γ.reverseLabel_used hs (hs _ _ _ hw)]
    simp

private theorem reverseLabel_move (hs : Γ.Undirected) (p : I × Fin (2 * Γ.Δ)) :
    (Γ.reverseLabel hs p).1 = (move Γ.table p.1 p.2).2 ∧
      (move Γ.table (Γ.reverseLabel hs p).1 (Γ.reverseLabel hs p).2).1 =
        -(move Γ.table p.1 p.2).1 := by
  obtain ⟨i, l⟩ := p
  cases e : Γ.table i l with
  | none => simp [Γ.reverseLabel_unused hs i l e, move, e]
  | some w =>
    obtain ⟨⟨⟨δ, j⟩, hw⟩, rfl, rfl⟩ := Γ.table_eq_some.1 e
    simp [Γ.reverseLabel_used hs hw, move, Γ.table_lab, e]

/-- Reversal of all directed proposals on the translated graph. -/
noncomputable def reversibleTable (hs : Γ.Undirected) : ReversibleProposalTable Γ.table :=
  reversibleProposalOfLabelReversal Γ.table
    ⟨Γ.reverseLabel hs, Γ.reverseLabel hs, Γ.reverseLabel_involutive hs, Γ.reverseLabel_involutive hs⟩
    (Γ.reverseLabel_involutive hs) (fun p => (Γ.reverseLabel_move hs p).1)
    (fun p => (Γ.reverseLabel_move hs p).2)

/-- Every edge of the simple graph can be traversed by one proposal. -/
theorem endpoint_of_adj (hs : Γ.Undirected) {v w : G × I} (h : (Γ.toSimpleGraph hs).Adj v w) :
    ∃ l, proposalEndpoint Γ.table (v, l) = w := by
  obtain ⟨x, i⟩ := v
  obtain ⟨y, j⟩ := w
  change (y - x, j) ∈ Γ.nbr i at h
  exact ⟨Γ.lab i ⟨(y - x, j), h⟩, by simp [proposalEndpoint, Γ.table_lab, add_comm]⟩

theorem proposalTableConnected (hs : Γ.Undirected) (hc : (Γ.toSimpleGraph hs).Connected) :
    ProposalTableConnected Γ.table := by
  intro x y
  obtain ⟨path⟩ := hc x y
  induction path with
  | nil => exact .refl
  | cons edge _ ih => exact (Relation.ReflTransGen.single (Γ.endpoint_of_adj hs edge)).trans ih

/-- For any desired power A, one window cutoff works for all a in [1/2,1],
all initial marks, and all observed stopping histories of positive probability. -/
theorem stoppedCellVisits {d : ℕ} (hd : 3 ≤ d) [Nonempty I] (g : SimpleGraph ((Fin d → ℤ) × I))
    [g.LocallyFinite] (hc : g.Connected) (htrans : TranslationInvariant g) (A : ℝ) :
    letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    let Λ := ofSimpleGraph g hc
    letI : NeZero (2 * Λ.Δ) := ⟨Λ.two_Δ_ne_zero⟩
    ∀ᶠ h : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1 / 2 ≤ a.toReal →
      ∀ (z : (Fin d → ℤ) × I × Marks (Fin d → ℤ) I) (N : ℕ)
        (τ : (Fin N → Rows I (Fin (2 * Λ.Δ))) → ℕ), ProposalStoppingRule τ →
        ∀ (w₀ : Fin N → Rows I (Fin (2 * Λ.Δ))), τ w₀ + (h + 1) ≤ N →
          let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
          let μ := iid (tickLaw I (Fin (2 * Λ.Δ)) a ha) N
          μ S ≠ 0 → (ProbabilityTheory.cond μ S).real
            {w | ∃ u, (h : ℝ) ^ (0.6 : ℝ) <
              (cellVisits (fun t => markedProposalCell Λ.table z w (τ w + t)) u (h + 1) : ℝ)}
            ≤ (h : ℝ) ^ (-A) := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let Λ := ofSimpleGraph g hc
  let hs := ofSimpleGraph_undirected g hc htrans
  have connected : (Λ.toSimpleGraph hs).Connected := by
    exact (toSimpleGraph_ofSimpleGraph g hc htrans).symm ▸ hc
  letI : NeZero (2 * Λ.Δ) := ⟨Λ.two_Δ_ne_zero⟩
  obtain ⟨B, E, hB, hE, potentials⟩ := periodicCellGreenPotential hd (Λ.reversibleTable hs)
    (fun i j => proposalTranslationPathOfConnected (Λ.proposalTableConnected hs connected) i (periodicUnit j))
  exact lemma34AfterMarkedProposalStopUniform Λ.table B E A hB hE potentials

#print axioms reverseLabel_involutive
#print axioms proposalTableConnected
#print axioms stoppedCellVisits

end ORRW.Theorem11.JumpClock.PeriodicGraph
