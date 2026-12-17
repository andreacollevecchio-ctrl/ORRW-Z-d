import AbsoluteMarkTransitions
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace ORRW.ManuscriptGeometry.ManuscriptGraph
open ORRW.Theorem11.Coupling ORRW.Theorem11.JumpClock ORRW.Theorem11.ProposalArrays
open ORRW.Theorem11.PathMaximum
variable {d : ℕ} {I : Type*}
local notation "V" => IntCell d × I
local notation "M" => Marks (IntCell d) I

/-- The weights in the introduction of ORRW.tex. -/
noncomputable def edgeWeight (G : ManuscriptGraph d I) (a : ℝ≥0∞)
    (v : V) (H : M) (w : V) : ℝ≥0∞ :=
  if G.Adj v w then (if s(v,w) ∈ H then a⁻¹ else 1) else 0

/-- Path probability defined solely by graph adjacency, reinforcement
and the successive insertions of crossed undirected edges. The list
contains the destinations after the initial vertex. -/
noncomputable def pathProbability (G : ManuscriptGraph d I) (a : ℝ≥0∞) :
    (V) → M → List (V) → ℝ≥0∞
  | _, _, [] => 1
  | v, H, w :: p =>
    G.edgeWeight a v H w / (∑ z ∈ G.neighbors v, G.edgeWeight a v H z) *
      pathProbability G a w (insert s(v,w) H) p

variable [Fintype I] (G : ManuscriptGraph d I) (hd : 0 < d)
local notation "L" => Fin (2*PeriodicGraph.Δ (periodic G hd))
local notation "R" => Rows I L
local notation "T" => PeriodicGraph.table (periodic G hd)
variable [NeZero (2*(G.periodic hd).Δ)] (a : ℝ≥0∞) (ha : a ≤ 1)
local notation "ν" => tickLaw I L a ha

theorem crossingRow_mass (ap : 0 < a) (v : V) (H : M) (w : V) :
    ν (G.crossingRow hd v H w) =
      ((Fintype.card L : ℝ≥0∞)⁻¹ * a) * G.edgeWeight a v H w := by
  by_cases adj : G.Adj v w
  · let z : {u // u ∈ (G.periodic hd).nbr v.2} :=
      ⟨(latticePoint (w.1-v.1),w.2),
       (G.mem_periodic_nbr_embed hd _ _ _).mpr ((G.adj_origin_iff v w).mp adj)⟩
    let l := (G.periodic hd).lab v.2 z
    have label (k : L) : T v.2 k = some (latticePoint (w.1-v.1),w.2) ↔ k = l := by
      rw [(G.periodic hd).table_eq_some]
      constructor
      · rintro ⟨y,rfl,e⟩
        have yz : y = z := Subtype.ext e
        rw [yz]
      · rintro rfl
        exact ⟨z,rfl,rfl⟩
    let A : Finset L := {l}
    let ρ := (PMF.uniformOfFintype L).toMeasure.prod (PMF.bernoulli a ha).toMeasure
    by_cases old : s(v,w) ∈ H
    · have eq : G.crossingRow hd v H w = {r : R | r v.2 ∈
          ((A : Set L) ×ˢ (Set.univ : Set Bool))} := by
        ext r
        simp [crossingRow,A,label,old]
      rw [eq,show ν = Measure.pi (fun _ : I => ρ) from rfl,
        pi_coord_mass ρ v.2,show ρ ((A : Set L) ×ˢ (Set.univ : Set Bool)) = _
          from row_mass_univ a ha A,edgeWeight,if_pos adj,if_pos old,
          mul_assoc,ENNReal.mul_inv_cancel ap.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top ha)]
      simp [A]
    · have eq : G.crossingRow hd v H w = {r : R | r v.2 ∈
          ((A : Set L) ×ˢ ({true} : Set Bool))} := by
        ext r
        simp [crossingRow,A,label,old,Prod.ext_iff]
      rw [eq,show ν = Measure.pi (fun _ : I => ρ) from rfl,
        pi_coord_mass ρ v.2,show ρ ((A : Set L) ×ˢ ({true} : Set Bool)) = _
          from row_mass_true a ha A,edgeWeight,if_pos adj,if_neg old]
      simp [A]
  · have empty : G.crossingRow hd v H w = ∅ :=
      Set.eq_empty_of_forall_not_mem fun _ h => adj (G.crossingRow_adj hd h)
    rw [empty,measure_empty,edgeWeight,if_neg adj,mul_zero]

theorem jumpSet_mass (ap : 0 < a) (v : V) (H : M) :
    ν (jumpSet T (placed v H)) =
      ((Fintype.card L : ℝ≥0∞)⁻¹ * a) * ∑ z ∈ G.neighbors v, G.edgeWeight a v H z := by
  have total : jumpSet T (placed v H) = ⋃ w ∈ G.neighbors v, G.crossingRow hd v H w := by
    ext r
    simp only [mem_iUnion]
    constructor
    · intro go
      rcases G.row_cases hd v H r with stay | ⟨w,h⟩
      · exact (go (congrArg vertex stay.symm)).elim
      exact ⟨w,(G.mem_neighbors v w).mpr (G.crossingRow_adj hd h),h⟩
    · rintro ⟨w,_,h⟩
      exact G.crossingRow_moves hd h
  have dj : (G.neighbors v : Set (V)).PairwiseDisjoint (G.crossingRow hd v H) := by
    intro x _ y _ ne
    apply Set.disjoint_left.mpr
    intro r hx hy
    exact ne (liftVertex_injective (((G.jump_iff_crossingRow hd v H x r).mpr hx).2.symm.trans
      ((G.jump_iff_crossingRow hd v H y r).mpr hy).2))
  rw [total,measure_biUnion_finset dj (fun _ _ => (Set.to_countable _).measurableSet),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => G.crossingRow_mass hd a ha ap v H z

theorem jumpSet_pos (ap : 0 < a) (v : V) (H : M) :
    0 < ν (jumpSet T (placed v H)) := by
  have pos := ENNReal.toReal_pos ap.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
  have card : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have h := (div_pos pos card).trans_le
    (jump_prob_bounds T (G.periodic hd).positiveRate a ha (placed v H)).1
  exact (ENNReal.toReal_pos_iff.mp h).1

end ORRW.ManuscriptGeometry.ManuscriptGraph
