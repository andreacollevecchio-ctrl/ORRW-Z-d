import GenuineJumpConclusions

open scoped Classical
namespace ORRW.ManuscriptGeometry
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum
variable {d : ℕ} {I : Type*}

/-- Embed each unordered edge of the absolute initial marking in real
cell coordinates and place the origin at the current cell. -/
noncomputable def relativeMarks (v : IntCell d × I) (H : Marks (IntCell d) I) :
    Marks (Cell d) I :=
  H.image (fun e => edgeShift I (latticePoint v.1) (liftEdge e))

theorem relativeEdge_injective (v : IntCell d × I) :
    Function.Injective (fun e : Sym2 (IntCell d × I) =>
      edgeShift I (latticePoint v.1) (liftEdge e)) := by
  intro a b h
  apply liftEdge_injective
  simpa only [edgeUnshift_edgeShift] using
    congrArg (edgeUnshift I (latticePoint v.1)) h

theorem relativeMarks_card (v : IntCell d × I) (H : Marks (IntCell d) I) :
    (relativeMarks v H).card = H.card :=
  Finset.card_image_of_injective H (relativeEdge_injective v)

theorem relativeMarks_incident (v w : IntCell d × I) (H : Marks (IntCell d) I) :
    s((0, v.2), (latticePoint (w.1-v.1), w.2)) ∈ relativeMarks v H ↔ s(v,w) ∈ H := by
  have h := Finset.mem_image_of_mem (f := fun e =>
    edgeShift I (latticePoint v.1) (liftEdge e)) (s := H) (a := s(v,w))
  have eq : edgeShift I (latticePoint v.1) (liftEdge s(v,w)) =
      s((0, v.2), (latticePoint (w.1-v.1), w.2)) := by
    rw [liftEdge_pair, embed_sub, edgeShift, Sym2.map_pair_eq]
    simp
  rw [← eq]
  exact ⟨fun h' => by
    obtain ⟨e,he,ee⟩ := Finset.mem_image.mp h'
    rwa [← relativeEdge_injective v ee], h⟩

end ORRW.ManuscriptGeometry
