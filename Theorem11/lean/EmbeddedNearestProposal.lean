import JumpVarianceFromReadyAt
import LocalPolicyReadyWindows

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The real-coordinate version of the signed-direction proposal table. It uses
the very same label and coin as the integer walk, including on a hold. -/
def embeddedDirections (e : Zd d →+ E) : Table E Unit (Dir d) :=
  fun _ l => some (e (stepVec l), ())

private def embedV (e : Zd d →+ E) (p : Zd d × Unit) : E × Unit := (e p.1,p.2)
private noncomputable def embedMarks (e : Zd d →+ E) (H : Marks (Zd d) Unit) :=
  H.image (Sym2.map (embedV e))
private noncomputable def embedState (e : Zd d →+ E) (s : Zd d × Unit × Marks (Zd d) Unit) :=
  (e s.1,s.2.1,embedMarks e s.2.2)

set_option maxHeartbeats 1200000 in
private theorem embedded_tick (e : Zd d →+ E) (inj : Function.Injective e)
    (s : Zd d × Unit × Marks (Zd d) Unit) (row : Rows Unit (Dir d)) :
    tick (embeddedDirections e) row (embedState e s) = embedState e (tick (latticeTable d) row s) := by
  classical
  obtain ⟨x,⟨⟩,H⟩ := s
  let v := stepVec (row ()).1
  let edge : Sym2 (Zd d × Unit) := s((0,()),(v,()))
  have vi : Function.Injective (embedV e) := fun p q h =>
    Prod.ext (inj (congrArg Prod.fst h)) (Subsingleton.elim ..)
  have imageEdge : Sym2.map (embedV e) edge = s((0,()),(e v,())) := by
    simp [edge,Sym2.map_pair_eq,embedV]
  have mem : s((0,()),(e v,())) ∈ embedMarks e H ↔ edge ∈ H := by
    rw [← imageEdge]
    change Sym2.map (embedV e) edge ∈ H.image (Sym2.map (embedV e)) ↔ edge ∈ H
    constructor
    · intro hm
      obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hm
      rwa [← Sym2.map.injective vi eq]
    · exact Finset.mem_image_of_mem _
  let shiftZ := fun p : Zd d × Unit => (p.1-v,p.2)
  let shiftE := fun p : E × Unit => (p.1-e v,p.2)
  have comm : Sym2.map shiftE ∘ Sym2.map (embedV e) =
      Sym2.map (embedV e) ∘ Sym2.map shiftZ := by
    funext a
    simp only [Function.comp_apply,Sym2.map_map]
    congr 1
    funext p
    simp [shiftZ,shiftE,embedV]
  by_cases go : edge ∈ H ∨ (row ()).2 = true
  · have yes : s((0,()),(e v,())) ∈ embedMarks e H ∨ (row ()).2 = true := go.imp mem.mpr id
    have left := localTick_pos (r := row) (embedMarks e H)
      (show embeddedDirections e () (row ()).1 = some (e v,()) from rfl) yes
    have right := localTick_pos (r := row) H (show latticeTable d () (row ()).1 = some (v,()) from rfl) go
    change (e x + (localTick _ row () (embedMarks e H)).1, (localTick _ row () (embedMarks e H)).2) =
      embedState e (x + (localTick _ row () H).1, (localTick _ row () H).2)
    rw [left,right]
    refine Prod.ext (by simp [embedState]) (Prod.ext rfl ?_)
    dsimp only [embedState,embedMarks]
    rw [← imageEdge]
    simp only [Finset.image_insert,Finset.image_image]
    ext q
    simp only [Finset.mem_insert,Finset.mem_image]
    let f := Sym2.map shiftE ∘ Sym2.map (embedV e)
    let g := Sym2.map (embedV e) ∘ Sym2.map shiftZ
    change (q = f edge ∨ ∃ a ∈ H, f a = q) ↔ (q = g edge ∨ ∃ a ∈ H, g a = q)
    rw [show f = g from comm]
  · have no : ¬(s((0,()),(e v,())) ∈ embedMarks e H ∨ (row ()).2 = true) :=
      fun z => go (z.imp mem.mp id)
    have left := localTick_neg (r := row) (embedMarks e H)
      (show embeddedDirections e () (row ()).1 = some (e v,()) from rfl) no
    have right := localTick_neg (r := row) H (show latticeTable d () (row ()).1 = some (v,()) from rfl) go
    change (e x + (localTick _ row () (embedMarks e H)).1, (localTick _ row () (embedMarks e H)).2) =
      embedState e (x + (localTick _ row () H).1, (localTick _ row () H).2)
    rw [left,right]
    simp [embedState]

private theorem embedded_run (e : Zd d →+ E) (inj : Function.Injective e)
    (s : Zd d × Unit × Marks (Zd d) Unit) (p : List (Rows Unit (Dir d))) :
    run (embeddedDirections e) (embedState e s) p = embedState e (run (latticeTable d) s p) := by
  induction p generalizing s with
  | nil => rfl
  | cons r p ih =>
    change run _ (tick _ r _) p = embedState e (run _ (tick _ r _) p)
    rw [embedded_tick e inj,ih]

/-- The whole observed prefix agrees on the same proposal word, through its endpoint. -/
theorem embedded_prefix_position [NeZero d] (e : Zd d →+ E) (inj : Function.Injective e)
    (ω : Stream d) {m t : ℕ} (ht : t ≤ m) :
    pos (embeddedDirections e) () (List.ofFn (restr m ω)) t = e (tickPosition ω t) := by
  have start : embedState e (start0 d) = (0,(),∅) := by simp [embedState,start0,embedMarks]
  have take : (prefixRows ω m).take t = prefixRows ω t := by
    apply List.ext_getElem <;> simp [prefixRows,ht,Nat.min_eq_left ht]
  unfold pos tickPosition
  rw [← prefixRows_eq, take,← start,embedded_run e inj]
  rfl

#print axioms embedded_prefix_position
end ORRW.FreshLatticeSymmetry.NN
