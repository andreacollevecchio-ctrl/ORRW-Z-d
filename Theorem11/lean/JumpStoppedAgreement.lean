import JumpChoiceRows
import GlobalSpliceRetry

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal Classical
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.GridCoupling.GenuineJump
open private ORRW.FreshLatticeSymmetry.NN.atom_prefix from JumpRowOccupation
variable {d : ℕ}

def shiftSite (b : Zd d) (s : MarkedSite d) : MarkedSite d :=
  (b+s.1,s.2.image (Sym2.map (fun x => b+x)))

private theorem shifted_edge (b x : Zd d) (H : LatticeMarks d) (u : Dir d) :
    edgeFrom (b+x) u ∈ H.image (Sym2.map (fun x => b+x)) ↔ edgeFrom x u ∈ H := by
  have inj : Function.Injective (fun x : Zd d => b+x) := fun _ _ => add_left_cancel
  have e : Sym2.map (fun x => b+x) (edgeFrom x u)=edgeFrom (b+x) u := by simp [edgeFrom,add_assoc]
  rw [← e,Finset.mem_image]; exact ⟨fun ⟨_,h,eq⟩ => Sym2.map.injective inj eq ▸ h,fun h => ⟨_,h,rfl⟩⟩

private theorem jumpStep_shift (b : Zd d) (s : MarkedSite d) (c : Choices d) :
    jumpStep (shiftSite b s) c=shiftSite b (jumpStep s c) := by
  obtain ⟨x,H⟩ := s
  unfold jumpStep shiftSite
  simp only [shifted_edge]
  cases c (fun u => decide (edgeFrom x u ∈ H)) with
  | none => rfl
  | some u => simp [Finset.image_insert,edgeFrom,add_assoc]

theorem jumpRun_shift (b : Zd d) (s : MarkedSite d) (w : List (Choices d)) :
    jumpRun (shiftSite b s) w=shiftSite b (jumpRun s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons r rs ih => exact (congrArg (fun z => jumpRun z rs) (jumpStep_shift b s r)).trans (ih _)

def recenteredMarks (s : MarkedSite d) : LatticeMarks d :=
  s.2.image (Sym2.map (fun x => x-s.1))

theorem recoverSite (s : MarkedSite d) : shiftSite s.1 (0,recenteredMarks s)=s := by
  obtain ⟨x,H⟩ := s
  have e : Sym2.map (fun z : Zd d => x+z) ∘ Sym2.map (fun z => z-x)=id := by
    funext z; rw [Function.comp_apply,Sym2.map_map]
    have h : (fun z : Zd d => x+z) ∘ (fun z => z-x)=id := by funext z; simp [Function.comp_def]
    rw [h,Sym2.map_id]
  simp [shiftSite,recenteredMarks,Finset.image_image,e]

def agreement (s₁ s₂ : MarkedSite d) (n : ℕ) : Set (Fin n → Choices d) :=
  {v | ∀ t ≤ n, (jumpRun s₁ ((List.ofFn v).take t)).1-s₁.1 =
                  (jumpRun s₂ ((List.ofFn v).take t)).1-s₂.1}

private theorem prefix_move {n : ℕ} (z : Fin n → Dir d) (v : Fin n → JumpRow d)
    (s : MarkedSite d) (ok : v ∈ pathAtom (latticeOld (recenteredMarks s)) z) (t : ℕ) (ht : t≤n) :
    (jumpRun s ((List.ofFn (fun j => observe (v j))).take t)).1 - s.1 = (trail 0 ((List.ofFn z).take t)).1 := by
  let p := proposalPrefix t ht v
  let q := proposalPrefix t ht z
  have h := choiceRun_on_atom _ t q p (ORRW.FreshLatticeSymmetry.NN.atom_prefix ht _ ok)
  have e : List.ofFn (fun j => observe (p j)) = (List.ofFn (fun j => observe (v j))).take t :=
    prefixList ht (fun j => observe (v j))
  rw [e,show List.ofFn q = _ from prefixList ht z] at h
  conv_lhs => arg 1; arg 1; arg 1; rw [← recoverSite s]
  rw [jumpRun_shift,h]
  simp [shiftSite]

/-- All jumps in the unread block have the same translated displacements
for both marked walks. Only visits of the fresh reference to the support
of either recentered mark set are charged. -/
theorem jump_agreement_green [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (half : 1/2≤a.toReal)
    (s₁ s₂ : MarkedSite d) (n : ℕ) (A : Finset (Zd d)) (g : Zd d → ℝ)
    (cover : ∀ x u, edgeFrom x u ∈ recenteredMarks s₁ ∪ recenteredMarks s₂ → x ∈ A)
    (green : ∀ x ∈ A, (∑ j : Fin n,(law d a ha).real {ω | Wpos d j.val ω=x})≤g x) :
    Real.exp (-(4*(1-a.toReal)*(∑ x ∈ A,g x))) ≤
      (iid (choiceLaw a ha) n).real (agreement s₁ s₂ n) := by
  let P := jumpRowsLaw d a ha n
  let H : LatticeMarks d := ∅
  let old := latticeOld H
  let visits := fun z : Fin n → Dir d => Finset.univ.filter (fun j => departure z j ∈ A)
  let allPaths : Finset (Fin n → Dir d) := Finset.univ
  have ap : 0<a := by by_contra! h; have h0 := nonpos_iff_eq_zero.mp h; simp [h0] at half; linarith
  have mass : 1 ≤ P.real (⋃ z ∈ allPaths,pathAtom old z) := by
    have eq : (⋃ z ∈ allPaths,pathAtom old z) =ᵐ[P] (Set.univ : Set _) := by
      filter_upwards [path_atoms_cover a ha ap old n] with v hv
      apply propext
      change (v ∈ ⋃ z ∈ allPaths,pathAtom old z) ↔ v ∈ Set.univ
      simp [allPaths,hv]
    rw [measureReal_congr eq,measureReal_univ_eq_one]
  have card (z : Fin n → Dir d) : ((visits z).card:ℝ) =
      ∑ x ∈ A, ∑ j : Fin n, if departure z j=x then (1:ℝ) else 0 := by
    rw [Finset.sum_comm]
    change (((Finset.univ.filter _).card : ℕ) : ℝ)=_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp [Finset.sum_ite_eq]
  have mean : (∑ z ∈ allPaths,P.real (pathAtom old z)*((visits z).card:ℝ)) ≤ ∑ x ∈ A,g x := by
    simp_rw [card,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x hx
    simpa only [allPaths,← Finset.mul_sum,← jump_departure_occupation a ha ap n x] using green x hx
  have nn : 0≤∑ x ∈ A,g x := Finset.sum_nonneg fun x hx => (Finset.sum_nonneg (fun _ _ => measureReal_nonneg)).trans (green x hx)
  have bound := jump_path_retry a ha half old visits allPaths 1 _ (by norm_num) nn mass mean
  simp only [div_one,one_mul] at bound
  apply bound.trans
  simp only [Measure.real]
  rw [← (choices_preserving a ha n).measure_preimage
    (Set.to_countable (agreement s₁ s₂ n)).measurableSet.nullMeasurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v hv
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hv
  obtain ⟨_,hz⟩ := Set.mem_iUnion.mp hz
  have other (s : MarkedSite d) (hs : recenteredMarks s ⊆ recenteredMarks s₁ ∪ recenteredMarks s₂) :
      v ∈ pathAtom (latticeOld (recenteredMarks s)) z := by
    apply (forced_path_agrees old (latticeOld (recenteredMarks s)) visits z ?_ hz).2
    intro j out; funext u
    have no : edgeFrom (departure z j) u ∉ recenteredMarks s := by
      intro h; exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cover _ _ (hs h)⟩)
    simpa [old,H,latticeOld,departure] using (show decide (edgeFrom (departure z j) u ∈ (trail 0 ((List.ofFn z).take j.val)).2) =
      decide (edgeFrom (departure z j) u ∈ recenteredMarks s ∪ (trail 0 ((List.ofFn z).take j.val)).2) by simp [no])
  intro t ht
  exact (prefix_move z v s₁ (other s₁ Finset.subset_union_left) t ht).trans
    (prefix_move z v s₂ (other s₂ Finset.subset_union_right) t ht).symm

#print axioms jumpRun_shift
#print axioms jump_agreement_green
end ORRW.FreshLatticeSymmetry.NN
