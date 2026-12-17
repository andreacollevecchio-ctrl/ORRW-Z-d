import JumpRowPathAtoms

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Classical ENNReal
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.JumpClock ORRW.Theorem11.GridCoupling
open ORRW.Theorem11.GridCoupling.GenuineJump ORRW.Theorem11.Coupling
variable {d : ℕ}
local notation "T" => latticeTable d
local notation "s₀" => start0 d

private theorem atom_meas {n : ℕ} (old : List (Dir d) → Dir d → Bool) (z : Fin n → Dir d) :
    MeasurableSet (pathAtom old z) := MeasurableSet.pi (Set.to_countable _) (fun _ _ => direction_meas _ _)

private theorem accept_ae [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) :
    ∀ᵐ v ∂rowLaw' (Dir d) a ha, ∀ old : Dir d → Bool, ∃ u, v ∈ directionEvent old u := by
  apply ae_all_iff.mpr
  intro old
  let good := ⋃ k,hits (acceptable old)ᶜ (acceptable old) k
  have mg : MeasurableSet good := MeasurableSet.iUnion fun _ =>
    MeasurableSet.pi (Set.to_countable _) fun _ _ => (Set.to_countable _).measurableSet
  have aeG : ∀ᵐ v ∂rowLaw' (Dir d) a ha, v ∈ good :=
    (mem_ae_iff_prob_eq_one mg).mpr (genuineJumpLaw old a ha ap).2
  filter_upwards [aeG] with v hv
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hv
  refine ⟨(v k).1,Set.mem_iUnion.mpr ⟨k,?_⟩⟩
  intro t ht
  have h := hk t ht
  by_cases eq : t=k
  · subst t; simp only [if_pos rfl] at h ⊢
    cases e : old (v k).1 <;> simp_all [acceptedAt,acceptable,Prod.ext_iff]
  · simpa only [if_neg eq] using h

private theorem exists_atom (old : List (Dir d) → Dir d → Bool) (n : ℕ) (v : Fin n → JumpRow d)
    (ok : ∀ j o, ∃ u, v j ∈ directionEvent o u) : ∃ z, v ∈ pathAtom old z := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (fun j => v j.castSucc) (fun j => ok j.castSucc)
    obtain ⟨u,hu⟩ := ok (Fin.last n) (old (List.ofFn z))
    let w : Fin (n+1) → Dir d := ORRW.Theorem11.JumpClock.Interleaving.snocM z u
    have word : List.ofFn w = List.ofFn z ++ [u] := by
      rw [List.ofFn_succ',List.concat_eq_append]
      simp [w,ORRW.Theorem11.JumpClock.Interleaving.snocM]
    refine ⟨w,fun j _ => ?_⟩
    refine Fin.lastCases ?_ (fun k => ?_) j
    · change v (Fin.last n) ∈ directionEvent (old ((List.ofFn w).take n)) (w (Fin.last n))
      have eq : (List.ofFn w).take n=List.ofFn z := by rw [word]; simp
      rw [eq]; simpa only [w,ORRW.Theorem11.JumpClock.Interleaving.snocM,Fin.snoc_last] using hu
    · change v k.castSucc ∈ directionEvent (old ((List.ofFn w).take k.val)) (w k.castSucc)
      have eq : (List.ofFn w).take k.val=(List.ofFn z).take k.val := by
        rw [word,List.take_append_of_le_length]; simp [k.isLt.le]
      rw [eq]; simpa [w,ORRW.Theorem11.JumpClock.Interleaving.snocM] using hz k (Set.mem_univ _)

theorem path_atoms_cover [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a)
    (old : List (Dir d) → Dir d → Bool) (n : ℕ) :
    ∀ᵐ v ∂jumpRowsLaw d a ha n, ∃ z, v ∈ pathAtom old z := by
  have all : ∀ᵐ v ∂jumpRowsLaw d a ha n, ∀ (j : Fin n) o, ∃ u, v j ∈ directionEvent o u :=
    ae_all_iff.mpr fun j => (coordinateLaw (rowLaw' (Dir d) a ha) j).quasiMeasurePreserving.ae (accept_ae a ha ap)
  exact all.mono fun v => exists_atom old n v

private theorem atom_prefix {n t : ℕ} (ht : t≤n) (H : LatticeMarks d)
    {v : Fin n → JumpRow d} {z : Fin n → Dir d} (ok : v ∈ pathAtom (latticeOld H) z) :
    proposalPrefix t ht v ∈ pathAtom (latticeOld H) (proposalPrefix t ht z) := by
  intro j _
  have h := ok (Fin.castLE ht j) (Set.mem_univ _)
  change v (Fin.castLE ht j) ∈ directionEvent (latticeOld H ((List.ofFn (proposalPrefix t ht z)).take j.val))
    (z (Fin.castLE ht j))
  rwa [prefixList,List.take_take,Nat.min_eq_left j.isLt.le]

private theorem prefix_position {n t : ℕ} (ht : t≤n)
    {v : Fin n → JumpRow d} {z : Fin n → Dir d} (ok : v ∈ pathAtom (latticeOld ∅) z) :
    rowPosition t (proposalPrefix t ht v) = (trail 0 ((List.ofFn z).take t)).1 := by
  have sub := atom_prefix ht ∅ ok
  have st := rowDrive_on_atom ∅ _ _ _ sub
  have init : latticeState (0 : Zd d) ∅ = s₀ := by simp [latticeState,start0]
  rw [init,prefixList] at st
  exact (congrArg Prod.fst (run_rowHistory t _)).trans (congrArg Prod.fst st)

theorem rowPrefix_law [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) {n t : ℕ} (ht : t≤n) :
    IdentDistrib (fun v => rowPosition t (proposalPrefix t ht v)) (Wpos d t) (jumpRowsLaw d a ha n) (law d a ha) := by
  have m : Measurable (proposalPrefix (A := JumpRow d) t ht) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have rho := rowPosition_law (d := d) a ha ap t
  have mp := extension_prefix_law (rowLaw' (Dir d) a ha) ht
  have f : Measurable (rowPosition (d := d) t) := by
    letI : MeasurableSpace (JumpWord d) := ⊤
    letI : MeasurableSingletonClass (JumpWord d) := ⟨fun _ => trivial⟩
    exact (measurable_of_countable (fun p : JumpWord d => (run T s₀ p).1)).comp (measurable_jumpRowHistory t)
  refine ⟨(f.comp m).aemeasurable,rho.aemeasurable_snd,?_⟩
  change Measure.map (rowPosition t ∘ proposalPrefix t ht) _ = _
  rw [← Measure.map_map f m,show (jumpRowsLaw d a ha n).map (proposalPrefix t ht) = jumpRowsLaw d a ha t from mp]
  exact rho.map_eq

/-- The mass-weighted count on fresh reference path atoms is exactly the
finite Green sum of the chronological genuine-jump walk. At horizon n the
departures are numbered 0 through n-1. -/
theorem jump_departure_occupation [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (n : ℕ) (x : Zd d) :
    let μ := jumpRowsLaw d a ha n
    (∑ z : Fin n → Dir d, μ.real (pathAtom (latticeOld ∅) z) *
      (∑ j, if departure z j=x then (1:ℝ) else 0)) =
    ∑ j : Fin n,(law d a ha).real {ω | Wpos d j.val ω=x} := by
  intro μ
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let E := Finset.univ.filter (fun z : Fin n → Dir d => departure z j=x)
  let atom := pathAtom (latticeOld (∅ : LatticeMarks d)) (n := n)
  have sum : (∑ z, μ.real (atom z) * (if departure z j=x then 1 else 0)) = ∑ z ∈ E, μ.real (atom z) := by
    simp [E,Finset.sum_filter]
  rw [sum,←measureReal_biUnion_finset (f := atom) (fun _ _ _ _ h => path_disjoint _ h) (fun z _ => atom_meas _ z)]
  let Y := fun v : Fin n → JumpRow d => rowPosition j.val (proposalPrefix j.val j.isLt.le v)
  have eq : (⋃ z ∈ E, atom z) =ᵐ[μ] ({v | Y v=x} : Set _) := by
    filter_upwards [path_atoms_cover a ha ap (latticeOld (∅ : LatticeMarks d)) n] with v ⟨z,hz⟩
    apply propext
    constructor
    · intro h
      obtain ⟨u,hu⟩ := Set.mem_iUnion.mp h
      obtain ⟨he,hv⟩ := Set.mem_iUnion.mp hu
      exact (prefix_position j.isLt.le hv).trans (Finset.mem_filter.mp he).2
    · intro h
      have pos := prefix_position j.isLt.le hz
      have jx : departure z j=x := pos.symm.trans h
      exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,jx⟩,hz⟩⟩
  rw [measureReal_congr eq]
  exact congrArg ENNReal.toReal ((rowPrefix_law a ha ap j.isLt.le).measure_mem_eq (measurableSet_singleton x))

/-- Marked versus fresh agreement expressed using cellwise Green estimates for
the actual chronological jump chain at the strictly earlier departure times. -/
theorem marked_fresh_jump_retry [NeZero d] {n : ℕ} (H : LatticeMarks d) (A : Finset (Zd d))
    (g : Zd d → ℝ) (cover : ∀ x u, edgeFrom x u ∈ H → x ∈ A)
    (a : ℝ≥0∞) (ha : a≤1) (half : 1/2≤a.toReal) (E : Finset (Fin n → Dir d))
    (p : ℝ) (hp : 0<p) :
    let μ := jumpRowsLaw d a ha n
    p ≤ μ.real (⋃ z ∈ E,pathAtom (latticeOld ∅) z) →
    (∀ x ∈ A, (∑ j : Fin n,(law d a ha).real {ω | Wpos d j.val ω=x}) ≤ g x) →
    p*Real.exp (-(4*(1-a.toReal)*(∑ x ∈ A,g x)/p)) ≤
      μ.real (⋃ z ∈ E,pathAtom (latticeOld ∅) z ∩ pathAtom (latticeOld H) z) := by
  intro μ mass green
  have ap : 0<a := by by_contra! h; have h0 := nonpos_iff_eq_zero.mp h; simp [h0] at half; linarith
  apply marked_retry_of_cell_bounds ∅ H A g (fun x u h => cover x u (by simpa using h)) a ha half E p hp mass
  intro x hx
  rw [jump_departure_occupation a ha ap n x]
  exact green x hx

#print axioms path_atoms_cover
#print axioms rowPrefix_law
#print axioms jump_departure_occupation
#print axioms marked_fresh_jump_retry
end ORRW.FreshLatticeSymmetry.NN
