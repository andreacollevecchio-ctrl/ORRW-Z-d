import DirectJumpVariance

/-! A finite observation of each infinite proposal stream keeps the first
accepted direction for every possible incident marking simultaneously. -/
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Classical ENNReal
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.GridCoupling
open ORRW.Theorem11.GridCoupling.GenuineJump
open private ORRW.Theorem11.GridCoupling.GenuineJump.direction_unique from GenuineJumpPathRetry
open private ORRW.FreshLatticeSymmetry.NN.atom_init ORRW.FreshLatticeSymmetry.NN.trail_snoc from JumpRowPathAtoms

variable {d : ℕ}
abbrev Choices (d : ℕ) := (Dir d → Bool) → Option (Dir d)
instance choicesMeasurableSpace : MeasurableSpace (Choices d) := ⊤
instance choicesSingleton : MeasurableSingletonClass (Choices d) := ⟨fun _ => trivial⟩

noncomputable def observe (v : JumpRow d) (old : Dir d → Bool) : Option (Dir d) :=
  if h : ∃ u, v ∈ directionEvent old u then some h.choose else none

theorem observe_eq {v : JumpRow d} {old : Dir d → Bool} {u : Dir d}
    (h : v ∈ directionEvent old u) : observe v old=some u := by
  have ex : ∃ l, v ∈ directionEvent old l := ⟨u,h⟩
  rw [observe,dif_pos ex]
  exact congrArg some (ORRW.Theorem11.GridCoupling.GenuineJump.direction_unique old ex.choose_spec h)

theorem measurable_observe : Measurable (observe (d := d) : JumpRow d → Choices d) := by
  apply measurable_to_countable'
  intro c
  have entry (o : Dir d → Bool) : MeasurableSet {v : JumpRow d | observe v o=c o} := by
    cases eq : c o with
    | none =>
      have h : {v : JumpRow d | observe v o=none}=(⋃ u,directionEvent o u)ᶜ := by
        ext v; simp [observe]
      rw [h]; exact (MeasurableSet.iUnion fun u => direction_meas o u).compl
    | some u =>
      have h : {v : JumpRow d | observe v o=some u}=directionEvent o u := by
        ext v; constructor
        · intro ok; change observe v o=some u at ok
          unfold observe at ok
          split at ok
          next ex => exact (Option.some.inj ok) ▸ ex.choose_spec
          next => contradiction
        · exact observe_eq
      rw [h]; exact direction_meas o u
  have eq : (observe (d := d) : JumpRow d → Choices d) ⁻¹' {c} =
      ⋂ o, {v : JumpRow d | observe v o=c o} := by
    ext v; simp [funext_iff]
  rw [eq]; exact MeasurableSet.iInter entry

noncomputable def choiceLaw [NeZero d] (a : ℝ≥0∞) (ha : a≤1) : Measure (Choices d) :=
  (rowLaw' (Dir d) a ha).map observe
instance [NeZero d] (a : ℝ≥0∞) (ha : a≤1) : IsProbabilityMeasure (choiceLaw (d := d) a ha) :=
  isProbabilityMeasure_map measurable_observe.aemeasurable

theorem choices_preserving [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (n : ℕ) :
    MeasurePreserving (fun (v : Fin n → JumpRow d) j => observe (v j))
      (jumpRowsLaw d a ha n) (iid (choiceLaw a ha) n) :=
  measurePreserving_pi _ _ (fun _ => ⟨measurable_observe,rfl⟩)

abbrev MarkedSite (d : ℕ) := Zd d × LatticeMarks d

noncomputable def jumpStep (s : MarkedSite d) (c : Choices d) : MarkedSite d :=
  match c (fun u => decide (edgeFrom s.1 u ∈ s.2)) with
  | none => s
  | some u => (s.1+stepVec u,insert (edgeFrom s.1 u) s.2)

noncomputable def jumpRun (s : MarkedSite d) (w : List (Choices d)) := w.foldl jumpStep s

theorem choiceRun_on_atom (H : LatticeMarks d) (n : ℕ) (z : Fin n → Dir d) (v : Fin n → JumpRow d)
    (ok : v ∈ pathAtom (latticeOld H) z) :
    jumpRun (0,H) (List.ofFn (fun j => observe (v j))) =
      ((trail 0 (List.ofFn z)).1,H ∪ (trail 0 (List.ofFn z)).2) := by
  induction n with
  | zero => simp [jumpRun,trail]
  | succ n ih =>
    let us := List.ofFn (fun j : Fin n => z j.castSucc)
    let u := z (Fin.last n)
    have word : List.ofFn z = us++[u] := by simpa only [List.concat_eq_append] using List.ofFn_succ' z
    have pref : (List.ofFn z).take n=us := by rw [word]; simp [us]
    have last := ok (Fin.last n) (Set.mem_univ _)
    change v (Fin.last n) ∈ directionEvent (latticeOld H ((List.ofFn z).take n)) u at last
    rw [pref] at last
    have obs := observe_eq last
    have h := ih _ _ (ORRW.FreshLatticeSymmetry.NN.atom_init ok)
    rw [List.ofFn_succ' (fun j => observe (v j)),List.concat_eq_append,jumpRun,List.foldl_append]
    change jumpStep (jumpRun (0,H) (List.ofFn (fun j : Fin n => observe (v j.castSucc)))) _=_
    rw [h,word,ORRW.FreshLatticeSymmetry.NN.trail_snoc]
    change (match observe (v (Fin.last n)) (latticeOld H us) with
      | none => ((trail 0 us).1,H ∪ (trail 0 us).2)
      | some l => ((trail 0 us).1+stepVec l,insert (edgeFrom (trail 0 us).1 l) (H ∪ (trail 0 us).2)))=_
    simp [obs,Finset.union_insert]

theorem choice_position_ae [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (n : ℕ) :
    ∀ᵐ v ∂jumpRowsLaw d a ha n,
      (jumpRun (0,∅) (List.ofFn (fun j => observe (v j)))).1 = rowPosition n v := by
  filter_upwards [path_atoms_cover a ha ap (latticeOld ∅) n] with v hv
  obtain ⟨z,hz⟩ := hv
  have base : start0 d = latticeState 0 ∅ := by simp [start0,latticeState]
  rw [choiceRun_on_atom ∅ n z v hz,rowPosition,run_rowHistory,base,rowDrive_on_atom ∅ n z v hz]
  rfl

#print axioms measurable_observe
#print axioms choices_preserving
#print axioms choiceRun_on_atom
#print axioms choice_position_ae
end ORRW.FreshLatticeSymmetry.NN
