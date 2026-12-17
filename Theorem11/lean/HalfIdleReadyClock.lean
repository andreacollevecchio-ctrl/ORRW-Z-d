import PeriodicNearestGreenTransfer

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
variable {E L : Type*} [NormedAddCommGroup E]

private def gateOf (r : Rows Unit (L × Bool)) : Bool := (r ()).1.2
private def ungate (r : Rows Unit (L × Bool)) : Rows Unit L := fun i => ((r i).1.1,(r i).2)

/-- Remove the unused-label ticks. Rejected active proposals remain in the word. -/
def activeProposals (p : List (Rows Unit (L × Bool))) : List (Rows Unit L) :=
  (p.filter gateOf).map ungate

def activeClock (p : List (Rows Unit (L × Bool))) (t : ℕ) := (activeProposals (p.take t)).length

private theorem active_run (T : Table E Unit L) (s) (p : List (Rows Unit (L×Bool))) :
    run (halfIdleTable T) s p = run T s (activeProposals p) := by
  have rows : p.map (fun j => gateRow (gateOf j) (ungate j)) = p := by
    have idrow (r : Rows Unit (L×Bool)) : gateRow (gateOf r) (ungate r) = r := by
      funext i
      cases i
      rfl
    simp_rw [idrow]
    exact List.map_id p
  simpa only [rows,activeProposals] using run_gate_indices T s p gateOf ungate

private theorem active_append (p q : List (Rows Unit (L×Bool))) :
    activeProposals (p++q) = activeProposals p ++ activeProposals q := by
  simp [activeProposals]

theorem halfIdle_pos_clock (T : Table E Unit L) (p : List (Rows Unit (L×Bool))) (t : ℕ) :
    pos (halfIdleTable T) () p t = pos T () (activeProposals p) (activeClock p t) := by
  have split : activeProposals p = activeProposals (p.take t) ++ activeProposals (p.drop t) := by
    rw [← active_append,List.take_append_drop]
  unfold pos activeClock
  conv_rhs => rw [show (activeProposals p).take (activeProposals (p.take t)).length = _ from
    (congrArg (List.take (activeProposals (p.take t)).length) split).trans (List.take_left)]
  exact congrArg Prod.fst (active_run T _ _)

private theorem active_zero (p : List (Rows Unit (L×Bool))) : activeClock p 0=0 := by
  simp [activeClock,activeProposals]

private theorem active_next (p : List (Rows Unit (L×Bool))) (t : ℕ) :
    activeClock p (t+1)=activeClock p t ∨ activeClock p (t+1)=activeClock p t+1 := by
  by_cases h : t < p.length
  · have take : p.take (t+1)=p.take t ++ [p[t]] := List.take_succ_eq_append_getElem h
    unfold activeClock
    rw [take,active_append,List.length_append]
    cases hg : gateOf p[t] <;> simp [activeProposals,hg]
  · have ht : p.length≤t := by omega
    simp [activeClock,List.take_of_length_le ht,List.take_of_length_le (by omega : p.length≤t+1)]

omit [NormedAddCommGroup E] in
private theorem trace_unit_clock (Y : ℕ → E) (c : ℕ → ℕ) (z : c 0=0)
    (one : ∀ t,c (t+1)=c t ∨ c (t+1)=c t+1) (t : ℕ) :
    traceSet (Y ∘ c) t = traceSet Y (c t) := by
  have next (Z : ℕ → E) (k : ℕ) : traceSet Z (k+1) = insert (Z (k+1)) (traceSet Z k) := by
    simp [traceSet,Finset.range_succ,Finset.image_insert]
  induction t with
  | zero => simp [traceSet,z]
  | succ t ih =>
    rw [next,ih,Function.comp_apply]
    rcases one t with eq | eq
    · rw [eq,Finset.insert_eq_of_mem]
      exact Finset.mem_image.mpr ⟨c t,Finset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩
    · rw [eq,next]

/-- At a common reference horizon the full-trace readiness test is exactly
preserved by deleting the unused labels, even when the current tick is idle. -/
theorem halfIdle_ready_clock (T : Table E Unit L) (p : List (Rows Unit (L×Bool))) (t m : ℕ) (K : ℝ) :
    ReadyAt (pos (halfIdleTable T) () p) K m t ↔
      ReadyAt (pos T () (activeProposals p)) K m (activeClock p t) := by
  have same : pos (halfIdleTable T) () p = pos T () (activeProposals p) ∘ activeClock p :=
    funext (halfIdle_pos_clock T p)
  simp only [same,ReadyAt,trace_unit_clock _ _ (active_zero p) (active_next p),Function.comp_apply]

/-- Counting ready active proposals over a padded interval gives exactly the
ready count on the corresponding compressed interval. Idle repetitions contribute zero. -/
theorem halfIdle_window_count (T : Table E Unit L) (p : List (Rows Unit (L×Bool)))
    (m s h : ℕ) (K : ℝ) :
    rc (fun j => activeClock p j < activeClock p (j+1) ∧ ReadyAt (pos (halfIdleTable T) () p) K m j) s h =
    rc (ReadyAt (pos T () (activeProposals p)) K m) (activeClock p s)
      (activeClock p (s+h)-activeClock p s) := by
  let c := activeClock p
  have mono : Monotone c := monotone_nat_of_le_succ (fun j => by rcases active_next p j with e|e <;> dsimp [c] <;> omega)
  induction h with
  | zero => simp [rc]
  | succ h ih =>
    have le : activeClock p s ≤ activeClock p (s+h) := mono (Nat.le_add_right _ _)
    rw [rc_add,ih]
    rcases active_next p (s+h) with idle | active
    · rw [← Nat.add_assoc,idle]
      simp only [rc,Finset.sum_range_one,Nat.add_zero,idle,lt_self_iff_false,false_and,if_false,add_zero]
    · have width : activeClock p (s+(h+1))-activeClock p s =
          (activeClock p (s+h)-activeClock p s)+1 := by rw [← Nat.add_assoc,active]; omega
      rw [width,rc_add]
      have atEnd : activeClock p s + (activeClock p (s+h)-activeClock p s) = activeClock p (s+h) := by omega
      simp only [atEnd]
      congr 1
      simp only [rc,Finset.sum_range_one,Nat.add_zero,active,Nat.lt_succ_self,true_and,halfIdle_ready_clock]

/-- Exact joint law for a prescribed unused-label schedule and any event of
the retained word. In particular, every rejected active coin is retained. -/
theorem active_word_mask_law [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (a : ℝ≥0∞) (ha : a≤1) (n : ℕ) (g : Fin n → Bool) (A : Set (List (Rows Unit L))) :
    let h := ((List.finRange n).filter g).length
    (iid (tickLaw Unit (L×Bool) a ha) n) {w | (∀ j, (w j ()).1.2=g j) ∧ activeProposals (List.ofFn w) ∈ A} =
      (iid fairGate n) {g} * (iid (tickLaw Unit L a ha) h) {w | List.ofFn w ∈ A} := by
  intro h
  let active := (List.finRange n).filter g
  let pick : Fin h ↪ Fin n := ⟨active.get,fun _ _ eq => ((List.nodup_finRange n).filter g).get_inj_iff.mp eq⟩
  let B := {w : Fin h → Rows Unit L | List.ofFn w ∈ A}
  let U := {w : Fin n → Rows Unit (L×Bool) | (∀ j,(w j ()).1.2=g j) ∧ activeProposals (List.ofFn w) ∈ A}
  let read := fun (v : Fin n → Rows Unit L) j => v (pick j)
  have selected : MeasurePreserving read (iid (tickLaw Unit L a ha) n) (iid (tickLaw Unit L a ha) h) :=
    selectRows _ pick
  let join := fun p : (Fin n → Bool) × (Fin n → Rows Unit L) => fun j => gateRow (p.1 j) (p.2 j)
  have merged : MeasurePreserving join ((iid fairGate n).prod (iid (tickLaw Unit L a ha) n))
      (iid (tickLaw Unit (L×Bool) a ha) n) := gate_word_law _ _ _
  have extract (w : Fin n → Rows Unit L) :
      activeProposals (List.ofFn (fun j => gateRow (g j) (w j))) = List.ofFn (read w) := by
    have asList (f : Fin n → Rows Unit (L×Bool)) : List.ofFn f = (List.finRange n).map f := by
      simp [List.finRange,List.map_ofFn,Function.comp_def]
    rw [asList,activeProposals,List.filter_map,List.map_map]
    change active.map (fun j => ungate (gateRow (g j) (w j))) = _
    have row (j : Fin n) : ungate (gateRow (g j) (w j)) = w j := rfl
    simp_rw [row]
    exact (List.ofFn_getElem_eq_map active w).symm
  have pre : join ⁻¹' U = {g} ×ˢ (read ⁻¹' B) := by
    ext ⟨b,w⟩
    change ((∀ j,b j=g j) ∧ activeProposals (List.ofFn (fun j => gateRow (b j) (w j))) ∈ A) ↔
      b=g ∧ List.ofFn (read w) ∈ A
    constructor
    · rintro ⟨eq,mem⟩
      obtain rfl := funext eq
      exact ⟨rfl,(extract w) ▸ mem⟩
    · rintro ⟨rfl,mem⟩
      exact ⟨fun _ => rfl,(extract w).symm ▸ mem⟩
  change (iid (tickLaw Unit (L×Bool) a ha) n) U = (iid fairGate n) {g} * (iid (tickLaw Unit L a ha) h) B
  rw [← merged.measure_preimage U.to_countable.measurableSet.nullMeasurableSet,pre,Measure.prod_prod,
    selected.measure_preimage B.to_countable.measurableSet.nullMeasurableSet]

#print axioms active_word_mask_law
#print axioms halfIdle_pos_clock
#print axioms halfIdle_ready_clock
#print axioms halfIdle_window_count
end ORRW.Theorem11.Coupling
