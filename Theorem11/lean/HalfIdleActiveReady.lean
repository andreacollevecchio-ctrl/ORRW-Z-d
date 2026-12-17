import FairGateWindowCounts

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
variable {E L : Type*} [NormedAddCommGroup E]

private def readyPrefix (T : Table E Unit L) (K : ℝ) (m : ℕ) (p : List (Rows Unit (L×Bool))) : Prop :=
  ReadyAt (pos (halfIdleTable T) () p) K m p.length

private theorem readyPrefix_take (T : Table E Unit L) (K : ℝ) (m : ℕ) (p : List (Rows Unit (L×Bool)))
    (j : ℕ) (hj : j≤p.length) :
    readyPrefix T K m (p.take j) ↔ ReadyAt (pos (halfIdleTable T) () p) K m j := by
  have atTick (i : ℕ) (hi : i≤j) :
      pos (halfIdleTable T) () (p.take j) i = pos (halfIdleTable T) () p i := by
    simp only [pos,List.take_take,Nat.min_eq_left hi]
  have tr : traceSet (pos (halfIdleTable T) () (p.take j)) j = traceSet (pos (halfIdleTable T) () p) j := by
    apply Finset.image_congr
    intro i hi
    exact atTick i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  simp only [readyPrefix,ReadyAt,List.length_take,Nat.min_eq_left hj,tr,atTick j le_rfl]

private theorem count_eq {P Q : ℕ → Prop} (s h : ℕ)
    (eq : ∀ j,s≤j → j<s+h → (P j ↔ Q j)) : rc P s h=rc Q s h :=
  le_antisymm (rc_mono_pred _ _ _ _ (fun j a b => (eq j a b).mp))
    (rc_mono_pred _ _ _ _ (fun j a b => (eq j a b).mpr))

open private ORRW.Theorem11.Coupling.gateOf ORRW.Theorem11.Coupling.active_next from HalfIdleReadyClock

private theorem clock_gate (p : List (Rows Unit (L×Bool))) (j : ℕ) (hj : j<p.length) :
    activeClock p (j+1)=activeClock p j + if (p[j] ()).1.2 then 1 else 0 := by
  simp only [activeClock,activeProposals,List.take_succ_eq_append_getElem hj,List.filter_append,List.map_append,
    List.length_append]
  cases eq : (p[j] ()).1.2 <;> simp [ORRW.Theorem11.Coupling.gateOf,eq]

private theorem idle_count (p : List (Rows Unit (L×Bool))) (s h : ℕ) (fit : s+h≤p.length) :
    rc (fun j => True ∧ (p[j]?).any (gatePhase true)) s h + (activeClock p (s+h)-activeClock p s)=h := by
  induction h with
  | zero => simp [rc]
  | succ h ih =>
    have sh : s+h<p.length := by omega
    have prev := ih (by omega)
    have mono : activeClock p s ≤ activeClock p (s+h) := by
      have mono : Monotone (activeClock p) := monotone_nat_of_le_succ (fun t => by
        rcases ORRW.Theorem11.Coupling.active_next p t with e | e <;> omega)
      exact mono (Nat.le_add_right _ _)
    rw [rc_add, ← Nat.add_assoc,clock_gate _ _ sh]
    have last : rc (fun j => True ∧ (p[j]?).any (gatePhase true)) (s+h) 1 =
        (if (p[s+h] ()).1.2 then 0 else 1) := by
      simp only [rc,Finset.sum_range_one,Nat.add_zero,true_and,List.getElem?_eq_getElem sh,Option.any_some,gatePhase,if_true]
      cases (p[s+h] ()).1.2 <;> decide
    rw [last]
    cases g : (p[s+h] ()).1.2 <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

variable [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Probability that a complete padded interval is at least 72 percent ready
but the corresponding interval of active proposals is less than 70 percent ready. -/
theorem compressed_ready_window_bound (T : Table E Unit L) (a : ℝ≥0∞) (ha : a≤1)
    (K : ℝ) (m N s h : ℕ) (fit : s+h≤N) :
    (iid (tickLaw Unit (L×Bool) a ha) N).real {w |
      let p := List.ofFn w
      let c := activeClock p
      (18:ℝ)/25*h ≤ rc (ReadyAt (pos (halfIdleTable T) () p) K m) s h ∧
      (rc (ReadyAt (pos T () (activeProposals p)) K m) (c s) (c (s+h)-c s) : ℝ) <
        (7:ℝ)/10*(c (s+h)-c s : ℕ)} ≤ 2*Real.exp (-(h:ℝ)/20000) := by
  let ε : ℝ := 1/100
  let bad (pick : List (Rows Unit (L×Bool)) → Prop) (idle : Bool) : Set (Fin N → Rows Unit (L×Bool)) :=
    {w | let p := List.ofFn w
         ε*h ≤ (rc (fun j => pick (p.take j)) s h : ℝ) -
           2*rc (fun j => pick (p.take j) ∧ (p[j]?).any (gatePhase idle)) s h}
  let pick := readyPrefix T K m
  let allRows := fun _ : List (Rows Unit (L×Bool)) => True
  let μ := iid (tickLaw Unit (L×Bool) a ha) N
  have one (f i) : μ.real (bad f i) ≤ Real.exp (-(h:ℝ)/20000) := by
    convert fair_gate_selected_tail a ha f i ε (by norm_num [ε]) N s h fit using 2; dsimp [ε]; ring
  apply le_trans (b := μ.real (bad pick false ∪ bad allRows true))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w given
    by_contra escaped
    obtain ⟨n₁,n₂⟩ := not_or.mp escaped
    let p := List.ofFn w
    let c := activeClock p
    let R := ReadyAt (pos (halfIdleTable T) () p) K m
    have len : p.length=N := List.length_ofFn
    have hf : s+h≤p.length := len ▸ fit
    have sel : rc (fun j => pick (p.take j)) s h=rc R s h :=
      count_eq _ _ (fun j _ hj => readyPrefix_take T K m p j (by omega))
    have both : rc (fun j => pick (p.take j) ∧ (p[j]?).any (gatePhase false)) s h =
        rc (fun j => c j < c (j+1) ∧ R j) s h := by
      apply count_eq
      intro j _ hj
      have within : j<p.length := by omega
      change (_ ∧ _) ↔ activeClock p j < activeClock p (j+1) ∧ _
      dsimp only [pick]
      rw [clock_gate p j within,List.getElem?_eq_getElem within,readyPrefix_take T K m p j within.le]
      cases g : (p[j] ()).1.2 <;> simp [R,gatePhase,g]
    have idle := idle_count p s h hf
    have total : rc (fun _ => True) s h = h := by simp [rc]
    change ¬ ε*h ≤ (rc (fun j => pick (p.take j)) s h : ℝ) - 2*rc _ s h at n₁
    change ¬ ε*h ≤ (rc (fun _ => True) s h : ℝ) - 2*rc (fun j => True ∧ (p[j]?).any (gatePhase true)) s h at n₂
    rw [sel,both,halfIdle_window_count] at n₁
    rw [total] at n₂
    change _ ∧ _ at given
    obtain ⟨ab,bc⟩ := given
    change (18:ℝ)/25*h ≤ rc R s h at ab
    change (rc _ (c s) (c (s+h)-c s) : ℝ) < 7/10*((c (s+h)-c s : ℕ):ℝ) at bc
    have idleR : (rc (fun j => True ∧ (p[j]?).any (gatePhase true)) s h : ℝ) +
        ((c (s+h)-c s : ℕ):ℝ)=h := by exact_mod_cast idle
    change ¬ ε*h ≤ (rc R s h : ℝ) - 2*(rc _ (c s) (c (s+h)-c s) : ℝ) at n₁
    dsimp [ε] at n₁ n₂
    linarith [not_le.mp n₁,not_le.mp n₂]
  · exact (measureReal_union_le _ _).trans (by linarith [one pick false,one allRows true])

#print axioms compressed_ready_window_bound
end ORRW.Theorem11.Coupling
