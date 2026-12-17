import FreshRestrictedWindow
import PredictableProposalInterleaving

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L
local notation "State" => ORRW.ChildRestriction.St (Cell d) I
local notation "Stream" => ℕ → Rows I L

/-- The unrestricted fresh walk lives in the entire parent. Its parent re-entry branch
is unreachable; the child records only the positions within the specified set. -/
noncomputable def freshSetup (T : Table (Cell d) I L) (D : Set (Cell d)) : Setup (Cell d) I L Unit where
  T := T
  child := D
  parent := univ
  sub := subset_univ _
  pc := fun _ _ z => (z.1,z.2.1,{s(((0:Cell d),z.2.1),(0,z.2.1))})
  pc_mem := by simp
  pc_marked := by intro _ _ z; simp

open ORRW.Theorem11.JumpClock.Interleaving
private def chooseChild (T : Table (Cell d) I L) (i : I) (D : Set (Cell d))
    (n : ℕ) : Set (Unit × (Fin n → Row)) := {z | (run T (0,i,∅) (List.ofFn z.2)).1 ∈ D}

private theorem snoc_list {X : Type*} {n : ℕ} (p : Fin n → X) (x : X) :
    List.ofFn (snocM p x) = List.ofFn p ++ [x] := by
  rw [List.ofFn_succ']
  simp [snocM]

/-- The two unread tails start at precisely the departure counters of the simulated walk. -/
private theorem interleave_drive (T : Table (Cell d) I L) (i : I) (D : Set (Cell d))
    (ins outs : Stream) (n : ℕ) :
    let M := freshSetup T D
    let dr := drive M () ins outs (0,i,∅) n
    let st := state (chooseChild T i D) n ((),ins,outs)
    (run T (0,i,∅) (List.ofFn st.2.1)) = dr.s ∧
      (∀ k,st.2.2.1 k = ins (dr.kin+k)) ∧ (∀ k,st.2.2.2 k = outs (dr.kout+k)) := by
  induction n with
  | zero => exact ⟨by simp [state,drive,run],fun k => by simp [state,drive],fun k => by simp [state,drive]⟩
  | succ n ih =>
    let M := freshSetup T D
    let ds := drive M () ins outs (0,i,∅) n
    let st := state (chooseChild T i D) n ((),ins,outs)
    obtain ⟨hs,hi,ho⟩ := ih
    change run T (0,i,∅) (List.ofFn st.2.1) = ds.s at hs
    change ∀ k, st.2.2.1 k = ins (ds.kin + k) at hi
    change ∀ k, st.2.2.2 k = outs (ds.kout + k) at ho
    change run T (0,i,∅) (List.ofFn ((step (chooseChild T i D) n st).2.1)) = (stepD M () ins outs ds).s ∧ _
    by_cases inside : ds.s.1∈D
    · have tag : st ∈ {v : ORRW.Theorem11.JumpClock.Interleaving.St Unit Row n | (v.1,v.2.1)∈chooseChild T i D n} := by
        change (run T (0,i,∅) (List.ofFn st.2.1)).1 ∈ D
        rwa [hs]
      change _ ∧ (∀ k,(step (chooseChild T i D) n st).2.2.1 k=ins ((stepD M () ins outs ds).kin+k)) ∧
        (∀ k,(step (chooseChild T i D) n st).2.2.2 k=outs ((stepD M () ins outs ds).kout+k))
      simp only [step,Set.piecewise_eq_of_mem _ _ _ tag,stepIn,snoc_list,ORRW.InnerHitContinuation.run_append,
        hs,run,List.foldl_cons,List.foldl_nil,hi,ho,stepD,M,freshSetup,inside,if_true,Set.mem_univ,
        Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]
      refine ⟨?_,fun _ => trivial,fun _ => trivial⟩
      rw [List.foldl_append]
      simp only [List.foldl_cons,List.foldl_nil]
      change tick T _ (run T _ (List.ofFn st.2.1)) = _
      rw [hs]
    · have tag : st ∉ {v : ORRW.Theorem11.JumpClock.Interleaving.St Unit Row n | (v.1,v.2.1)∈chooseChild T i D n} := by
        change ¬(run T (0,i,∅) (List.ofFn st.2.1)).1 ∈ D
        rwa [hs]
      change _ ∧ (∀ k,(step (chooseChild T i D) n st).2.2.1 k=ins ((stepD M () ins outs ds).kin+k)) ∧
        (∀ k,(step (chooseChild T i D) n st).2.2.2 k=outs ((stepD M () ins outs ds).kout+k))
      simp only [step,Set.piecewise_eq_of_not_mem _ _ _ tag,stepOut,snoc_list,ORRW.InnerHitContinuation.run_append,
        hs,run,List.foldl_cons,List.foldl_nil,hi,ho,stepD,M,freshSetup,inside,if_false,Set.mem_univ,if_true,
        Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]
      refine ⟨?_,fun _ => trivial,fun _ => trivial⟩
      rw [List.foldl_append]
      simp only [List.foldl_cons,List.foldl_nil]
      change tick T _ (run T _ (List.ofFn st.2.1)) = _
      rw [hs]

private theorem hist_take {X : Type*} (g : ∀ k,Set (Unit × (Fin k → X)))
    (z : Unit × (ℕ → X) × (ℕ → X)) (t n : ℕ) (ht : t≤n) :
    (List.ofFn (hist g n z)).take t = List.ofFn (hist g t z) := by
  induction n, ht using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have key : (List.ofFn (hist g (n+1) z)).take n = List.ofFn (hist g n z) := by
      rw [List.ofFn_succ']
      simp [hist_castSucc]
    rw [← ih,← key,List.take_take,min_eq_left hn]

theorem restricted_record_drive (T : Table (Cell d) I L) (i : I) (c : Cell d)
    (ins outs : Stream) (m : ℕ) :
    let D := Metric.closedBall c (4*(freshB m:ℝ))
    restrictedFreshRecord T i m (hist (chooseChild T i D) m ((),ins,outs)) c =
      interiorBefore (freshSetup T D) () ins outs (0,i,∅) (m+1) := by
  intro D
  unfold restrictedFreshRecord childTrace freshRecord interiorBefore
  congr 1
  apply List.map_congr_left
  intro k hk
  have km := List.mem_range.mp hk
  rw [hist_take _ _ k m (by omega)]
  exact (interleave_drive T i D ins outs k).1

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

private theorem hist_mp (ν : Measure Row) [IsProbabilityMeasure ν] (T : Table (Cell d) I L)
    (i : I) (D : Set (Cell d)) (m : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ => ν)
    MeasurePreserving (fun z : (Stream) × (Stream) => hist (chooseChild T i D) m ((),z))
      (P.prod P) (iid ν m) := by
  intro P
  let δ := Measure.dirac ()
  let g := chooseChild T i D
  have embed : MeasurePreserving (Prod.mk ()) (P.prod P) (δ.prod (P.prod P)) :=
    ⟨measurable_const.prodMk measurable_id,(Measure.dirac_prod _).symm⟩
  have mp := state_mp δ ν g (fun n => (Set.to_countable _).measurableSet) m
  have obs : MeasurePreserving (fun z : ORRW.Theorem11.JumpClock.Interleaving.St Unit Row m => z.2.1)
      (lawSt δ ν m) (iid ν m)  := by
    have a : MeasurePreserving Prod.snd (lawSt δ ν m) ((iid ν m).prod (P.prod P)) :=
      ⟨measurable_snd,by simp [lawSt,iid,P]⟩
    have b : MeasurePreserving Prod.fst ((iid ν m).prod (P.prod P)) (iid ν m) :=
      ⟨measurable_fst,by simp⟩
    exact b.comp a
  exact obs.comp (mp.comp embed)

/-- The uniform deterministic child-policy bound implies the failure bound on the genuine
restricted chronological record. Only the finite alphabet is used for measurability. -/
theorem fresh_child_policy_bound [Nonempty L] (ν : Measure Row) [IsProbabilityMeasure ν]
    (T : Table (Cell d) I L) (i : I) (m : ℕ) (c : Cell d) (C : Conc (Cell d)) (q : ℝ) (hq0 : 0≤q) :
    let M := freshSetup T (Metric.closedBall c (4*(freshB m:ℝ)))
    let fl := flConc C (I := I)
    let cp := cpConc C (I := I)
    (∀ policy : ChildPolicy (childTest M (recTest (fun xs => fl xs ∧ ¬cp xs)) (recTest cp))
      (m+1) ((0,i,∅),[]), (iid ν (m+1)).real {w | childPolicyFails policy w} ≤ q) →
    (iid ν m).real {w | BeforeCapFail fl cp (restrictedFreshRecord T i m w c)} ≤ q := by
  intro M fl cp hq
  let D := Metric.closedBall c (4*(freshB m:ℝ))
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let F := {w | BeforeCapFail fl cp (restrictedFreshRecord T i m w c)}
  let E := (fun z : (Stream) × (Stream) => hist (chooseChild T i D) m ((),z)) ⁻¹' F
  have mp := hist_mp ν T i D m
  have meas : MeasurableSet F := (Set.to_countable _).measurableSet
  have eq : (P.prod P) E = (iid ν m) F := mp.measure_preimage meas.nullMeasurableSet
  let n := m+1
  let s₀ : State := (0,i,∅)
  let filler : Stream := fun _ _ => (Classical.arbitrary L,true)
  have prefixMP : MeasurePreserving (fun ins : Stream => fun j : Fin n => ins j) P (iid ν n) :=
    ⟨measurable_pi_lambda _ (fun _ => measurable_pi_apply _),ORRW.Theorem11.JumpClock.coordinate_law ν n⟩
  have sectionBound (outs : Stream) : P ((fun ins : Stream => (ins,outs)) ⁻¹' E) ≤ ENNReal.ofReal q := by
    let policy := pol M () outs s₀ n (fun xs => fl xs ∧ ¬cp xs) cp n 0 filler (s₀,[])
    let B := {w | childPolicyFails policy w}
    have sub : (fun ins : Stream => (ins,outs)) ⁻¹' E ⊆
        (fun ins : Stream => fun j : Fin n => ins j) ⁻¹' B := by
      intro ins bad
      change BeforeCapFail fl cp (restrictedFreshRecord T i m (hist (chooseChild T i D) m ((),ins,outs)) c) at bad
      rw [restricted_record_drive] at bad
      let w : Fin n → Row := fun j => ins j
      have trunc := interiorBefore_trunc M () ins outs s₀ (inOf n w filler) n n le_rfl
        (by intro k hk; simp [inOf,hk,w])
      change BeforeCapFail fl cp (interiorBefore M () ins outs s₀ n) at bad
      rw [trunc] at bad
      exact policy_counts_failure M () outs s₀ n _ cp filler n le_rfl w ((beforeCapFail_iff fl cp _).mp bad)
    apply (measure_mono sub).trans
    rw [prefixMP.measure_preimage (Set.to_countable B).measurableSet.nullMeasurableSet]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal (hq policy))
  have e : (iid ν m) F ≤ ENNReal.ofReal q := by
    rw [← eq,Measure.prod_apply_symm (mp.measurable meas)]
    exact (lintegral_mono sectionBound).trans (by simp)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top e).trans (ENNReal.toReal_ofReal hq0).le

#print axioms restricted_record_drive
#print axioms fresh_child_policy_bound
end ORRW.Theorem11.Coupling
