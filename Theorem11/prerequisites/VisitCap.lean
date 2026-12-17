import RadialRecord
import Mathlib.Data.Real.Pi.Bounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum

/-- Greedy visit starts, indexed from zero. A start at the killing tick
is a sentinel and is excluded even if that tick visits the ball. -/
noncomputable def capStart (visit : ℕ → Prop) (kill gap : ℕ) : ℕ → ℕ
  | 0 => firstRecordTick visit kill
  | j+1 =>
    firstRecordTick (fun t => capStart visit kill gap j+gap≤t ∧ visit t) kill

theorem capStart_le (visit : ℕ → Prop) (kill gap j : ℕ) :
    capStart visit kill gap j≤kill := by
  cases j <;> exact (firstRecordTick_spec _ _).1

theorem capStart_monoStep (visit : ℕ → Prop) (kill gap j : ℕ) :
    capStart visit kill gap j≤capStart visit kill gap (j+1) := by
  have prev := capStart_le visit kill gap j
  have hi := capStart_le visit kill gap (j+1)
  rcases lt_or_eq_of_le hi with alive | eq
  · have h := (firstRecordTick_spec _ _).2.2 alive
    change capStart visit kill gap j+gap≤capStart visit kill gap (j+1) ∧
      visit (capStart visit kill gap (j+1)) at h
    omega
  · rwa [eq]

/-- The greedy clocks are stopping rules on the actual proposal prefix,
including when the previous start already hit the killing sentinel. -/
theorem capStart_stop {A : Type*} {M : ℕ} (visit : (Fin M → A) → ℕ → Prop)
    (kill : (Fin M → A) → ℕ) (gap j : ℕ) (stop : ProposalStoppingRule kill)
    (known : ∀ t w v, (∀ a : Fin M, a.val<t → w a=v a) → (visit w t ↔ visit v t)) :
    ProposalStoppingRule (fun w => capStart (visit w) (kill w) gap j) := by
  induction j with
  | zero => exact firstRecordTick_stop visit kill stop known
  | succ j ih =>
    apply firstRecordTick_stop _ kill stop
    intro t w v past
    have test (u v : Fin M → A) (h : ∀ a : Fin M, a.val<t → u a=v a) :
        capStart (visit u) (kill u) gap j+gap≤t →
        capStart (visit v) (kill v) gap j+gap≤t := by
      intro uLive
      have le : capStart (visit u) (kill u) gap j≤t := by omega
      have eq : capStart (visit v) (kill v) gap j=capStart (visit u) (kill u) gap j :=
        ih u v (fun a ha => h a (ha.trans_le le))
      rwa [eq]
    exact ⟨fun h => ⟨test w v past h.1,(known t w v past).mp h.2⟩,
      fun h => ⟨test v w (fun a ha => (past a ha).symm) h.1,(known t w v past).mpr h.2⟩⟩

/-- Exactly the visits strictly before a given tick. -/
noncomputable def capVisits (visit : ℕ → Prop) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range t).filter visit

theorem capVisits_mem (visit : ℕ → Prop) (t u : ℕ) :
    u∈capVisits visit t ↔ u<t ∧ visit u := by
  classical
  simp [capVisits]

/-- All visits before the j-th possible start fit in j windows of length
gap. Each contributes up to gap visits, including the start tick. -/
theorem capVisits_beforeStart (visit : ℕ → Prop) (kill gap j : ℕ) :
    (capVisits visit (capStart visit kill gap j)).card≤j*gap := by
  classical
  induction j with
  | zero =>
    have empty : capVisits visit (capStart visit kill gap 0)=∅ := by
      ext u
      simp only [Finset.not_mem_empty, iff_false]
      intro hu
      obtain ⟨before,hit⟩ := (capVisits_mem _ _ _).mp hu
      exact (firstRecordTick_spec visit kill).2.1 u before hit
    simp [empty]
  | succ j ih =>
    let u := capStart visit kill gap j
    let v := capStart visit kill gap (j+1)
    have subset : capVisits visit v ⊆ capVisits visit u ∪ Finset.Ico u (u+gap) := by
      intro t ht
      obtain ⟨before,hit⟩ := (capVisits_mem _ _ _).mp ht
      apply Finset.mem_union.mpr
      by_cases h : t<u
      · exact Or.inl ((capVisits_mem _ _ _).mpr ⟨h,hit⟩)
      · refine Or.inr (Finset.mem_Ico.mpr ⟨le_of_not_gt h,?_⟩)
        exact lt_of_not_ge (fun long => (firstRecordTick_spec
          (fun t => u+gap≤t ∧ visit t) kill).2.1 t before ⟨long,hit⟩)
    have count := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at count
    exact count.trans (by simpa [Nat.succ_mul] using Nat.add_le_add_right ih gap)

/-- At least m visits force the start at index floor((m-1)/gap). This index
counts the number of successful restarts after the first visit. -/
theorem capExhaustion_forcesStart (visit : ℕ → Prop) (kill gap m : ℕ)
    (mp : 0<m) (exhaust : m≤(capVisits visit kill).card) :
    capStart visit kill gap ((m-1)/gap)<kill := by
  by_contra! h
  let j := (m-1)/gap
  have e : capStart visit kill gap j=kill := le_antisymm (capStart_le _ _ _ _) h
  have cnt := capVisits_beforeStart visit kill gap j
  rw [e] at cnt
  have bound := Nat.div_mul_le_self (m-1) gap
  change j*gap≤m-1 at bound
  omega


/-- Conditional bounds on the atoms of an observed finite history add up
with the probability of the eligible past as a factor. -/
theorem capHistoryBound {Ω H : Type*} [Finite Ω] [Fintype H] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (history : Ω → H) (eligible next : Set Ω) (q : ℝ) (q0 : 0≤q)
    (subset : next ⊆ eligible)
    (known : ∀ w v, history w=history v → (w∈eligible ↔ v∈eligible))
    (trial : ∀ w∈eligible, let E := history ⁻¹' {history w}; μ E≠0 →
      (ProbabilityTheory.cond μ E) next ≤ ENNReal.ofReal q) :
    μ.real next ≤ q*μ.real eligible := by
  classical
  let F := fun h : H => history ⁻¹' {h}
  have measurable (h) : MeasurableSet (F h) := (Set.to_countable _).measurableSet
  have split (S : Set Ω) : (∑ h, μ.real (F h∩S))=μ.real S := by
    have h := sum_measureReal_preimage_singleton (μ := μ.restrict S) (f := history) Finset.univ
      (fun i _ => measurable i)
    simpa only [F,measureReal_restrict_apply (measurable _),Finset.coe_univ,
      preimage_univ,measureReal_restrict_apply_univ] using h
  rw [← split next,← split eligible,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  by_cases hit : ∃ w, w∈F h ∧ w∈eligible
  · obtain ⟨w,hw,hel⟩ := hit
    have eq : history w=h := hw
    have a : F h∩eligible=F h := inter_eq_left.mpr
      (fun v hv => (known w v (eq.trans (show history v=h from hv).symm)).mp hel)
    rw [a]
    by_cases pos : μ (F h)=0
    · have z : μ (F h∩next)=0 := le_antisymm
          ((measure_mono inter_subset_left).trans_eq pos) bot_le
      simp [Measure.real,z,pos]
    · apply radialConditionalMass μ (F h) next (measurable h) q q0
      have ne : μ (history ⁻¹' {history w})≠0 := by simpa only [F,eq] using pos
      simpa only [F,eq] using trial w hel ne
  · have a : F h∩next=∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      exact hit ⟨v,hv.1,subset hv.2⟩
    rw [a,measureReal_empty]
    exact mul_nonneg q0 ENNReal.toReal_nonneg

/-- If a fresh displacement test has probability at least p, and an
outward exit allows a return with conditional probability at most one
half, then another restart has probability at most 1-p/2. -/
theorem capRestartOneStep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (next exit large : Set Ω)
    (me : MeasurableSet exit) (ml : MeasurableSet large)
    (p : ℝ) (chance : p≤μ.real large) (displace : large ⊆ exit ∪ nextᶜ)
    (returns : μ.real (next ∩ exit)≤μ.real exit/2) :
    μ.real next≤1-p/2 := by
  have partition : next ⊆ (next ∩ exit) ∪ (next \ exit) := by
    intro w hw
    by_cases h : w∈exit
    · exact Or.inl ⟨hw,h⟩
    · exact Or.inr ⟨hw,h⟩
  have decomp := (measureReal_mono (μ := μ) partition).trans (measureReal_union_le _ _)
  have outside : μ.real (next \ exit)≤1-μ.real exit := by
    have h := measureReal_mono (μ := μ) (show next \ exit ⊆ exitᶜ from fun _ hw => hw.2)
    simpa [measureReal_compl me] using h
  have disjoint : next \ exit ⊆ largeᶜ := by
    intro w hw hw'
    rcases displace hw' with h | h
    · exact hw.2 h
    · exact h hw.1
  have shortened : μ.real (next \ exit)≤1-μ.real large := by
    have h := measureReal_mono (μ := μ) disjoint
    simpa [measureReal_compl ml] using h
  by_cases h : p≤μ.real exit
  · linarith only [decomp,returns,outside,h]
  · linarith only [decomp,returns,shortened,chance,le_of_not_ge h]

/-- Iterate the uniform restart bound on the stopped history at each live
start. The first-entrance probability is retained as a separate factor. -/
theorem capGeometric {Ω H : Type*} [Finite Ω] [Fintype H] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (history : ℕ → Ω → H) (q : ℝ) (q0 : 0≤q) (N : ℕ)
    (nested : ∀ j<N, E (j+1) ⊆ E j)
    (known : ∀ j<N, ∀ w v, history j w=history j v → (w∈E j ↔ v∈E j))
    (trial : ∀ j<N, ∀ w∈E j, let H' := history j ⁻¹' {history j w}; μ H'≠0 →
      (ProbabilityTheory.cond μ H') (E (j+1))≤ENNReal.ofReal q) :
    μ.real (E N)≤q^N * μ.real (E 0) := by
  have bound (j) (hj : j≤N) : μ.real (E j)≤q^j*μ.real (E 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have less : j<N := by omega
      have step := capHistoryBound μ (history j) (E j) (E (j+1)) q q0
        (nested j less) (known j less) (trial j less)
      simpa only [pow_succ',mul_assoc] using
        step.trans (mul_le_mul_of_nonneg_left (ih less.le) q0)
  exact bound _ le_rfl


/-- Apply the stopped-law restart estimate to the actual greedy start
times. The finite encoding uses exactly the stopped proposal history. -/
theorem capExhaustionBound {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {M : ℕ} (μ : Measure (Fin M → A))
    [IsProbabilityMeasure μ] (visit : (Fin M → A) → ℕ → Prop) (kill : (Fin M → A) → ℕ)
    (stop : ProposalStoppingRule kill) (bounded : ∀ w, kill w≤M)
    (known : ∀ t w v, (∀ j : Fin M, j.val<t → w j=v j) → (visit w t ↔ visit v t))
    (gap m : ℕ) (mp : 0<m) (p : ℝ) (p1 : p≤1)
    (trial : ∀ j<(m-1)/gap, ∀ w,
      let τ := fun v => capStart (visit v) (kill v) gap j
      let H := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}
      τ w<kill w → μ H≠0 →
      let Q := ProbabilityTheory.cond μ H
      let next := {v | capStart (visit v) (kill v) gap (j+1)<kill v}
      ∃ exit large : Set (Fin M → A),
        p≤Q.real large ∧ large⊆exit∪nextᶜ ∧ Q.real (next∩exit)≤Q.real exit/2) :
    μ.real {w | m≤(capVisits (visit w) (kill w)).card} ≤
      (1-p/2)^((m-1)/gap)*μ.real {w | ∃ t, t<kill w ∧ visit w t} := by
  classical
  let τ := fun j w => capStart (visit w) (kill w) gap j
  let E := fun j => {w | τ j w<kill w}
  have b j w : τ j w≤M := (capStart_le _ _ _ _).trans (bounded w)
  have rule j : ProposalStoppingRule (τ j) := capStart_stop visit kill gap j stop known
  let H := fun j => finiteRecordHistory (τ j) (b j)
  have knownE j w v (h : H j w=H j v) : w∈E j ↔ v∈E j := by
    have same : τ j w=τ j v := congrArg (fun x => x.1.val) h
    have past : ∀ a : Fin M, a.val<τ j w → v a=w a :=
      (finiteRecordHistory_eq (τ j) (b j) (rule j) w v).mp h.symm
    change τ j w<kill w ↔ τ j v<kill v
    by_cases alive : τ j w<kill w
    · have live : τ j v<kill v := by
        by_contra! hdead
        have eq := stop v w (fun a ha => past a (ha.trans_le (hdead.trans_eq same.symm)))
        omega
      simp [alive,live]
    · have eq := stop w v (fun a ha => (past a (ha.trans_le (le_of_not_gt alive))).symm)
      simp [alive,eq,same]
  have geom : μ.real (E ((m-1)/gap))≤(1-p/2)^((m-1)/gap)*μ.real (E 0) := by
    apply capGeometric μ E H (1-p/2) (by linarith) ((m-1)/gap)
    · intro j _ w live
      exact (capStart_monoStep _ _ _ _).trans_lt live
    · intro j _
      exact knownE j
    · intro j hj w live F pos
      have hist : F=stoppedProposalHistory (τ j) ⁻¹' {stoppedProposalHistory (τ j) w} :=
        finiteRecordHistory_atom (τ j) (b j) (rule j) w (b j w)
      have hne : μ (stoppedProposalHistory (τ j) ⁻¹' {stoppedProposalHistory (τ j) w})≠0 := by
        rwa [← hist]
      obtain ⟨exit,large,chance,displace,returns⟩ := trial j hj w live hne
      let Q := ProbabilityTheory.cond μ F
      letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure pos
      have inLaw : Q.real (E (j+1))≤1-p/2 := by
        apply capRestartOneStep Q (E (j+1)) exit large (Set.to_countable _).measurableSet
          (Set.to_countable _).measurableSet p
        · simpa only [Q,hist] using chance
        · exact displace
        · simpa only [Q,hist] using returns
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by linarith)).mpr inLaw
  refine (measureReal_mono ?_).trans (geom.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono ?_) (pow_nonneg (by linarith) _)))
  · intro w h
    exact capExhaustion_forcesStart (visit w) (kill w) gap m mp h
  · intro w live
    exact ⟨τ 0 w,live,(firstRecordTick_spec (visit w) (kill w)).2.2 live⟩

/-- The prescribed logarithmic cap pays for a factor k^(-100).
The constant A may be fixed once the uniform displacement probability p
is fixed. -/
theorem visitCapBudget (k : ℕ) (hk : 0<k) (A p : ℝ) (pp : 0<p) (p1 : p≤1)
    (size : 256≤A*Real.log k) (weight : 25600≤p*A) :
    let m := ⌈A*(k:ℝ)^2*Real.log k⌉₊
    let gap := 64*k*k
    0<m ∧ (1-p/2)^((m-1)/gap)≤(k:ℝ)^(-100:ℝ) := by
  let m := ⌈A*(k:ℝ)^2*Real.log k⌉₊
  let gap := 64*k*k
  let j := (m-1)/gap
  let q := 1-p/2
  have kr : (0:ℝ)<k := by exact_mod_cast hk
  have gpos : 0<gap := by dsimp [gap]; positivity
  have gr : (0:ℝ)<gap := by exact_mod_cast gpos
  have mlo : A*(k:ℝ)^2*Real.log k≤m := Nat.le_ceil _
  have mp : 0<m := by
    have positive := mul_pos (show 0<A*Real.log k by linarith only [size]) (sq_pos_of_pos kr)
    have h : (0:ℝ)<m := by nlinarith only [positive,mlo]
    exact_mod_cast h
  have floor : m≤(j+1)*gap := by
    have h : m-1<(j+1)*gap := (Nat.div_lt_iff_lt_mul gpos).mp (Nat.lt_succ_self j)
    omega
  have f : (m:ℝ)≤((j:ℝ)+1)*gap := by exact_mod_cast floor
  have g : (gap:ℝ)=64*(k:ℝ)^2 := by simp [gap]; ring
  have lo : A*Real.log k/128≤j := by
    have prod : (A*Real.log k)*((k:ℝ)^2)≤(64*((j:ℝ)+1))*(k:ℝ)^2 := by
      rw [g] at f
      nlinarith only [f,mlo]
    have a := le_of_mul_le_mul_right prod (sq_pos_of_pos kr)
    linarith only [a,size]
  have log0 : 0≤Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have expCost : (100:ℝ)*Real.log k≤(p/2)*j := by
    have a := mul_le_mul_of_nonneg_left lo (show 0≤p/2 by positivity)
    have b := mul_le_mul_of_nonneg_right weight log0
    nlinarith only [a,b]
  have q0 : 0≤q := by dsimp [q]; linarith
  have qe : q≤Real.exp (-p/2) := by dsimp [q]; linarith [Real.add_one_le_exp (-p/2)]
  refine ⟨mp,(pow_le_pow_left₀ q0 qe j).trans ?_⟩
  rw [← Real.exp_nat_mul,Real.rpow_def_of_pos kr]
  exact Real.exp_le_exp.mpr (by linarith only [expCost])

#print axioms capExhaustion_forcesStart
#print axioms capExhaustionBound
#print axioms visitCapBudget


/-- A visit clock with time at least one whole window after the start
keeps the window endpoint strictly before killing. -/
theorem capStart_next_live (visit : ℕ → Prop) (kill gap j : ℕ)
    (h : capStart visit kill gap (j+1)<kill) :
    capStart visit kill gap j+gap≤capStart visit kill gap (j+1) ∧
      visit (capStart visit kill gap (j+1)) :=
  (firstRecordTick_spec _ _).2.2 h

/-- First outward crossing during a fixed comparison window, truncated at
the killing time. A crossing on the killing tick remains excluded. -/
noncomputable def capExitTick (X : ℕ → ℝ) (k : ℝ) (a gap kill : ℕ) : ℕ :=
  firstRecordTick (fun t => a<t ∧ 4*k≤X t) (min kill (a+gap+1))

theorem capExitTick_stop {A : Type*} {M : ℕ}
    (X : (Fin M → A) → ℕ → ℝ)
    (known : ∀ t w v, (∀ i : Fin M, i.val<t → w i=v i) → X w t=X v t)
    (k : ℝ) (a gap : ℕ) (kill : (Fin M → A) → ℕ) (stop : ProposalStoppingRule kill) :
    ProposalStoppingRule (fun w => capExitTick (X w) k a gap (kill w)) := by
  apply firstRecordTick_stop
  · intro w v past
    change (∀ i : Fin M, i.val<min (kill w) (a+gap+1) → w i=v i) at past
    change min (kill v) (a+gap+1)=min (kill w) (a+gap+1)
    by_cases h : kill w≤a+gap+1
    · rw [min_eq_left h] at past
      rw [stop w v past]
    · have le : a+gap+1≤kill w := le_of_not_ge h
      rw [min_eq_right le] at past ⊢
      have le' : a+gap+1≤kill v := by
        by_contra! bad
        have eq := stop v w (fun i hi => (past i (hi.trans bad)).symm)
        omega
      exact min_eq_right le'
  · intro t w v past
    rw [known t w v past]

/-- At a live restart, split on the outward crossing before the comparison
window ends. Large fresh displacement is incompatible with another
restart and no outward crossing. A restart after an outward crossing
requires a return to the inner radius. -/
theorem capWindowEvents {d : ℕ}
    (Z : ℕ → Cell d) (visit : ℕ → Prop) (kill gap j : ℕ) (k : ℝ) (kp : 0<k)
    (visitRadius : ∀ t, visit t → ‖Z t‖≤2*k)
    (F : Cell d)
    (tracking : ∀ a, a=capStart visit kill gap j →
      a+gap<kill → (∀ u, a<u → u≤a+gap → ‖Z u‖<4*k) →
      ‖F-(Z (a+gap)-Z a)‖≤2*k)
    (gp : 0<gap) (live : capStart visit kill gap (j+1)<kill) :
    let a := capStart visit kill gap j
    let e := capExitTick (fun t => ‖Z t‖) k a gap kill
    (‖F‖>8*k → e<min kill (a+gap+1)) ∧
    (e<min kill (a+gap+1) → ∃ t, e<t ∧ t<kill ∧ ‖Z t‖≤2*k) := by
  let a := capStart visit kill gap j
  let e := capExitTick (fun t => ‖Z t‖) k a gap kill
  let v := capStart visit kill gap (j+1)
  have hv := capStart_next_live visit kill gap j live
  have wl : a+gap<kill := hv.1.trans_lt live
  have al : a<kill := by omega
  have first : visit a := by
    cases j with
    | zero => exact (firstRecordTick_spec visit kill).2.2 al
    | succ j => exact ((firstRecordTick_spec (fun t => capStart visit kill gap j+gap≤t ∧ visit t) kill).2.2 al).2
  have A := visitRadius a first
  have timing := firstRecordTick_spec (fun t => a<t ∧ 4*k≤‖Z t‖) (min kill (a+gap+1))
  constructor
  · intro large
    by_contra! no
    have below : ∀ u, a<u → u≤a+gap → ‖Z u‖<4*k := by
      intro u hu ub
      have ue : u<e := (lt_min (ub.trans_lt wl) (by omega)).trans_le no
      exact lt_of_not_ge (fun h => timing.2.1 u ue ⟨hu,h⟩)
    have err := tracking a rfl wl below
    have bound := (norm_sub_le (Z (a+gap)) (Z a))
    have sum := norm_add_le (F-(Z (a+gap)-Z a)) (Z (a+gap)-Z a)
    rw [sub_add_cancel] at sum
    linarith only [large,err,bound,sum,A,below (a+gap) (by omega) le_rfl]
  · intro he
    change e<min kill (a+gap+1) at he
    have boundary := (timing.2.2 he).2
    change 4*k≤‖Z e‖ at boundary
    have le : e≤a+gap := by have h := he.trans_le (min_le_right ..); omega
    have ve : e≤v := le.trans hv.1
    have inside := visitRadius v hv.2
    have unequal : e≠v := by intro h; rw [h] at boundary; linarith only [boundary,inside,kp]
    exact ⟨v,lt_of_le_of_ne ve unequal,live,inside⟩


/-- Record the probability of return at the exit history, then integrate
back to the start history. There is no assumption about independence
between exiting the window and subsequently returning. -/
theorem capReturnFromExit {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {M : ℕ} (Q : Measure (Fin M → A)) [IsProbabilityMeasure Q]
    (radius : (Fin M → A) → ℕ → ℝ)
    (known : ∀ t w v, (∀ i : Fin M, i.val<t → w i=v i) → radius w t=radius v t)
    (kill : (Fin M → A) → ℕ) (stop : ProposalStoppingRule kill) (bounded : ∀ w, kill w≤M)
    (k : ℝ) (a gap : ℕ)
    (returnBound : ∀ w,
      let e := fun v => capExitTick (radius v) k a gap (kill v)
      let H := stoppedProposalHistory e ⁻¹' {stoppedProposalHistory e w}
      e w<min (kill w) (a+gap+1) → Q H≠0 →
      (ProbabilityTheory.cond Q H)
        {v | ∃ t, e w<t ∧ t<kill v ∧ radius v t≤2*k}≤ENNReal.ofReal (1/2)) :
    let e := fun v => capExitTick (radius v) k a gap (kill v)
    let E := {v | e v<min (kill v) (a+gap+1)}
    Q.real {v | v∈E ∧ ∃ t, e v<t ∧ t<kill v ∧ radius v t≤2*k}≤Q.real E/2 := by
  classical
  intro e E
  have eb (w) : e w≤M :=
    ((firstRecordTick_spec _ _).1.trans (min_le_left ..)).trans (bounded w)
  have rule : ProposalStoppingRule e := capExitTick_stop radius known k a gap kill stop
  let H := finiteRecordHistory e eb
  rw [show Q.real E/2=(1/2)*Q.real E by ring]
  apply capHistoryBound Q H E _ (1/2) (by norm_num)
  · exact fun _ h => h.1
  · intro w v h
    have te : e w=e v := congrArg (fun q => q.1.val) h
    have past := (finiteRecordHistory_eq e eb rule w v).mp h.symm
    change (e w<min (kill w) (a+gap+1)) ↔ (e v<min (kill v) (a+gap+1))
    rw [← te]
    simp only [lt_min_iff]
    have live : e w<kill w ↔ e w<kill v := by
      constructor
      · intro yes
        by_contra! no
        have killEq := stop v w (fun i hi => past i (hi.trans_le no))
        omega
      · intro yes
        by_contra! no
        have killEq := stop w v (fun i hi => (past i (hi.trans_le no)).symm)
        omega
    rw [live]
  · intro w live F pos
    have atom : F=stoppedProposalHistory e ⁻¹' {stoppedProposalHistory e w} :=
      finiteRecordHistory_atom e eb rule w (eb w)
    have nb := returnBound w live (by rwa [← atom])
    have mF : MeasurableSet F := (Set.to_countable _).measurableSet
    rw [ProbabilityTheory.cond_apply mF]
    rw [← atom,ProbabilityTheory.cond_apply mF] at nb
    refine (mul_le_mul_left' (measure_mono ?_) _).trans nb
    intro v hv
    have te : e v=e w := congrArg (fun q => q.1.val) (show H v=H w from hv.1)
    exact ⟨hv.1,by simpa only [te] using hv.2.2⟩

/-- Reconditioning at a finer, positive-mass history is the same as
conditioning on that history directly under the original proposal law. -/
theorem capCondOfCond {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H E : Set Ω) (mH : MeasurableSet H) (mE : MeasurableSet E)
    (sub : E⊆H) (hp : μ H≠0) :
    ProbabilityTheory.cond (ProbabilityTheory.cond μ H) E=ProbabilityTheory.cond μ E := by
  ext S _
  rw [ProbabilityTheory.cond_apply mE,ProbabilityTheory.cond_apply mE,
    ProbabilityTheory.cond_apply mH,ProbabilityTheory.cond_apply mH,
    inter_eq_right.mpr sub,show H∩(E∩S)=E∩S from inter_eq_right.mpr (inter_subset_left.trans sub)]
  have top : μ H≠⊤ := measure_ne_top _ _
  rw [ENNReal.mul_inv (Or.inl (by simp [top])) (Or.inl (by simp [hp])), inv_inv]
  calc
    _ = (μ H*(μ H)⁻¹)*((μ E)⁻¹*μ (E∩S)) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hp top,one_mul]

/-- The prefix seen at a subsequent stopped history includes the prefix
seen at the start, provided the two atoms overlap and the start precedes
the subsequent time there. -/
theorem capHistoryRefinement {A : Type*} {M : ℕ} (τ ρ : (Fin M → A) → ℕ)
    (tStop : ProposalStoppingRule τ) (rStop : ProposalStoppingRule ρ)
    (w v z : Fin M → A) (fit : ρ z≤M) (before : τ z≤ρ z)
    (start : stoppedProposalHistory τ z=stoppedProposalHistory τ w)
    (finish : stoppedProposalHistory ρ z=stoppedProposalHistory ρ v) :
    stoppedProposalHistory ρ ⁻¹' {stoppedProposalHistory ρ v} ⊆
      stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w} := by
  intro u hu
  rw [← finish,stoppedHistoryAtom ρ rStop z fit] at hu
  have agree : proposalPrefix (ρ z) fit u=proposalPrefix (ρ z) fit z := hu
  rw [← start,stoppedHistoryAtom τ tStop z (before.trans fit)]
  change proposalPrefix (τ z) (before.trans fit) u=proposalPrefix (τ z) (before.trans fit) z
  funext j
  exact congrFun agree ⟨j.val,j.isLt.trans_le before⟩

/-- Under the stopped-law displacement and return estimates, the original
proposal walk reaches the logarithmic visit cap with probability at most
k^(-100) times its probability of entering the ball before killing. -/
theorem proposalVisitCapBound {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (i : I) (W : Matrix (Fin d) (Fin d) ℝ) (x : Cell d)
    (n M k : ℕ) (fit : n+1≤M) (hk : 0<k)
    (a : ℝ≥0∞) (ha : a≤1) (active : Finset ℕ) (cap : ℕ → ℕ)
    (failure : ℕ → List (Rows I L) → Prop)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (A p : ℝ) (pp : 0<p) (p1 : p≤1)
    (size : 256≤A*Real.log k) (weight : 25600≤p*A) :
    let μ := words (tickLaw I L a ha) M
    let kill := fun w : Fin M → Rows I L => proposalSigma T i x n active cap failure w
    let visit := fun (w : Fin M → Rows I L) t => ‖pos T i (List.ofFn w) t-x‖≤(k:ℝ)
    let Z := fun (w : Fin M → Rows I L) t => Matrix.toEuclideanLin W (pos T i (List.ofFn w) t-x)
    let gap := 64*k*k
    let m := ⌈A*(k:ℝ)^2*Real.log k⌉₊
    (∀ j<(m-1)/gap, ∀ w,
      let τ := fun v => capStart (visit v) (kill v) gap j
      let b := τ w
      let H := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}
      τ w<kill w → μ H≠0 →
      let Q := ProbabilityTheory.cond μ H
      let state := run T (0,i,∅) ((List.ofFn w).take b)
      let fresh := fun v : Fin M → Rows I L =>
        Matrix.toEuclideanLin W (pos T state.2.1 ((List.ofFn v).drop b) gap)
      let e := fun v => capExitTick (fun t => ‖Z v t‖) k b gap (kill v)
      b+gap≤n →
      p≤Q.real {v | v∈H ∧ ‖fresh v‖>8*(k:ℝ)} ∧
      (∀ v∈H, b+gap<kill v →
        (∀ u, b<u → u≤b+gap → ‖Z v u‖<4*(k:ℝ)) →
        ‖fresh v-(Z v (b+gap)-Z v b)‖≤2*(k:ℝ)) ∧
      (∀ u, let E := stoppedProposalHistory e ⁻¹' {stoppedProposalHistory e u}
        e u<min (kill u) (b+gap+1) → μ E≠0 →
        (ProbabilityTheory.cond μ E)
          {v | ∃ t, e u<t ∧ t<kill v ∧ ‖Z v t‖≤2*(k:ℝ)}≤ENNReal.ofReal (1/2))) →
    μ.real {w | m≤(capVisits (visit w) (kill w)).card} ≤
        (k:ℝ)^(-100:ℝ)*μ.real {w | ∃ t, t<kill w ∧ visit w t} := by
  classical
  intro μ kill visit Z gap m input
  have kpos : (0:ℝ)<k := by exact_mod_cast hk
  have gp : 0<gap := by dsimp [gap]; positivity
  have baseStop : ProposalStoppingRule kill := proposalSigma_stop T i x n active cap failure M
  have baseBound (w) : kill w≤n+1 := (firstRecordTick_spec _ _).1
  have bounded (w) : kill w≤M := (baseBound w).trans fit
  have visitKnown t (w v : Fin M → Rows I L) (past : ∀ j : Fin M, j.val<t → w j=v j) :
      visit w t ↔ visit v t := by
    simp only [visit,pos,proposalReadPrefix_eq t w v past]
  have observed : ∀ t (w v : Fin M → Rows I L), (∀ j : Fin M, j.val<t → w j=v j) →
      ‖Z w t‖=‖Z v t‖ := proposalRadiusObserved T i W x
  obtain ⟨positive,budget⟩ := visitCapBudget k hk A p pp p1 size weight
  refine (capExhaustionBound μ visit kill baseStop bounded visitKnown gap m positive p p1 ?_).trans
    (mul_le_mul_of_nonneg_right budget ENNReal.toReal_nonneg)
  intro j hj w τ H live pos
  let b := τ w
  let Q := ProbabilityTheory.cond μ H
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure pos
  let next := {v | capStart (visit v) (kill v) gap (j+1)<kill v}
  have same (v) (mem : v∈H) : τ v=b :=
    congrArg Prod.fst (show stoppedProposalHistory τ v=stoppedProposalHistory τ w from mem)
  by_cases inTime : b+gap≤n
  · obtain ⟨chance,comparison,returns⟩ := input j hj w live pos inTime
    let e := fun v => capExitTick (fun t => ‖Z v t‖) k b gap (kill v)
    let exit := {v | e v<min (kill v) (b+gap+1)}
    let state := run T (0,i,∅) ((List.ofFn w).take b)
    let fresh := fun v : Fin M → Rows I L =>
      Matrix.toEuclideanLin W (PathMaximum.pos T state.2.1 ((List.ofFn v).drop b) gap)
    let large := {v | v∈H ∧ ‖fresh v‖>8*(k:ℝ)}
    have facts (v) (mem : v∈H) (nxt : v∈next) :
        (v∈large → v∈exit) ∧ (v∈exit → ∃ t, e v<t ∧ t<kill v ∧ ‖Z v t‖≤2*(k:ℝ)) := by
      have out := capWindowEvents (Z v) (visit v) (kill v) gap j k kpos
        (fun t h => (whiten _).trans (mul_le_mul_of_nonneg_left h (by norm_num))) (fresh v)
        (fun t ht live radial => by
          change t=τ v at ht
          rw [ht,same v mem] at live radial ⊢
          exact comparison v mem live radial) gp nxt
      have c : capStart (visit v) (kill v) gap j=b := same v mem
      dsimp only at out
      rw [c] at out
      exact ⟨fun h => out.1 h.2,out.2⟩
    refine ⟨exit,large,chance,?_,?_⟩
    · intro v hv
      by_cases h : v∈next
      · exact Or.inl ((facts v hv.1 h).1 hv)
      · exact Or.inr h
    · have supp : Q.real (next∩exit)=Q.real (H∩(next∩exit)) := by
        rw [Measure.real,Measure.real,ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet,
          ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet]
        simp [Q,← inter_assoc]
      rw [supp]
      have atExit : ∀ u, let E := stoppedProposalHistory e ⁻¹' {stoppedProposalHistory e u}
          e u<min (kill u) (b+gap+1) → Q E≠0 →
          (ProbabilityTheory.cond Q E)
            {v | ∃ t, e u<t ∧ t<kill v ∧ ‖Z v t‖≤2*(k:ℝ)}≤ENNReal.ofReal (1/2) := by
        intro u E elive qpos
        have mh : MeasurableSet H := (Set.to_countable _).measurableSet
        have me : MeasurableSet E := (Set.to_countable _).measurableSet
        have nonzero : μ (H∩E)≠0 := by
          intro h
          exact qpos (by dsimp only [Q]; rw [ProbabilityTheory.cond_apply mh,h,mul_zero])
        have witness : (H∩E).Nonempty := by
          apply Set.nonempty_iff_ne_empty.mpr
          intro h
          exact nonzero (by rw [h,measure_empty])
        obtain ⟨v,hv⟩ := witness
        have esame : e v=e u := congrArg Prod.fst
          (show stoppedProposalHistory e v=stoppedProposalHistory e u from hv.2)
        have tbelow : b<e u := ((firstRecordTick_spec
          (fun t => b<t ∧ 4*(k:ℝ)≤‖Z u t‖) (min (kill u) (b+gap+1))).2.2 elive).1
        have eb (v) : e v≤M :=
          ((firstRecordTick_spec _ _).1.trans (min_le_left ..)).trans (bounded v)
        have parent : ProposalStoppingRule τ := capStart_stop visit kill gap j baseStop visitKnown
        have child : ProposalStoppingRule e := capExitTick_stop (fun v t => ‖Z v t‖)
          observed k b gap kill baseStop
        have order : τ v≤e v := by rw [same v hv.1,esame]; exact tbelow.le
        have sub : E⊆H := capHistoryRefinement τ e parent child w u v (eb v) order hv.1 hv.2
        have positive : μ E≠0 := by
          intro h
          exact nonzero ((measure_mono inter_subset_right).trans_eq h |>.antisymm bot_le)
        dsimp only [Q]
        rw [capCondOfCond μ H E mh me sub pos]
        exact returns u elive positive
      refine (measureReal_mono (μ := Q) ?_).trans
        (capReturnFromExit Q (fun v t => ‖Z v t‖) observed kill baseStop bounded k b gap atExit)
      intro v h
      exact ⟨h.2.2,(facts v h.1 h.2.1).2 h.2.2⟩
  · have noNext (v) (h : v∈H) : v∉next := by
      intro hn
      have k' := baseBound v
      have gapAt := (capStart_next_live _ _ _ _ hn).1
      change τ v+gap≤capStart (visit v) (kill v) gap (j+1) at gapAt
      rw [same v h] at gapAt
      change capStart (visit v) (kill v) gap (j+1)<kill v at hn
      omega
    refine ⟨∅,H,?_,?_,by simp⟩
    · have mass : Q.real H=1 := by
        rw [Measure.real,ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet,inter_self,
          ENNReal.inv_mul_cancel pos (measure_ne_top _ _),ENNReal.toReal_one]
      rwa [mass]
    · exact fun v hv => Or.inr (noNext v hv)

#print axioms capWindowEvents
#print axioms capReturnFromExit
#print axioms proposalVisitCapBound


/-- Removing one scale can delay the killing tick only if either its
visit cap is reached or its comparison fails before the later kill. -/
theorem oneCapStopDifference (n k : ℕ) (active : Finset ℕ)
    (splice : ℕ → Prop) (cap fail : ℕ → ℕ → Prop)
    (earlier : radialControllerStop n active splice cap fail <
      radialControllerStop n (active.erase k) splice cap fail) :
    let t := radialControllerStop n active splice cap fail
    cap k t ∨ fail k t := by
  let t := radialControllerStop n active splice cap fail
  let u := radialControllerStop n (active.erase k) splice cap fail
  have le : u≤n+1 := (firstRecordTick_spec _ _).1
  have trig := (firstRecordTick_spec (fun t => splice t ∨ ∃ b∈active, cap b t ∨ fail b t)
    (n+1)).2.2 (earlier.trans_le le)
  have no := (firstRecordTick_spec (fun t => splice t ∨ ∃ b∈active.erase k, cap b t ∨ fail b t)
    (n+1)).2.1 t earlier
  rcases trig with global | ⟨b,hb,localTest⟩
  · exact (no (Or.inl global)).elim
  · by_cases bk : b=k
    · rwa [← bk]
    · exact (no (Or.inr ⟨b,Finset.mem_erase.mpr ⟨bk,hb⟩,localTest⟩)).elim

/-- Telescope one pair of manuscript stops. The averaged local-comparison
failure estimate is supplied with its entrance factor, and the visit-cap
bound supplies the other contribution with that same factor. -/
theorem proposalCapStopDifference {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (i : I) (x : Cell d) (n M k : ℕ) (a : ℝ≥0∞) (ha : a≤1)
    (active : Finset ℕ) (cap : ℕ → ℕ) (failure : ℕ → List (Rows I L) → Prop)
    (C B : ℝ) :
    let μ := words (tickLaw I L a ha) M
    let stop := fun active (w : Fin M → Rows I L) => proposalSigma T i x n active cap failure w
    let later := stop (active.erase k)
    let enter := {w | ∃ t, t<later w ∧ ‖pos T i (List.ofFn w) t-x‖≤4*(k:ℝ)}
    μ.real enter≤B → 0≤C →
    μ.real {w | cap k≤(capVisits (fun t => ‖pos T i (List.ofFn w) t-x‖≤(k:ℝ)) (later w)).card} ≤
      (k:ℝ)^(-100:ℝ)*μ.real {w | ∃ t, t<later w ∧ ‖pos T i (List.ofFn w) t-x‖≤(k:ℝ)} →
    μ.real {w | ∃ t, t<later w ∧ failure k ((List.ofFn w).take t)} ≤
      C*(k:ℝ)^(-100:ℝ)*μ.real enter →
    μ.real {w | stop active w<later w} ≤ (1+C)*(k:ℝ)^(-100:ℝ)*B := by
  classical
  intro μ stop later enter entry C0 capBound failBound
  let V := fun (w : Fin M → Rows I L) t => ‖pos T i (List.ofFn w) t-x‖≤(k:ℝ)
  let K := {w | cap k≤(capVisits (V w) (later w)).card}
  let F := {w | ∃ t, t<later w ∧ failure k ((List.ofFn w).take t)}
  have inUnion : {w | stop active w<later w} ⊆ K∪F := by
    intro w h
    change stop active w<later w at h
    have test := oneCapStopDifference n k active
      (fun t => radialSpliceFailure T i n ((List.ofFn w).take t))
      (fun b t => cap b ≤ radialVisitCount (fun u => ‖pos T i (List.ofFn w) u-x‖) b t)
      (fun b t => failure b ((List.ofFn w).take t)) h
    rcases test with capReached | failed
    · apply Or.inl
      refine capReached.trans (Finset.card_le_card ?_)
      intro t ht
      have ht' : t<stop active w+1 ∧ V w t := (capVisits_mem _ _ _).mp ht
      exact (capVisits_mem _ _ _).mpr ⟨by omega,ht'.2⟩
    · exact Or.inr ⟨stop active w,h,failed⟩
  have inner : {w | ∃ t, t<later w ∧ V w t} ⊆ enter := by
    intro w hw
    obtain ⟨t,ht,vis⟩ := hw
    change ‖pos T i (List.ofFn w) t-x‖≤(k:ℝ) at vis
    exact ⟨t,ht,vis.trans (by have h : (0:ℝ)≤k := Nat.cast_nonneg _; linarith)⟩
  have nz : 0≤(k:ℝ)^(-100:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    _ ≤ μ.real K+μ.real F :=
      (measureReal_mono (μ := μ) inUnion).trans (measureReal_union_le _ _)
    _ ≤ (k:ℝ)^(-100:ℝ)*B + C*(k:ℝ)^(-100:ℝ)*B :=
      add_le_add (capBound.trans (mul_le_mul_of_nonneg_left ((measureReal_mono inner).trans entry) nz))
        (failBound.trans (mul_le_mul_of_nonneg_left entry (mul_nonneg C0 nz)))
    _ = _ := by ring

#print axioms capCondOfCond
#print axioms capHistoryRefinement
#print axioms proposalCapStopDifference


open scoped InnerProductSpace NNReal

/-- Endpoint transfer from the whitened Gaussian over a comparison window.
A discrepancy of at most k leaves the gap between the 9k and 8k tests. -/
theorem capGaussianFreshTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (F B : Ω → Cell d)
    (mf : Measurable F) (mb : Measurable B) (k : ℝ) (kp : 0<k)
    (v : ℝ≥0) (variance : (v:ℝ)=64*k^2)
    (law : ∀ u : Cell d, P.map (fun z => ⟪u,B z⟫_ℝ) =
      gaussianReal 0 (v*⟨‖u‖^2,sq_nonneg _⟩))
    (ε : ℝ) (failure : P.real {z | k<‖F z-B z‖}≤ε) :
    1-(gaussianDensityConstant*(9/4))^d-ε≤P.real {z | 8*k<‖F z‖} := by
  have vp : 0<v := by
    change (0:ℝ)<(v:ℝ)
    rw [variance]
    positivity
  have sq : Real.sqrt (v:ℝ)=8*k := by
    rw [variance,show 64*k^2=(8*k)^2 by ring,Real.sqrt_sq (by positivity)]
  have ratio : 2*(9*k)/Real.sqrt (v:ℝ)=9/4 := by rw [sq]; field_simp; ring
  have small := gaussianSmallBall P B mb v vp 0 (9*k) (by positivity) law
  simp only [sub_zero,ratio] at small
  let E := {z | ‖F z‖≤8*k}
  have mE : MeasurableSet E := measurableSet_le mf.norm measurable_const
  have sub : E ⊆ {z | ‖B z‖≤9*k} ∪ {z | k<‖F z-B z‖} := by
    intro z hz
    by_cases h : k<‖F z-B z‖
    · exact Or.inr h
    · left
      have norm := norm_add_le (B z-F z) (F z)
      rw [sub_add_cancel,norm_sub_rev] at norm
      change ‖F z‖≤8*k at hz
      change ‖B z‖≤9*k
      linarith only [norm, hz,le_of_not_gt h]
  have bad := (measureReal_mono (μ := P) sub).trans (measureReal_union_le _ _)
  have h : {z | 8*k<‖F z‖}=Eᶜ := by ext z; simp [E]
  rw [h,measureReal_compl (μ := P) mE,measureReal_univ_eq_one]
  linarith only [small,failure,bad]

theorem capGaussianPositiveMargin {d : ℕ} (hd : 0<d) :
    0 < 1-(gaussianDensityConstant*(9/4))^d := by
  let c := Real.sqrt (2*Real.pi)
  have cPos : 0<c := Real.sqrt_pos_of_pos (by linarith [Real.pi_gt_three])
  have h : 9/4<c := by
    have s := Real.sq_sqrt (show 0≤2*Real.pi by positivity)
    by_contra! le
    have max' := pow_le_pow_left₀ cPos.le le 2
    nlinarith only [s,max',Real.pi_gt_three]
  have r : 0≤gaussianDensityConstant*(9/4) := by unfold gaussianDensityConstant; positivity
  have lt : gaussianDensityConstant*(9/4)<1 := by
    change c⁻¹*(9/4)<1
    rw [mul_comm,← div_eq_mul_inv,div_lt_iff₀ cPos,one_mul]
    exact h
  exact sub_pos.mpr (pow_lt_one₀ r lt hd.ne')

#print axioms capGaussianFreshTail
#print axioms capGaussianPositiveMargin


theorem capChooseSize (p : ℝ) (hp : 0<p) (p1 : p≤1) :
    ∃ A : ℝ, 25600≤p*A ∧ ∀ k : ℝ, 1≤Real.log k → 256≤A*Real.log k := by
  let A := (25600:ℝ)/p
  have cost := mul_le_mul_of_nonneg_left p1 (show (0:ℝ)≤25600 by norm_num)
  have a : 25600≤A := (le_div_iff₀ hp).mpr (by linarith only [cost])
  refine ⟨A,?_,?_⟩
  · dsimp [A]
    rw [mul_comm p,div_mul_cancel₀ _ hp.ne']
  · intro k h
    have lower := mul_le_mul_of_nonneg_left h (show 0≤A by linarith)
    linarith only [a,lower]

#print axioms capChooseSize

end ORRW.Theorem11.Coupling
