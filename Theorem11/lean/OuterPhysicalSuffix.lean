import OuterPotentialRetryWindows
import PolicyOffsetRetryBridge

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
universe u v
variable {d : ℕ} {I : Type u} {L : Type v}
local notation "Row" => Rows I L

/-- The artificial suffix can extend beyond the physical word, but every prefix
ending inside that word is exactly the old observed prefix plus the new rows. -/
theorem suffixExtend_take_append {A : Type*} {M m : ℕ} (w : Fin M → A) (k t : ℕ)
    (x : Fin m → A) (ht : t ≤ m) (fit : k+t ≤ M) :
    (List.ofFn (suffixExtend w k m x)).take (k+t) =
      (List.ofFn w).take k ++ (List.ofFn x).take t := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_ofFn,List.length_append]
    omega
  · intro n hn hn'
    simp only [List.getElem_take,List.getElem_ofFn]
    by_cases h : n < k
    · rw [List.getElem_append_left (by simp only [List.length_take,List.length_ofFn]; omega)]
      simp only [List.getElem_take,List.getElem_ofFn,suffixExtend]
      rw [dif_neg (by omega)]
    · rw [List.getElem_append_right (by simp only [List.length_take,List.length_ofFn]; omega)]
      simp only [List.getElem_take,List.getElem_ofFn,suffixExtend]
      rw [dif_pos (by simp only [List.length_take,List.length_ofFn] at hn; omega)]
      congr 1
      apply Fin.ext
      simp only [List.length_take,List.length_ofFn,Fin.val_mk]
      omega

theorem suffixExtend_suffix_take {A : Type*} {M m : ℕ} (w : Fin M → A) (k t : ℕ)
    (x : Fin m → A) (ht : t ≤ m) (fit : k+t ≤ M) :
    ((List.ofFn (suffixExtend w k m x)).drop k).take t = (List.ofFn x).take t := by
  have h := congrArg (List.drop k) (suffixExtend_take_append w k t x ht fit)
  rw [List.take_add, List.drop_append_of_le_length (by simp; omega)] at h
  simpa [List.length_take,Nat.min_eq_left (show k ≤ M by omega)] using h

/-- The regional suffix over any hypothetical unread rows agrees with the actual
policy at every included tick up to its clock, even when the physical word ends
before all m rows are available. -/
theorem outer_suffix_path {T : Table (Cell d) I L} (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (J ρ : ℝ) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (hρ : ρ + J ≤ 4*(R:ℝ))
    (region : Set (Cell d)) (reg : ∀ y ∈ region, ‖y‖ ≤ ρ)
    {m : ℕ} (w : Fin (N+1+(hScale (R:ℝ)+1)) → Row) (k : ℕ)
    (Tstop : (Fin (N+1+(hScale (R:ℝ)+1)) → Row) → ℕ)
    (bound : ∀ v, Tstop v ≤ N+1+(hScale (R:ℝ)+1))
    (x : Fin m → Row) (active : k ≤ Tstop (suffixExtend w k m x))
    (t : ℕ) :
    let p := (List.ofFn w).take k
    let s := (policyAt P p).1
    let v := suffixExtend w k m x
    let kill := policyRegionKill T s {y | y-c ∈ region} (suffixTerminal Tstop w k m) x
    t ≤ kill → policyPath T i R N c C P v (k+t) =
      (run T s ((List.ofFn x).take t)).1-c := by
  intro p s v kill ht
  change k ≤ Tstop v at active
  have lim : kill ≤ min m (Tstop v-k) := (firstRecordTick_spec _ _).1
  have htM : k+t ≤ N+1+(hScale (R:ℝ)+1) := by have := bound v; omega
  have hpre : (List.ofFn v).take k = p := by
    simpa [p,v] using suffixExtend_take_append w k 0 x (by omega) (by omega)
  have hq (j : ℕ) (hj : j ≤ t) : ((List.ofFn v).drop k).take j = (List.ofFn x).take j :=
    suffixExtend_suffix_take w k j x (by omega) (by omega)
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [policyPath_eq_run T i R N c C P J ρ step hρ v k t ?_, hpre, hq t le_rfl]
    intro j hj
    have eq := ih j hj (by omega) (by omega) (fun n hn => hq n (by omega))
    rw [eq]
    exact reg _ (not_not.mp ((firstRecordTick_spec (fun u =>
      (run T s ((List.ofFn x).take u)).1 ∉ {y | y-c ∈ region})
      (suffixTerminal Tstop w k m x)).2.1 j (by omega : j < kill)))

/-- Certificates on the absolute physical ticks convert to certificates on the
unread suffix simply by shifting the integer tick index. -/
theorem rc_shift (cert : ℕ → Prop) (k j H : ℕ) :
    rc (fun t => cert (k+t)) j H = rc cert (k+j) H := by
  simp only [rc,Nat.add_assoc]

/-- Replacing unread rows leaves the observed cut unchanged. The original
interruption cannot move to or before the entrance. -/
theorem suffixExtend_active {A : Type*} {M m : ℕ} (w : Fin M → A)
    (k : ℕ) (x : Fin m → A) (Tstop : (Fin M → A) → ℕ)
    (stop : ProposalStoppingRule Tstop) (active : k < Tstop w) :
    k < Tstop (suffixExtend w k m x) := by
  by_contra! no
  have same := stop (suffixExtend w k m x) w (fun j hj => by
    unfold suffixExtend
    rw [dif_neg (by omega)])
  omega

/-- Conditional probability transfer with padding to M+m rows. The physical
terminal still uses the original word; the extra rows cannot be charged to it. -/
theorem outer_atom_of_suffix [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] {T : Table (Cell d) I L} (i : I) (R N : ℕ)
    (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (ν : Measure Row) [IsProbabilityMeasure ν]
    (Tstop : (Fin (N+1+(hScale (R:ℝ)+1)) → Row) → ℕ)
    (hTs : ProposalStoppingRule Tstop)
    (hT2 : ∀ v, Tstop v ≤ N+1+(hScale (R:ℝ)+1))
    (region : Set (Cell d)) (ρ J : ℝ) (hreg : ∀ y ∈ region, ‖y‖ ≤ ρ)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J) (hρ : ρ+J ≤ 4*(R:ℝ))
    (σ : (Fin (N+1+(hScale (R:ℝ)+1)) → Row) → ℕ)
    (hrule : ProposalStoppingRule σ) (w : Fin (N+1+(hScale (R:ℝ)+1)) → Row)
    (hlt : σ w < Tstop w) (m : ℕ)
    (hpos : words ν (N+1+(hScale (R:ℝ)+1)) (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0) :
    let p := (List.ofFn w).take (σ w)
    let s := (policyAt P p).1
    let kill := policyRegionKill T s {y | y-c ∈ region} (suffixTerminal Tstop w (σ w) m)
    (words ν m).real {x | ∃ t ≤ kill x, (m:ℝ)^(0.49:ℝ) <
      ‖recordedOffset T s (List.ofFn x) t‖} ≤ (m:ℝ)^(-7:ℝ) →
    ∃ D : Set (Fin (N+1+(hScale (R:ℝ)+1)) → Row),
      (cond (words ν (N+1+(hScale (R:ℝ)+1))) (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w})).real D ≤
        (m:ℝ)^(-7:ℝ) ∧
      ∀ v ∈ stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}, v ∉ D →
        ∀ j ≤ m, σ w+j ≤ Tstop v → (∀ k < j, policyPath T i R N c C P v (σ w+k) ∈ region) →
          ‖recordedOffset T s ((List.ofFn v).drop (σ w)) j‖ ≤ (m:ℝ)^(0.49:ℝ) := by
  intro p s kill bound
  let M := N+1+(hScale (R:ℝ)+1)
  let k := σ w
  have hk : k ≤ M := by have := hT2 w; omega
  have hM : M ≤ M+m := Nat.le_add_right _ _
  haveI : Nonempty Row := ⟨fun _ => (Classical.arbitrary L, false)⟩
  obtain ⟨w₀, hext⟩ : ∃ w₀ : Fin (M+m) → Row, restrictWord hM w₀ = w :=
    ⟨fun z => if h : z.val < M then w ⟨z.val,h⟩ else Classical.arbitrary Row, by
      funext z
      exact dif_pos z.isLt⟩
  let τ := fun u : Fin (M+m) → Row => σ (restrictWord hM u)
  have same : τ w₀ = k := by simp only [τ,hext,k]
  have fit : τ w₀ + m ≤ M+m := by omega
  have hatom := lifted_atom_eq hM σ w w₀ hext hk
  have hrule' : ProposalStoppingRule τ := by
    intro u v huv
    exact hrule (restrictWord hM u) (restrictWord hM v) (fun j hj => huv (Fin.castLE hM j) hj)
  let A := stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}
  let A' := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
  have hEm : MeasurableSet A := (Set.to_countable _).measurableSet
  have hmp := restrictWord_measurePreserving ν hM
  have hpos' : words ν (M+m) A' ≠ 0 := by
    change words ν (M+m) (stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}) ≠ 0
    rw [hatom, ← Measure.map_apply hmp.measurable hEm, hmp.map_eq]
    exact hpos
  let D : Set (Fin M → Row) := {v | v ∈ A ∧
    ∃ j ≤ m, k+j ≤ Tstop v ∧ (∀ n < j, policyPath T i R N c C P v (k+n) ∈ region) ∧
      (m:ℝ)^(0.49:ℝ) < ‖recordedOffset T s ((List.ofFn v).drop k) j‖}
  let E : Set (Fin m → Row) := {x | ∃ t ≤ kill x, (m:ℝ)^(0.49:ℝ) <
    ‖recordedOffset T s (List.ofFn x) t‖}
  refine ⟨D,?_,?_⟩
  · haveI : IsProbabilityMeasure (cond (words ν (M+m)) A') := cond_isProbabilityMeasure hpos'
    have push := map_cond_restrictWord ν hM A hEm
    have eq : (cond (words ν M) A) D =
        (cond (words ν (M+m)) A') (restrictWord hM ⁻¹' D) := by
      change _ = (cond (words ν (M+m)) (stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀})) _
      rw [hatom,← push,Measure.map_apply hmp.measurable (Set.to_countable D).measurableSet]
    have inc : restrictWord hM ⁻¹' D ⊆ proposalSuffix (τ w₀) m fit ⁻¹' E := by
      intro u hu
      let v := restrictWord hM u
      let x := proposalSuffix (τ w₀) m fit u
      obtain ⟨hvA,j,hjm,hjt,hpath,hoff⟩ := hu
      have hvtake : (List.ofFn v).take k = p := (atom_take_eq σ hvA).2
      have hvrows := rows_eq_of_take_eq v w k hvtake
      have agree : ∀ z : Fin M, z.val < k+m → suffixExtend w k m x z = v z := by
        intro z hz
        by_cases h : k ≤ z.val
        · have h' : z.val-k < m := by omega
          unfold suffixExtend
          rw [dif_pos ⟨h,h'⟩]
          change u ⟨τ w₀+(z.val-k),_⟩ = u (Fin.castLE hM z)
          exact congrArg u (Fin.ext (by change τ w₀ + (z.val-k) = z.val; omega))
        · unfold suffixExtend
          rw [dif_neg (by omega)]
          exact (hvrows z (by omega)).symm
      have tm := stop_min_eq hTs agree
      change k+j ≤ Tstop v at hjt
      change min (Tstop (suffixExtend w k m x)) (k+m) = min (Tstop v) (k+m) at tm
      have hterminal : j ≤ suffixTerminal Tstop w k m x := by
        unfold suffixTerminal
        change min m (Tstop (suffixExtend w k m x)-k) ≥ j
        omega
      have hjM : k+j ≤ M := (show k+j ≤ Tstop v from hjt).trans (hT2 v)
      have stay := stay_of_region T i R N c C P J ρ step hρ region hreg v k j hpath
      have hs : (policyAt P ((List.ofFn v).take k)).1 = s := by rw [hvtake]
      refine ⟨j, kill_ge_of_stay T s _ _ x j hterminal ?_, ?_⟩
      · intro n hn
        have takeEq := suffix_take_restrict hM u (τ w₀) m fit n (by omega) (by omega) k same.symm
        change (run T s ((List.ofFn x).take n)).1-c ∈ region
        rw [takeEq,← hs]
        exact stay n hn
      · rw [recordedOffset_suffix_restrict T s hM u (τ w₀) m fit j hjm (by omega) k same.symm]
        exact hoff
    have unread := fresh_event_conditional ν τ hrule' w₀ fit hpos' E (Set.to_countable E).measurableSet
    rw [measureReal_def,eq]
    exact (measureReal_mono (μ := cond (words ν (M+m)) A') inc).trans (by
      rw [measureReal_def,unread]
      exact bound)
  · intro v hv hvD j hj hjt hpath
    exact le_of_not_gt (fun ex => hvD ⟨hv,j,hj,hjt,hpath,ex⟩)

end ORRW.Theorem11.Coupling
