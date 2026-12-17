import RecordedAnnulusCrossing

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
variable {d M N : ℕ} {I L A : Type*}

private theorem prefixTake (fit : M≤N) (w : Fin N → A) (t : ℕ) (ht : t≤M) :
    (List.ofFn (proposalPrefix M fit w)).take t = (List.ofFn w).take t := by
  rw [prefixList,List.take_take,min_eq_left ht]

private theorem first_congr {P Q : ℕ → Prop} {b : ℕ} (h : ∀ j<b, P j ↔ Q j) :
    firstRecordTick P b = firstRecordTick Q b := by
  have p := firstRecordTick_spec P b
  have q := firstRecordTick_spec Q b
  apply le_antisymm <;> apply le_of_not_gt <;> intro lt
  · exact p.2.1 _ lt ((h _ (lt.trans_le p.1)).2 (q.2.2 (lt.trans_le p.1)))
  · exact q.2.1 _ lt ((h _ (lt.trans_le q.1)).1 (p.2.2 (lt.trans_le q.1)))

theorem sigma_prefix (T : Table (Cell d) I L) (i : I) (x : Cell d) (n : ℕ)
    (act : Finset ℕ) (cap : ℕ → ℕ) (failure : ℕ → List (Rows I L) → Prop)
    (fit : M≤N) (hn : n≤M) (w : Fin N → Rows I L) :
    proposalSigma T i x n act cap failure (proposalPrefix M fit w) =
    proposalSigma T i x n act cap failure w := by
  apply first_congr
  intro t ht
  have tm : t≤M := by omega
  have count (b : ℕ) :
      radialVisitCount (fun u => ‖pos T i (List.ofFn (proposalPrefix M fit w)) u-x‖) b t =
      radialVisitCount (fun u => ‖pos T i (List.ofFn w) u-x‖) b t := by
    unfold radialVisitCount
    congr 1
    apply Finset.filter_congr
    intro u hu
    have um : u≤M := (Nat.le_of_lt_succ (Finset.mem_range.mp hu)).trans tm
    simp only [pos,prefixTake fit w u um]
  simp only [prefixTake fit w t tm,count]

theorem inward_prefix (T : Table (Cell d) I L) (i : I) (x : Cell d) (n : ℕ)
    (act : Finset ℕ) (cap : ℕ → ℕ) (failure : ℕ → List (Rows I L) → Prop)
    (W : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) (k : ℕ) (elapsed inner outer : ℝ)
    (fit : M≤N) (hn : n≤M) (w : Fin N → Rows I L) :
    inwardAtTicks (stoppedRadius T i W x r k (proposalPrefix M fit w))
        (proposalSigma T i x n act cap failure (proposalPrefix M fit w)-k) elapsed inner outer ↔
    inwardAtTicks (stoppedRadius T i W x r k w)
        (proposalSigma T i x n act cap failure w-k) elapsed inner outer := by
  rw [sigma_prefix T i x n act cap failure fit hn w]
  let σ := proposalSigma T i x n act cap failure w
  have maxTick : σ ≤ n+1 := (firstRecordTick_spec _ _).1
  have radii (u : ℕ) (hu : u<σ-k) :
      stoppedRadius T i W x r k (proposalPrefix M fit w) u = stoppedRadius T i W x r k w u := by
    have um : k+u≤M := by omega
    simp only [stoppedRadius,← Nat.cast_add,proposalPath_atTick,pos,prefixTake fit w _ um]
  constructor <;> rintro ⟨j,jt,hj,inside,outside⟩ <;> refine ⟨j,jt,hj,?_,?_⟩
  · rwa [← radii j hj]
  · intro u hu
    rw [← radii u (hu.trans_lt hj)]
    exact outside u hu
  · rwa [radii j hj]
  · intro u hu
    rw [radii u (hu.trans_lt hj)]
    exact outside u hu

theorem stop_prefix {τ : (Fin M → A) → ℕ} (stop : ProposalStoppingRule τ) (fit : M≤N) :
    ProposalStoppingRule (τ ∘ proposalPrefix M fit) := by
  intro w v same
  apply stop
  intro j hj
  exact same (Fin.castLE fit j) hj

/-- Adding unused iid proposals preserves the conditional probability of the
actual crossing at an observed history. The padded supply can therefore be
chosen after the comparison time is specified. -/
theorem crossing_conditional_prefix [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (T : Table (Cell d) I L) (i : I) (x : Cell d) (n : ℕ)
    (act : Finset ℕ) (cap : ℕ → ℕ) (failure : ℕ → List (Rows I L) → Prop)
    (W : Matrix (Fin d) (Fin d) ℝ) (r elapsed inner outer : ℝ)
    (fit : M≤N) (hn : n≤M) (τ : (Fin M → Rows I L) → ℕ)
    (bounded : ∀ v, τ v≤M) (v₀ : Fin N → Rows I L) :
    let π := proposalPrefix (A:=Rows I L) M fit
    let τ' := τ ∘ π
    let k := τ' v₀
    let E := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ (π v₀)}
    let E' := stoppedProposalHistory τ' ⁻¹' {stoppedProposalHistory τ' v₀}
    let C := {w | inwardAtTicks (stoppedRadius T i W x r k w)
      (proposalSigma T i x n act cap failure w-k) elapsed inner outer}
    let C' := {w | inwardAtTicks (stoppedRadius T i W x r k w)
      (proposalSigma T i x n act cap failure w-k) elapsed inner outer}
    (words ν N) E' = (words ν M) E ∧
      (ProbabilityTheory.cond (words ν N) E') C' = (ProbabilityTheory.cond (words ν M) E) C := by
  intro π τ' k E E' C C'
  have mp : MeasurePreserving π (words ν N) (words ν M) :=
    selectRows ν ⟨Fin.castLE fit,Fin.castLE_injective fit⟩
  have hist (w : Fin N → Rows I L) :
      stoppedProposalHistory τ' w = stoppedProposalHistory τ (π w) := by
    change (_, (List.ofFn w).take (τ (π w))) = (_, (List.ofFn (π w)).take (τ (π w)))
    rw [prefixTake fit w _ (bounded _)]
    rfl
  have e : E'=π ⁻¹' E := by
    ext w
    change (stoppedProposalHistory τ' w = stoppedProposalHistory τ' v₀) ↔ _
    rw [hist,hist]
    rfl
  have c : C'=π ⁻¹' C := by
    ext w
    exact (inward_prefix T i x n act cap failure W r k elapsed inner outer fit hn w).symm
  have mass := mp.measure_preimage (s:=E) (Set.Countable.measurableSet (Set.to_countable E)).nullMeasurableSet
  rw [e,c,ProbabilityTheory.cond_apply (Set.Countable.measurableSet (Set.to_countable _)) _,ProbabilityTheory.cond_apply (Set.Countable.measurableSet (Set.to_countable E)) _,mass,
    ← Set.preimage_inter,mp.measure_preimage (Set.Countable.measurableSet (Set.to_countable (E ∩ C))).nullMeasurableSet]
  exact ⟨rfl,rfl⟩

#print axioms sigma_prefix
#print axioms inward_prefix
#print axioms stop_prefix
#print axioms crossing_conditional_prefix
end ORRW.Theorem11.Coupling
