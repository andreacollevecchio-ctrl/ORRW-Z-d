import JumpStoppedAgreement

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum
open ORRW.Theorem11.GridCoupling.GenuineJump
variable {d M : ℕ}

noncomputable def atJump (s : MarkedSite d) (w : Fin M → Choices d) (t : ℕ) :=
  jumpRun s ((List.ofFn w).take t)

noncomputable def separation (s u : MarkedSite d) (w : Fin M → Choices d) (t : ℕ) : Zd d :=
  ((atJump s w t).1-s.1)-((atJump u w t).1-u.1)

private theorem suffixList {B : Type*} (w : Fin M → B) {k : ℕ} (hk : k≤M) :
    List.ofFn (proposalSuffix k (M-k) (by omega) w)=(List.ofFn w).drop k := by
  apply List.ext_getElem
  · simp
  · intro j h h'; simp [proposalSuffix,Nat.add_comm]

private theorem splitRun (s : MarkedSite d) (w : Fin M → Choices d) (k j : ℕ) :
    atJump s w (k+j) = jumpRun (atJump s w k) (((List.ofFn w).drop k).take j) := by
  unfold atJump jumpRun
  rw [← List.foldl_append]
  congr 1
  have := List.take_append_drop k ((List.ofFn w).take (k+j))
  simpa [List.take_take,List.drop_take,Nat.min_eq_left (Nat.le_add_right k j)] using this.symm

set_option maxHeartbeats 900000 in
/-- Conditional probability of agreement through the entire residual horizon,
including a stopping time whose value and states vary with the observed word. -/
theorem stopped_jump_agreement [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (half : 1/2≤a.toReal)
    (s u : MarkedSite d) (τ : (Fin M → Choices d) → ℕ) (stop : ProposalStoppingRule τ)
    (w₀ : Fin M → Choices d) (hk : τ w₀ ≤ M) (A : Finset (Zd d)) (g : Zd d → ℝ)
    (cover : ∀ x l, edgeFrom x l ∈ recenteredMarks (atJump s w₀ (τ w₀)) ∪
      recenteredMarks (atJump u w₀ (τ w₀)) → x ∈ A)
    (green : ∀ x ∈ A, (∑ j : Fin (M-τ w₀),(law d a ha).real {ω | Wpos d j.val ω=x})≤g x) :
    let μ := iid (choiceLaw (d := d) a ha) M
    let past := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
    μ past ≠ 0 → Real.exp (-(4*(1-a.toReal)*(∑ x ∈ A,g x))) ≤
      (cond μ past).real {w | ∀ t, τ w ≤ t → t ≤ M → separation s u w t=separation s u w (τ w)} := by
  intro μ past mass
  let k := τ w₀
  let n := M-k
  let read := proposalSuffix (N := M) (A := Choices d) k n (by dsimp [k,n]; omega)
  let b := atJump s w₀ k
  let c := atJump u w₀ k
  have mp := stoppedSuffixLaw (choiceLaw a ha) τ stop w₀ (show τ w₀+n ≤ M by dsimp [k,n]; omega) mass
  have lb := jump_agreement_green a ha half b c n A g cover green
  have lawEq : (cond μ past).real (read ⁻¹' agreement b c n) = (iid (choiceLaw a ha) n).real (agreement b c n) :=
    congrArg ENNReal.toReal (mp.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet)
  rw [← lawEq] at lb
  apply lb.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_cond_mem (μ := μ) (Set.to_countable past).measurableSet] with w hw
  intro good t ht tM
  have hist : stoppedProposalHistory τ w = stoppedProposalHistory τ w₀ := hw
  have tk : τ w=k := congrArg Prod.fst hist
  have pastEq : (List.ofFn w).take k=(List.ofFn w₀).take k := by
    simpa only [stoppedProposalHistory,tk,k] using congrArg Prod.snd hist
  have states (z : MarkedSite d) : atJump z w k=atJump z w₀ k := congrArg (jumpRun z) pastEq
  rw [tk] at ht ⊢
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  have agree := good j (show j≤n by dsimp [n]; omega)
  change (jumpRun b ((List.ofFn (read w)).take j)).1-b.1 =
    (jumpRun c ((List.ofFn (read w)).take j)).1-c.1 at agree
  rw [show List.ofFn (read w)=_ from suffixList w hk] at agree
  unfold separation
  rw [splitRun s,splitRun u,states s,states u]
  change _-_ = (b.1-s.1)-(c.1-u.1)
  abel_nf at agree ⊢
  linear_combination (norm := abel) agree

/-- A live restart can pay the expected number of visits of a fresh chain
to both sets of incident marked cells using the budget V. -/
def canRetry [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (s u : MarkedSite d) (V : ℝ)
    (w : Fin M → Choices d) (t : ℕ) : Prop :=
  ∃ A : Finset (Zd d), (∀ x l, edgeFrom x l ∈ recenteredMarks (atJump s w t) ∪
      recenteredMarks (atJump u w t) → x ∈ A) ∧
    (∑ x ∈ A, ∑ j : Fin (M-t), (law d a ha).real {ω | Wpos d j.val ω=x}) ≤ V

def lostAgreement (s u : MarkedSite d) (w : Fin M → Choices d) (b t : ℕ) : Prop :=
  b<t ∧ separation s u w t≠separation s u w b

/-- Geometric suppression of repeated failed retries at chronological,
path-dependent starts. No independence between successive tries is assumed. -/
theorem repeated_jump_retry [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (half : 1/2≤a.toReal)
    (s u : MarkedSite d) (M N : ℕ) (V : ℝ) (V0 : 0≤V) :
    let ready := canRetry (M := M) a ha s u V
    let fail := lostAgreement (M := M) s u
    let q := 1-Real.exp (-(4*(1-a.toReal)*V))
    (iid (choiceLaw a ha) M).real {w | retryFailureTick (fail w) M
      (retryStartTick (ready w) (fail w) M N)<M} ≤ q^(N+1) := by
  intro ready fail q
  have le : a.toReal≤1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have c0 : 0≤4*(1-a.toReal) := by linarith
  have q0 : 0≤q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg c0 V0)))
  have ks : ProposalStoppingRule (fun _ : Fin M → Choices d => M) := fun _ _ _ => rfl
  have rk : ∀ t (w v : Fin M → Choices d), (∀ i : Fin M, i.val<t → w i=v i) → (ready w t ↔ ready v t) := by
    intro t w v eq; simp only [ready,canRetry,atJump,proposalReadPrefix_eq t w v eq]
  have fk : ∀ b t (w v : Fin M → Choices d), (∀ i : Fin M, i.val<t → w i=v i) → (fail w b t ↔ fail v b t) := by
    intro b t w v eq
    by_cases bt : b<t
    · simp only [fail,lostAgreement,separation,atJump,proposalReadPrefix_eq t w v eq,
        proposalReadPrefix_eq b w v (fun j hj => eq j (hj.trans bt))]
    · simp [fail,lostAgreement,bt]
  apply retryAllFail _ ready fail _ ks (fun _ => le_rfl) rk fk q q0 N
  intro k _ w τ past live mass
  have stop := (retryClockRules ready fail _ ks rk fk k).1
  have rdy : ready w (τ w) := by
    cases k with
    | zero => exact (firstRecordTick_spec _ _).2.2 live
    | succ k => exact ((firstRecordTick_spec _ _).2.2 live).2
  obtain ⟨A,cover,low⟩ := rdy
  have chance := stopped_jump_agreement a ha half s u τ stop w live.le A _ cover (fun _ _ => le_rfl) mass
  let Q := cond (iid (choiceLaw a ha) M) past
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure mass
  apply retryFailureFromTrialSuccess Q {v | ∀ t, τ v ≤ t → t≤M → separation s u v t=separation s u v (τ v)} _
      (Real.exp (-(4*(1-a.toReal)*V))) _ _
  · intro v good lost
    have h := (firstRecordTick_spec (fun t => τ v<t ∧ fail v (τ v) t) M).2.2 lost
    exact h.2.2 (good _ h.1.le lost.le)
  · exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left low c0))).trans chance

private theorem coord_step (s : MarkedSite d) (w : Fin M → Choices d) (l : Fin d) (t : ℕ) (ht : t<M) :
    |((atJump s w (t+1)).1 l:ℝ)-((atJump s w t).1 l:ℝ)| ≤ 1 := by
  unfold atJump jumpRun
  rw [List.take_succ_eq_append_getElem (show t<(List.ofFn w).length by simpa using ht),List.foldl_append]
  let z := ((List.ofFn w).take t).foldl jumpStep s
  change |((jumpStep z _).1 l:ℝ)-(z.1 l:ℝ)|≤1
  unfold jumpStep
  split
  next => simp
  next u => simp [stepVec]; split_ifs <;> norm_num

/-- On paths with an eligible start in every H-window, the maximal
coordinate discrepancy has the same geometric retry tail. -/
theorem jump_error_on_ready_windows [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (half : 1/2≤a.toReal)
    (s u : MarkedSite d) (M H N : ℕ) (l : Fin d) (V : ℝ) (V0 : 0≤V) :
    let ready := canRetry (M := M) a ha s u V
    let windows := {w | ∀ b, b+H≤M → ∃ t, b≤t ∧ t<b+H ∧ ready w t}
    let err := {w | ∃ t≤M, 2*((H:ℝ)+1)*(N+1:ℝ) < abs (separation s u w t l:ℝ)}
    (iid (choiceLaw a ha) M).real (windows ∩ err) ≤
      (1-Real.exp (-(4*(1-a.toReal)*V)))^(N+1) := by
  intro ready windows err
  apply le_trans _ (repeated_jump_retry a ha half s u M N V V0)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨win,t,ht,bad⟩
  by_contra! quiet
  let Z := fun t => (separation s u w t l : ℝ)
  have zero : Z 0=0 := by simp [Z,separation,atJump,jumpRun]
  have step (j) (hj : j<M) : ‖Z (j+1)-Z j‖≤2*(1:ℝ) := by
    have b := coord_step s w l j hj
    have c := coord_step u w l j hj
    rw [Real.norm_eq_abs,abs_le]
    simp only [Z,separation,Pi.sub_apply,Int.cast_sub]
    rw [abs_le] at b c; constructor <;> linarith
  let f := lostAgreement s u w
  have few : retryFailureTick f M (retryStartTick (ready w) f M N)=M :=
    le_antisymm (retryFailure_bounded _ _ _) (le_of_not_gt quiet)
  have bound := retryScheduleErrorOfAgreement Z (ready w) f M H 0 N 1 (by norm_num) win step
    (fun b r br ok => by
      have no := ok r (by omega) le_rfl
      have same : separation s u w r=separation s u w b := by
        by_contra diff; exact no ⟨by omega,diff⟩
      simp [Z,same]) few t ht
  exact (not_le_of_gt bad) (by simpa [zero,Real.norm_eq_abs,Z] using bound)

#print axioms stopped_jump_agreement
#print axioms repeated_jump_retry
#print axioms jump_error_on_ready_windows
end ORRW.FreshLatticeSymmetry.NN
