import ClockRetryAgreement
import ReadyAtFromChildEstimates
import PeriodicMarkedGreenFromChild

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization JumpClock
open private ORRW.Theorem11.Coupling.clockForce ORRW.Theorem11.Coupling.cut_path_known from ClockRetryAgreement
open private ORRW.Theorem11.Coupling.pairReady ORRW.Theorem11.Coupling.splice_block_support from GlobalSpliceRetry
open private ORRW.Theorem11.Coupling.pair_windows ORRW.Theorem11.Coupling.section_real_le
  ORRW.Theorem11.Coupling.splice_good_take ORRW.Theorem11.Coupling.spliceReady_take from GlobalSpliceStages
open private ORRW.Theorem11.Coupling.cutoff_for_splices from SpliceGreenInduction

universe uI uL
variable {d : ℕ} {I : Type uI} {L : Type uL} {F : Type*} {T : Table (Cell d) I L}
variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
local notation "Row" => Rows I L

omit [Nonempty L] in
/-- Both walks have a ready tick in each complete window except on an
event of mass at most twice the single fresh-word exception. The restarted
type can depend on the entire prefix. -/
theorem clock_pair_window_mass (ν : Measure Row) [IsProbabilityMeasure ν]
    (o : I) (i j : ℕ) (K ε : ℝ) (ep : 0 ≤ ε) (pos : 0 < freshH (i+j))
    (fresh : ∀ l, (words ν (i+j)).real {w | ¬spliceWordGood T l (i+j) K (List.ofFn w)} ≤ ε) :
    ((words ν i).prod (words ν j)).real
      {z | z.2 ∉ globalSpliceWindows T o (i+j) K (List.ofFn z.1) j} ≤ ε+ε := by
  let m := i+j
  let main : Set (Word I L i × Word I L j) :=
    {z | ¬spliceWordGood T o m K (List.ofFn z.1++List.ofFn z.2)}
  let restart : Set (Word I L i × Word I L j) :=
    {z | ¬spliceWordGood T (cutState T o (List.ofFn z.1)).2.1 m K (List.ofFn z.2)}
  have left : ((words ν i).prod (words ν j)).real main ≤ ε := by
    rw [← eventAppend ν i j (fun p => ¬spliceWordGood T o m K p)]
    exact fresh o
  have right : ((words ν i).prod (words ν j)).real restart ≤ ε := by
    apply ORRW.Theorem11.Coupling.section_real_le _ _ _ _ ep
    intro u
    let l := (cutState T o (List.ofFn u)).2.1
    let E := {v : Word I L j | ¬spliceWordGood T l m K (List.ofFn v)}
    change (words ν j).real E ≤ ε
    have fit : j ≤ m := Nat.le_add_left ..
    let f := proposalPrefix (A := Row) j fit
    have mp : MeasurePreserving f (words ν m) (words ν j) := selectRows ν ⟨Fin.castLE fit,Fin.castLE_injective fit⟩
    have pull := congrArg ENNReal.toReal (mp.measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet)
    change (words ν m).real (f ⁻¹' E) = (words ν j).real E at pull
    rw [← pull]
    apply le_trans _ (fresh l)
    apply real_mono'
    intro w fail good
    apply fail
    change spliceWordGood T l m K (List.ofFn (proposalPrefix j fit w))
    rw [prefixList]
    exact ORRW.Theorem11.Coupling.splice_good_take _ _ _ _ _ _ good
  apply le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans (add_le_add left right))
  rintro ⟨u,v⟩ fail
  by_contra bad
  have ok₁ : spliceWordGood T o m K (List.ofFn u ++ List.ofFn v) :=
    Classical.byContradiction fun h => bad (Or.inl h)
  have ok₂ : spliceWordGood T (cutState T o (List.ofFn u)).2.1 m K (List.ofFn v) :=
    Classical.byContradiction fun h => bad (Or.inr h)
  exact fail (ORRW.Theorem11.Coupling.pair_windows T o m K (List.ofFn u) v pos ok₁ ok₂)

/-- Construct the clocks and all the trial inputs of the count splice. The
Green estimate is used at horizon m-1. No independence of the two traces
is assumed. -/
theorem clock_retries_of_word_windows (G : Geometry F T) (h : ℕ) (height : ∀ l,G.parent^[h] l=G.root)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (halfIdle : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (step : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ G.step) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a≤1), 2⁻¹≤a → ∀ (K C : ℝ), 0≤C →
      2*(1-a.toReal)*C*(3*(1+G.step)^2)^h*(2*K+4) ≤ 0.0005 →
      GreenBound T a ha C (m-1) →
      (∀ l, (words (tickLaw I L a ha) m).real {w | ¬spliceWordGood T l m K (List.ofFn w)} ≤ (m:ℝ)^(-1000:ℝ)) →
      ∀ o i j, i+j=m → Nonempty (CutRetry T (tickLaw I L a ha) o i j h) := by
  let c := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
  have cp : 0<c := by
    dsimp [c]
    rw [ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_inv]
    simp only [ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    positivity
  have logs := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [retryTrialRateFromLog.{max uI uL} c 0.0005 1 cp (by norm_num),logs,eventually_ge_atTop 2]
    with m rate logbig big
  intro a ha weak K C C0 small green fresh o i j eq
  subst m
  let m := i+j
  let ν := tickLaw I L a ha
  let ready := fun (u : Word I L i) => ORRW.Theorem11.Coupling.pairReady T o m K (List.ofFn u) (j := j)
  let force := fun (u : Word I L i) => ORRW.Theorem11.Coupling.clockForce T o (j := j) u h
  let valid : Set (Word I L i × Word I L j) := {z | z.2 ∈ globalSpliceWindows T o m K (List.ofFn z.1) j}
  have rk : ∀ u t (v w : Word I L j), (∀ k : Fin j,k.val<t → v k=w k) → (ready u v t ↔ ready u w t) := by
    intro u t v w seen
    simp only [ready,ORRW.Theorem11.Coupling.pairReady,proposalReadPrefix_eq t v w seen]
  have fk : ∀ u b (v w : Word I L j), (∀ k : Fin j,k.val<b+h → v k=w k) → (force u v b ↔ force u w b) := by
    intro u b v w seen
    simp only [force,ORRW.Theorem11.Coupling.clockForce,
      ORRW.Theorem11.Coupling.cut_path_known o u false v w seen,
      ORRW.Theorem11.Coupling.cut_path_known o u true v w seen]
  refine ⟨⟨ready,force,valid,fun _ _ _ hs => hs,rk,fk,fun u v good => good,?_,?_⟩⟩
  · intro u k _ w fail start E live mass
    let s := cutState T o (List.ofFn u)
    let kill := fun _ : Word I L j => j
    have failKnown := retryObservedFailure_known (force u)
      (fun v t => (cutPath T o u false v t).1-(cutPath T o u true v t).1)
      (fun v t => (cutPath T o u false v t).2=(cutPath T o u true v t).2) h (fk u)
      (fun t v z seen => by simp only [ORRW.Theorem11.Coupling.cut_path_known o u false v z seen,
        ORRW.Theorem11.Coupling.cut_path_known o u true v z seen])
      (fun t v z seen => by simp only [ORRW.Theorem11.Coupling.cut_path_known o u false v z seen,
        ORRW.Theorem11.Coupling.cut_path_known o u true v z seen])
    have stop := (retryClockRules (ready u) fail kill (fun _ _ _ => rfl) (rk u) failKnown k).1
    have bound (v) : start v ≤ j := retryStart_bounded (ready u v) (fail v) j k
    have active : ready u w (start w) := by
      cases k with
      | zero => exact (firstRecordTick_spec _ _).2.2 live
      | succ k => exact ((firstRecordTick_spec _ _).2.2 live).2
    let V := (3*(1+G.step)^2)^h*(2+2*(K+1)*Real.log m)
    choose A a1 a2 pot using ORRW.Theorem11.Coupling.splice_block_support T G.step G.step_nonneg step
      o m K (List.ofFn u) w (start w) active h
    have trial := attempt_conditional_length G noLoop a ha weak halfIdle s h j (j+(h+(m-1))) (m-1)
      (by dsimp [m]; omega) le_rfl height start kill stop bound (fun _ => le_rfl) w A C V C0
      (green_of_greenBound T a ha C (m-1) green G.root) (fun z _ => ⟨a1 z,a2 z,pot z⟩) mass
    have ar : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
    have wt : 0 ≤ 2*(1-a.toReal)*C*(3*(1+G.step)^2)^h := by have := sub_nonneg.mpr ar; positivity
    have vb : 2*(1-a.toReal)*C*V ≤ 0.0005*Real.log m := calc
      _ = (2*(1-a.toReal)*C*(3*(1+G.step)^2)^h)*(2+2*(K+1)*Real.log m) := by dsimp [V]; ring
      _ ≤ (2*(1-a.toReal)*C*(3*(1+G.step)^2)^h)*((2*K+4)*Real.log m) :=
        mul_le_mul_of_nonneg_left (by change 1 ≤ Real.log (m:ℝ) at logbig; linarith) wt
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right small (by change 1 ≤ Real.log (m:ℝ) at logbig; linarith)
    haveI : IsProbabilityMeasure (cond (words ν j) E) := cond_isProbabilityMeasure mass
    apply rate (cond (words ν j) E) _ _ (successful_clock_attempt G o u height start)
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg vb)) cp.le).trans trial.2
  · have two : (2:ℝ) ≤ m := by exact_mod_cast big
    have mp : 0 < (m:ℝ) := by linarith
    have span : 0 < freshH m := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos mp _)
    apply (clock_pair_window_mass ν o i j K _ (by positivity) span fresh).trans
    have le := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤m) (by norm_num : (-1000:ℝ)≤ -5)
    have rhs : (m:ℝ)^(-5:ℝ) = ((m:ℝ)^5)⁻¹ := by rw [Real.rpow_neg mp.le]; congr 1; exact Real.rpow_natCast _ 5
    rw [rhs] at le
    change (m:ℝ)^(-1000:ℝ) + _ ≤ 1/(m:ℝ)^4
    calc _ ≤ ((m:ℝ)^5)⁻¹ + ((m:ℝ)^5)⁻¹ := add_le_add le le
         _ ≤ _ := by
           rw [← one_div, ← add_div, div_le_div_iff₀ (pow_pos mp 5) (pow_pos mp 4), pow_succ (m:ℝ) 4]
           nlinarith only [mul_nonneg (sub_nonneg.mpr two) (pow_nonneg mp.le 4)]

#print axioms clock_pair_window_mass
#print axioms clock_retries_of_word_windows
end ORRW.Theorem11.Coupling
