import MarkedGenuineGreen

/-! # Global splice retries at deterministic cuts
The two full traces are those of the original fresh walk and of the walk
restarted from its cut type. Both potentials are measured in their own
coordinates. The retry clock stops at the end of the unread suffix.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
universe uI uL
variable {d : ℕ} {I : Type uI} {L : Type uL}
local notation "Row" => Rows I L
local notation "State" => Cell d × I × Marks (Cell d) I

def spliceReady (T : Table (Cell d) I L) (i : I) (m : ℕ) (K : ℝ) (p : List Row) :=
  ReadyAt (pos T i p) K m p.length

private def pairReady (T : Table (Cell d) I L) (i : I) (m : ℕ) (K : ℝ) (p : List Row)
    {j : ℕ} (v : Fin j → Row) (t : ℕ) :=
  let q := (List.ofFn v).take t
  let s := run T (0,i,∅) p
  spliceReady T i m K (p++q) ∧ spliceReady T s.2.1 m K q

/-- Each window before the deterministic end of the suffix has a tick at which
both full-trace potentials are small. This event may depend on future rows. -/
def globalSpliceWindows (T : Table (Cell d) I L) (i : I) (m : ℕ) (K : ℝ) (p : List Row)
    (j : ℕ) : Set (Fin j → Row) := {v | ∀ b, b+freshH m ≤ j →
        ∃ t, b ≤ t ∧ t < b+freshH m ∧ pairReady T i m K p v t}

open private ORRW.Theorem11.Coupling.in_trace ORRW.Theorem11.Coupling.support_centered
  ORRW.Theorem11.Coupling.potential_centered ORRW.Theorem11.Coupling.block_support
  ORRW.Theorem11.Coupling.potential_union from RecordedReadySupport

private theorem splice_support (T : Table (Cell d) I L) (i : I) (m : ℕ) (K : ℝ)
    (p : List Row) (ready : spliceReady T i m K p) :
    ∃ A : Finset (Cell d), MarkSupport (A : Set (Cell d)) (run T (0,i,∅) p).2.2 ∧
      retryPotential A ≤ (K+1)*Real.log m := by
  let z := run T (0,i,∅) p
  let U := traceSet (pos T i p) p.length
  refine ⟨U.image (fun y => y-z.1),
    ORRW.Theorem11.Coupling.support_centered U z (ORRW.Theorem11.Coupling.in_trace T i p),?_⟩
  rw [ORRW.Theorem11.Coupling.potential_centered]
  simpa only [spliceReady,ReadyAt,pos,List.take_length,z,U] using ready

private theorem splice_block_support (T : Table (Cell d) I L) (J : ℝ) (J0 : 0≤J)
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ J) (i : I) (m : ℕ) (K : ℝ) (p : List Row)
    {j : ℕ} (v : Fin j → Row) (t : ℕ) (ready : pairReady T i m K p v t)
    (h : ℕ) (w : Fin h → Row) :
    let s := run T (0,i,∅) p
    let q := (List.ofFn v).take t
    ∃ A : Finset (Cell d),
      MarkSupport (A : Set (Cell d)) (run T (run T s q) (List.ofFn w)).2.2 ∧
      MarkSupport (A : Set (Cell d)) (run T (run T (0,s.2.1,∅) q) (List.ofFn w)).2.2 ∧
      retryPotential A ≤ (3*(1+J)^2)^h*(2+2*(K+1)*Real.log m) := by
  intro s q
  obtain ⟨A,markA,potA⟩ := splice_support T i m K (p++q) ready.1
  obtain ⟨B,markB,potB⟩ := splice_support T s.2.1 m K q ready.2
  rw [ORRW.InnerHitContinuation.run_append] at markA
  obtain ⟨U,suppU,wu⟩ := ORRW.Theorem11.Coupling.block_support T J J0 step _ A markA (List.ofFn w)
  obtain ⟨V,suppV,wv⟩ := ORRW.Theorem11.Coupling.block_support T J J0 step _ B markB (List.ofFn w)
  refine ⟨U∪V,fun u v he => ⟨Finset.mem_union_left _ (suppU u v he).1, Finset.mem_union_left _ (suppU u v he).2⟩,
    fun u v he => ⟨Finset.mem_union_right _ (suppV u v he).1,Finset.mem_union_right _ (suppV u v he).2⟩,?_⟩
  rw [List.length_ofFn] at wu wv
  have hpot : (1+retryPotential A)+(1+retryPotential B) ≤ 2+2*(K+1)*Real.log m := by linarith
  have total := mul_le_mul_of_nonneg_left hpot (by positivity : 0 ≤ (3*(1+J)^2)^h)
  linarith [ORRW.Theorem11.Coupling.potential_union U V]

/-- On the good windows, the global discrepancy at an arbitrary deterministic cut
has probability at most m^(-450). The preceding Green horizon m-1 supplies every
live trial, uniformly over cuts, observed words and reinforcement in the budget. -/
theorem global_splice_on_windows {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (step : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ G.step) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a≤1), 2⁻¹ ≤ a → ∀ (K C : ℝ), 0 ≤ C →
      2*(1-a.toReal)*C*(3*(1+G.step)^2)^G.height*(2*K+4) ≤ 0.0005 →
      GreenBound T a ha C (m-1) → ∀ (i : I) (p : List Row) (j : ℕ), j ≤ m →
      (words (tickLaw I L a ha) j).real (globalSpliceWindows T i m K p j ∩
        {v | ∃ t ≤ j, (m:ℝ)^(0.05:ℝ) < ‖recordedOffset T (run T (0,i,∅) p) (List.ofFn v) t‖}) ≤
        (m:ℝ)^(-450:ℝ) := by
  let h := G.height
  let J := G.step
  have J0 : 0 ≤ J := G.step_nonneg
  let c := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
  have cp : 0 < c := by
    dsimp [c]
    rw [ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_inv]
    simp only [ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    positivity
  have logs : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log (m:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [retry_uniform.{max uI uL} J J0 h,
    retryTrialRateFromLog.{max uI uL} c 0.0005 1 cp (by norm_num), logs] with m retry rate logbig
  intro a ha weak K C C0 small green i p j jm
  let s := run T (0,i,∅) p
  let ν := tickLaw I L a ha
  let μ := words ν j
  let ready := pairReady T i m K p (j := j)
  let fail := recordedAttempt T s G.label h (m := j)
  let kill := fun _ : Fin j → Row => j
  have ks : ProposalStoppingRule kill := fun _ _ _ => rfl
  have known : ∀ t (w v : Fin j → Row), (∀ l : Fin j, l.val<t → w l=v l) → (ready w t ↔ ready v t) := by
    intro t w v eqn
    simp only [ready,pairReady,proposalReadPrefix_eq t w v eqn]
  have failKnown := recordedAttempt_known T s G.label h j
  apply retry d Row j μ (fun w t => recordedOffset T s (List.ofFn w) t) ready fail kill ks
    (fun _ => le_rfl) known failKnown _ (fun _ => by simp [recordedOffset,pos,run])
    (fun w t ht => recordedOffset_step T s J step w t ht)
    (fun _ _ _ late ne => Or.inr ⟨late,Or.inl ne⟩) (fun _ good => good)
  intro k _ w start H live mass
  have stop := (retryClockRules ready fail kill ks known failKnown k).1
  have bound (v) : start v ≤ j := retryStart_bounded (ready v) (fail v) j k
  have isReady : ready w (start w) := by
    cases k with
    | zero => exact (firstRecordTick_spec _ _).2.2 live
    | succ k => exact ((firstRecordTick_spec _ _).2.2 live).2
  let V' := (3*(1+J)^2)^h*(2+2*(K+1)*Real.log m)
  choose A a1 a2 pot using splice_block_support T J J0 step i m K p w (start w) isReady h
  have trial := attempt_conditional_length G noLoop a ha weak holdHalf s h j (j+(h+(m-1))) (m-1)
    (by omega) le_rfl G.reaches start kill stop bound (fun _ => le_rfl) w A C V' C0
    (green_of_greenBound T a ha C (m-1) green G.root) (fun z _ => ⟨a1 z,a2 z,pot z⟩) mass
  have ar : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have wt : 0 ≤ 2*(1-a.toReal)*C*(3*(1+J)^2)^h := by have := sub_nonneg.mpr ar; positivity
  have vb : 2*(1-a.toReal)*C*V' ≤ 0.0005*Real.log m := calc
    _ = (2*(1-a.toReal)*C*(3*(1+J)^2)^h)*(2+2*(K+1)*Real.log m) := by dsimp [V']; ring
    _ ≤ (2*(1-a.toReal)*C*(3*(1+J)^2)^h)*((2*K+4)*Real.log m) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [logbig]) wt
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right small (by linarith)
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond μ H) := cond_isProbabilityMeasure mass
  apply rate (ProbabilityTheory.cond μ H) _ _ (success_avoids_failure T s G.label h start kill)
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg vb)) cp.le).trans trial.2

#print axioms global_splice_on_windows
end ORRW.Theorem11.Coupling
