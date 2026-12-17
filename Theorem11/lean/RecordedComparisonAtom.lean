import RecordedTrialInputs

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L
local notation "State" => Cell d × I × Marks (Cell d) I

def jointUsable (T : Table (Cell d) I L) (i : I) (b : ℕ) (B K : ℝ) (p : List Row)
    (v : Fin (b^2) → Row) (t : ℕ) : Prop :=
  let q := (List.ofFn v).take t
  contUsable T i b B p q ∧ freshUsable T (recordedState T i p p.length).2.1 b K q

/-- Forcing followed by agreement of translated positions and types up to killing.
All quantities are evaluated on the realized word at its own attempt start. -/
def successfulAttempt (T : Table (Cell d) I L) (s : State) (lab : I → L) (L₀ : ℕ)
    {m : ℕ} (start kill : (Fin m → Row) → ℕ) : Set (Fin m → Row) :=
  {v | (∀ j : Fin m, start v ≤ j.val → j.val < start v+L₀ → v j ∈ forcingRows lab) ∧
    ∀ t, start v+L₀<t → t<kill v →
      recordedOffset T s (List.ofFn v) t = recordedOffset T s (List.ofFn v) (start v+L₀) ∧
      (run T s ((List.ofFn v).take t)).2.1 = (run T (0,s.2.1,∅) ((List.ofFn v).take t)).2.1}

theorem success_avoids_failure (T : Table (Cell d) I L) (s : State) (lab : I → L)
    (L₀ : ℕ) {m : ℕ} (start kill : (Fin m → Row) → ℕ) :
    successfulAttempt T s lab L₀ start kill ⊆
      {v | retryFailureTick (recordedAttempt T s lab L₀ v) (kill v) (start v) < kill v}ᶜ := by
  intro v hv
  have eq := retryObservedFailure_noFailure
    (fun (u : Fin m → Row) a => ∀ j : Fin m, a≤j.val → j.val<a+L₀ → u j ∈ forcingRows lab)
    (fun u t => recordedOffset T s (List.ofFn u) t)
    (fun u t => (run T s ((List.ofFn u).take t)).2.1 = (run T (0,s.2.1,∅) ((List.ofFn u).take t)).2.1)
    L₀ v (start v) (kill v) hv.1 hv.2
  exact not_lt_of_ge eq.ge

/-- Actual joint probability at an observed cut. Inputs are the one-attempt
synchronization/Green estimate and the per-centre ordinary test estimate. The
continuation window premise is retained inside the bounded event. -/
theorem recorded_atom_probability [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (i : I) (ν : Measure Row)
    [IsProbabilityMeasure ν] (x : Cell d) (B K J C P c α : ℝ) (L₀ : ℕ) (lab : I → L)
    (hK : 0 ≤ K) (hJ : 0≤J) (hStep : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ J)
    (hC : 0≤C) (hP : 2*(1000+(d:ℝ)) < P) (hc : 0<c) (hα : α ≤ 0.0005) :
    ∀ᶠ b : ℕ in atTop, ∀ (cap N : ℕ) (τ : (Fin N → Row) → ℕ), ProposalStoppingRule τ →
      ∀ (w₀ : Fin N → Row) (fit : τ w₀ + b^2 ≤ N),
      let p := (List.ofFn w₀).take (τ w₀)
      let s := recordedState T i p p.length
      let ready := jointUsable T i b B K p
      let fail := recordedAttempt T s lab L₀ (m := b^2)
      let kill := recordedKill T i x cap b p (m := b^2)
      let μ := iid ν (b^2)
      (∀ k < ⌈((b^2:ℕ):ℝ)^(0.003:ℝ)⌉₊, ∀ w : Fin (b^2) → Row,
        let a := fun v => retryStartTick (ready v) (fail v) (kill v) k
        let H := stoppedProposalHistory a ⁻¹' {stoppedProposalHistory a w}
        a w < kill w → μ H ≠ 0 → c*Real.exp (-(α*Real.log (b^2:ℕ))) ≤
          (ProbabilityTheory.cond μ H).real (successfulAttempt T s lab L₀ a kill)) →
      ∀ U : Finset (Cell d), (U.card:ℝ) ≤ C*(((b^2:ℕ):ℝ)+1)^d →
      (∀ v : Fin (b^2) → Row, ∀ t ≤ b^2, pos T s.2.1 (List.ofFn v) t ∈ U) →
      (∀ u ∈ U, μ.real (freshCentreBad T s.2.1 K (b^2) u) ≤ (freshB (b^2):ℝ)^(-P)) →
      let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
      let read := proposalSuffix (A := Row) (τ w₀) (b^2) fit
      (iid ν N).real (S ∩ (recordedStartFail T i x b cap τ ∩ read ⁻¹' contWindows T i x b cap B p)) ≤
        (b:ℝ)^(-200:ℝ) * (iid ν N).real S := by
  have sq : Tendsto (fun b : ℕ => b^2) atTop atTop := tendsto_pow_atTop (by decide)
  have rate := retryTrialRateFromLog c α 1 hc (by simpa using hα)
  filter_upwards [ORRW.RecordedScaleComparison.observed_retry_atom (ι := Cell d) ν d J C P hJ hC hP L₀,
    sq.eventually rate,sq.eventually (fresh_potential_log K hK), sq.eventually fresh_tiling_scale,
    sq.eventually (eventually_ge_atTop 1600), eventually_ge_atTop 2] with b atom rate far tile big hb
  intro cap N τ stop w₀ fit p s ready fail kill μ chance U card coverage perCentre S read
  let m := b^2
  let bad := freshCentreBad T s.2.1 K m
  let Good := contWindows T i x b cap B p
  let premise := Good ∩ (⋃ u ∈ U, bad u)ᶜ
  have fb : 0 < freshB (b^2) := by
    have g := freshB_ge big
    have g' : 0 < Real.sqrt ((b^2:ℕ):ℝ)/40 := by positivity
    exact_mod_cast lt_of_lt_of_le g' g
  have fh : 0 < freshh (freshB (b^2)) := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast fb) _)
  have hH : 0 < freshH m := by unfold freshH; apply Nat.ceil_pos.mpr; positivity
  apply atom N τ stop w₀ fit (fun v t => recordedOffset T s (List.ofFn v) t)
    ready fail kill (recordedKill_stop _ _ _ _ _ _ _) (recordedKill_le _ _ _ _ _ _) _
    (recordedAttempt_known _ _ _ _ _) premise _ _ _ _ _ U bad card perCentre
    (recordedStartFail T i x b cap τ) (read ⁻¹' Good)
  · intro w hw
    have herr := recordedStartFail_on_atom T i x b cap (by omega) τ w₀ fit ⟨hw.1,hw.2.1⟩
    by_cases ob : read w ∈ ⋃ u ∈ U, bad u
    · exact Or.inr ob
    · exact Or.inl ⟨⟨hw.2.2,ob⟩,herr⟩
  · intro t w v known
    simp only [ready,jointUsable,proposalReadPrefix_eq t w v known]
  · intro w
    simp [recordedOffset,pos,run]
  · intro w t ht
    exact recordedOffset_step _ _ _ hStep _ _ (ht.trans_le (recordedKill_le _ _ _ _ _ _ _))
  · intro w a t ha ne
    exact Or.inr ⟨ha,Or.inl ne⟩
  · apply usable_window_input kill _ _ premise _ hH
    · exact fun w hw => hw.1
    · intro w hw a ha
      apply recorded_fresh_windows _ _ b K w U fb fh tile far (coverage w) hw.2 a
      exact ha.trans (recordedKill_le _ _ _ _ _ _ _)
  · intro k hk w a H live mass
    let Q := ProbabilityTheory.cond μ H
    haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure mass
    apply rate Q _ _ (success_avoids_failure T s lab L₀ a kill)
    simpa using chance k hk w live mass

#print axioms recorded_atom_probability
end ORRW.Theorem11.Coupling
