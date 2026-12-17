import PolicyRetryAtGreenScale
import PolicyOffsetRetryReduction

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

universe u v
variable {d : ℕ} {I : Type u} {L : Type v} {F : Type*}
local notation "Row" => Rows I L

/-- A retry at the retained policy record, tested using only the rows consumed so far. -/
def policyJointReady (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (w : Fin m → Row) (t : ℕ) : Prop :=
  let q := (List.ofFn w).take t
  let x := policyAt P (p++q)
  Relaxed C (x.2++[x.1]) x.2.length ∧ ¬ cpConc C x.2 ∧ spliceReady T (policyAt P p).1.2.1 m K q

/-- Conditional trial premise of observed_retry_atom_general for this policy readiness rule.
The large-word threshold precedes the reinforcement parameter and the policy. -/
theorem policy_observed_retry_trial [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (J : ℝ) (hnJ : 0 ≤ J) (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ J)
    (h : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal → GreenBound T a ha Cg (m-1) →
    ∀ (i : I) (R N : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C) (p : List Row) (kill : (Fin m → Row) → ℕ),
    let s := (policyAt P p).1
    let ready := policyJointReady T i R N c C P p K (m := m)
    let fail := recordedAttempt T s G.label h (m := m)
    let μ := words (tickLaw I L a ha) m
    2 ≤ R → rScale d (R:ℝ)^2 ≤ m → ProposalStoppingRule kill → (∀ w, kill w ≤ m) →
    (∀ w t, t < kill w → (run T s ((List.ofFn w).take t)).1 ∈ Metric.ball c R) →
    ∀ (k : ℕ) (w : Fin m → Row),
    let start := fun z => retryStartTick (ready z) (fail z) (kill z) k
    let H := stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}
    start w < kill w → μ H ≠ 0 →
    (cond μ H) {z | retryFailureTick (fail z) (kill z) (start z) < kill z} ≤
      ENNReal.ofReal (1-(m:ℝ)^(-0.001:ℝ)) := by
  let f := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
  have fp : 0 < f := by
    dsimp [f]
    rw [ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_inv]
    simp only [ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    positivity
  obtain ⟨a₁,half,lt,trial⟩ := policy_retry_one_attempt hd G noLoop holdHalf J hnJ step h height
    Cv Kc K Cg 0.0005 hCv hKc hK hCg (by norm_num)
  refine ⟨a₁,half,lt,?_⟩
  filter_upwards [retryTrialRateFromLog.{max u v} f 0.0005 1 fp (by norm_num),
    eventually_ge_atTop 4] with m rate hm
  intro a ha hn Gr i R N c count lat C P p kill s ready fail μ hR fine ks kb stay k w start H live mass
  have known : ∀ t (w z : Fin m → Row), (∀ j : Fin m, j.val < t → w j=z j) → (ready w t ↔ ready z t) := by
    intro t w z past
    simp only [ready,policyJointReady,proposalReadPrefix_eq t w z past]
  have stop : ProposalStoppingRule start := (retryClockRules ready fail kill ks known
    (recordedAttempt_known T s G.label h m) k).1
  have now : ready w (start w) := by
    cases k with
    | zero => exact (firstRecordTick_spec _ _).2.2 live
    | succ j => exact ((firstRecordTick_spec _ _).2.2 live).2
  have low := trial a ha hn i R N m c count lat P p start kill w hR hm fine Gr stop
    (fun z => (retryStart_bounded _ _ _ k).trans (kb z)) kb live stay now.1 now.2.1 now.2.2 mass
  haveI : IsProbabilityMeasure (cond μ H) := cond_isProbabilityMeasure mass
  apply rate (cond μ H) _ _ (success_avoids_failure T s G.label h start kill)
  simpa only [mul_one] using low.2

end ORRW.Theorem11.Coupling
