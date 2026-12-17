import PeriodicGreenBrownianRealization

/-! # Selected proposal coins and the initial splice scales

The type queried at a tick is chosen from its observed prefix. On an iid proposal
word, the probability that all queried coins pass for m ticks is exactly a^m.
This gives the finite-scale splice input uniformly in the marks at the cut.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum

section Coins
variable {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
local notation "Row" => Rows I L

/-- A one-tick event restricted to any set of observed prefixes factors even
when the type whose coin is tested is chosen using that prefix. -/
theorem prefix_pass_mass (a : ℝ≥0∞) (ha : a ≤ 1) {n t : ℕ} (fit : t < n)
    (E : Set (Fin t → Row)) (select : (Fin t → Row) → I) :
    let ν := tickLaw I L a ha
    (words ν n) {w | proposalPrefix t fit.le w ∈ E ∧
      (w ⟨t,fit⟩ (select (proposalPrefix t fit.le w))).2 = true} =
      (words ν t) E * a := by
  intro ν
  let μ := (PMF.uniformOfFintype L).toMeasure
  let β := (PMF.bernoulli a ha).toMeasure
  have fixed (i : I) : (words ν 1) {w | (w 0 i).2 = true} = a := by
    have row : MeasurePreserving (Prod.snd : L × Bool → Bool) (μ.prod β) β :=
      ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    have mp := row.comp ((coordinateLaw (μ.prod β) i).comp (coordinateLaw ν (0 : Fin 1)))
    have eq := mp.measure_preimage (measurableSet_singleton true).nullMeasurableSet
    change (words ν 1) {w | (w 0 i).2 = true} = β {true} at eq
    rw [eq, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bernoulli_apply]
    rfl
  let B : Set ((Fin t → Row) × (Fin 1 → Row)) := {p | p.1 ∈ E ∧ (p.2 0 (select p.1)).2 = true}
  have mB : MeasurableSet B := (Set.to_countable _).measurableSet
  have split := proposalSplitLaw ν n t 1 (by omega)
  have part := split.measure_preimage mB.nullMeasurableSet
  change (words ν n) _ = ((words ν t).prod (words ν 1)) B at part
  calc
    _ = ((words ν t).prod (words ν 1)) B := part
    _ = ∫⁻ p, E.indicator (fun _ => a) p ∂(words ν t) := by
      rw [Measure.prod_apply mB]
      apply lintegral_congr
      intro p
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp]
        simpa [B,hp,Function.comp_def] using fixed (select p)
      · simp [B,hp]
    _ = _ := by rw [lintegral_indicator (Set.to_countable E).measurableSet]; simp [mul_comm]

end Coins

section Splices
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L
local notation "State" => Cell d × I × Marks (Cell d) I

/-- Only the coin of the type actually occupied by the fresh reference is queried. -/
def referencePasses (T : Table (Cell d) I L) (i : I) (m : ℕ) : Set (Fin m → Row) :=
  {w | ∀ j : Fin m, (w j (retryReference T i w j).2.1).2 = true}

private theorem referencePasses_succ (T : Table (Cell d) I L) (i : I) (m : ℕ) :
    referencePasses T i (m+1) =
      {w | proposalPrefix m (Nat.le_succ m) w ∈ referencePasses T i m ∧
        (w ⟨m,Nat.lt_succ_self m⟩
          (run T (0,i,∅) (List.ofFn (proposalPrefix m (Nat.le_succ m) w))).2.1).2 = true} := by
  ext w
  have short (j : Fin m) :
      retryReference T i (proposalPrefix m (Nat.le_succ m) w) j = retryReference T i w j := by
    simp [retryReference,prefixList,List.take_take,Nat.min_eq_left j.isLt.le]
  have last : run T (0,i,∅) (List.ofFn (proposalPrefix m (Nat.le_succ m) w)) =
      retryReference T i w m := by rw [prefixList]; rfl
  constructor
  · intro h
    refine ⟨fun j => ?_,?_⟩
    · rw [short]
      exact h (Fin.castSucc j)
    · rw [last]
      exact h (Fin.last m)
  · rintro ⟨h,endTick⟩ j
    by_cases lt : j.val < m
    · let k : Fin m := ⟨j.val,lt⟩
      have h' := h k
      rw [short] at h'
      exact h'
    · have hj : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
      rw [hj]
      rw [last] at endTick
      exact endTick

/-- Every displacement agrees, from an arbitrary marked state, on passing the
selected reference coins. This is simultaneous over times and initial marks. -/
theorem offset_zero_of_referencePasses (T : Table (Cell d) I L) (s : State)
    {m : ℕ} {w : Fin m → Row} (pass : w ∈ referencePasses T s.2.1 m)
    {t : ℕ} (ht : t ≤ m) : recordedOffset T s (List.ofFn w) t = 0 := by
  rcases s with ⟨x,i,H⟩
  have same := markedRestart_prefix T i H Set.univ (fun _ _ _ => ⟨trivial,trivial⟩)
    w (fun j _ => Or.inr (pass j)) t ht
  have tr := translatedRun T x (0,i,H) ((List.ofFn w).take t)
  simp only [translate,add_zero] at tr
  unfold recordedOffset
  rw [tr]
  simp [same, pos, retryReference]

variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- The probability that the selected reference coins all accept is exactly a^m. -/
theorem referencePasses_mass (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    (i : I) (m : ℕ) : (words (tickLaw I L a ha) m) (referencePasses T i m) = a^m := by
  induction m with
  | zero =>
    rw [show referencePasses T i 0 = univ from Set.eq_univ_of_forall (fun _ j => Fin.elim0 j)]
    simp
  | succ m ih =>
    rw [referencePasses_succ, prefix_pass_mass a ha (Nat.lt_succ_self m) (referencePasses T i m) (fun p => (run T (0,i,∅) (List.ofFn p)).2.1), ih, pow_succ]

/-- Uniform in the marked state: the suffix has a discrepancy with probability
at most 1-a^m, even when the tolerance is zero. -/
theorem suffix_discrepancy_mass (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    (s : State) (m : ℕ) :
    (words (tickLaw I L a ha) m)
      {w | ∃ t ≤ m, recordedOffset T s (List.ofFn w) t ≠ 0} ≤ 1-a^m := by
  let ν := tickLaw I L a ha
  calc
    _ ≤ (words ν m) (referencePasses T s.2.1 m)ᶜ := by
      apply measure_mono
      rintro w ⟨t,ht,ne⟩ pass
      exact ne (offset_zero_of_referencePasses T s pass ht)
    _ = _ := by
      rw [measure_compl (Set.to_countable _).measurableSet (measure_ne_top _ _), measure_univ,
        referencePasses_mass]

/-- First mismatch bound at a deterministic cut. Only the unread suffix
length enters, and the bound is independent of the number of vertex types. -/
theorem fullBad_mass_le (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    (s : I) (i j : ℕ) :
    (words (tickLaw I L a ha) (i+j)).real (FullBad T s i (i+j)) ≤ 1-a.toReal^j := by
  let ν := tickLaw I L a ha
  rw [← badCutLaw]
  have bound : ((words ν i).prod (words ν j)) (BadCut T s i j) ≤ 1-a^j := by
    rw [Measure.prod_apply (Set.to_countable _).measurableSet]
    calc
      _ ≤ ∫⁻ _, (1-a^j) ∂(words ν i) := by
        apply lintegral_mono
        intro p
        let z := run T (0,s,∅) (List.ofFn p)
        refine (measure_mono ?_).trans (suffix_discrepancy_mass T a ha z j)
        intro w hw
        by_contra no
        apply hw
        intro t ht
        have eq : recordedOffset T z (List.ofFn w) t = 0 := by
          by_contra ne
          exact no ⟨t,by simpa using ht,ne⟩
        change ‖recordedOffset T z (List.ofFn w) t‖ ≤ _
        rw [eq,norm_zero]
        positivity
      _ = _ := by simp
  have hpow : a^j ≤ 1 := pow_le_one₀ (zero_le _) ha
  simpa [measureReal_def, ν, ENNReal.toReal_sub_of_le hpow ENNReal.one_ne_top] using
    ENNReal.toReal_mono (show 1-a^j ≠ ⊤ from ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) bound

/-- The base input used by the controller induction at each finite cutoff. -/
theorem spliceStage_initial (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    {m N : ℕ} (hm : m ≤ N) (near : 1-a.toReal ≤ 1/(N:ℝ)^201) :
    SpliceStage T (tickLaw I L a ha) m := by
  intro s i hi two
  have h := fullBad_mass_le T a ha s i (m-i)
  rw [Nat.add_sub_of_le hi] at h
  have ar : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have bern := one_add_mul_sub_le_pow (a := a.toReal) (by linarith [ENNReal.toReal_nonneg (a := a)]) (m-i)
  have len : ((m-i : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m i
  apply h.trans
  apply le_trans _ (ORRW.ControllerInductionOrder.splice_mismatch (by omega : 1 ≤ m) hm near)
  nlinarith [mul_le_mul_of_nonneg_right len (sub_nonneg.mpr ar)]

theorem spliceStage_one (T : Table (Cell d) I L) (m : ℕ) :
    SpliceStage T (tickLaw I L 1 le_rfl) m := by
  apply spliceStage_initial T 1 le_rfl (N := m) le_rfl
  simp

end Splices

#print axioms prefix_pass_mass
#print axioms offset_zero_of_referencePasses
#print axioms referencePasses_mass
#print axioms suffix_discrepancy_mass
#print axioms fullBad_mass_le
#print axioms spliceStage_initial
#print axioms spliceStage_one

end ORRW.Theorem11.Coupling
