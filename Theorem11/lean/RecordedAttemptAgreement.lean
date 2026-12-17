import RecordedComparisonAtom
import RecordedAnnulusPadding
import MarkedRestart

/-!
# Recorded retry agreement
Joint agreement after the forcing block transfers to the recorded event at an observed start.
The padded comparison can use an agreement block of length q whenever m-1 ≤ h+q.
In particular, the Green estimate at horizon m-1 suffices for the conditional lower bound.
The required marked support and its potential budget are explicit inputs.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L
local notation "State" => Cell d × I × Marks (Cell d) I

/-! ## 1. The two blocks read at a start tick -/

/-- The forcing block: `h` rows read from tick `a`. -/
def forceBlock {A : Type*} {M : ℕ} (a h m : ℕ) (fit : a + (h+m) ≤ M) (w : Fin M → A) : Fin h → A :=
  proposalPrefix h (Nat.le_add_right h m) (proposalSuffix a (h+m) fit w)

/-- The block after the forcing block: `m` rows read from tick `a + h`. -/
def agreeBlock {A : Type*} {M : ℕ} (a h m : ℕ) (fit : a + (h+m) ≤ M) (w : Fin M → A) : Fin m → A :=
  proposalSuffix h m le_rfl (proposalSuffix a (h+m) fit w)

theorem ofFn_forceBlock {A : Type*} {M : ℕ} (a h m : ℕ) (fit : a + (h+m) ≤ M) (w : Fin M → A) :
    List.ofFn (forceBlock a h m fit w) = ((List.ofFn w).drop a).take h := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro j hj hj'
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rfl

theorem ofFn_agreeBlock {A : Type*} {M : ℕ} (a h m : ℕ) (fit : a + (h+m) ≤ M) (w : Fin M → A) :
    List.ofFn (agreeBlock a h m fit w) = ((List.ofFn w).drop (a+h)).take m := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro j hj hj'
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    exact congrArg w (Fin.ext (by simp [Nat.add_assoc]))

/-- The event of `retrySynchronizedAtStop`, written on the pair of blocks. -/
def BlockSuccess (T : Table (Cell d) I L) (root : I) (lab : I → L) (s₁ s₂ : State) (h m : ℕ)
    (z : (Fin h → Row) × (Fin m → Row)) : Prop :=
  z.1 ∈ Set.pi Set.univ (fun _ : Fin h => forcingRows lab) ∧
    (run T s₁ (List.ofFn z.1)).2.1 = root ∧ (run T s₂ (List.ofFn z.1)).2.1 = root ∧
    z.2 ∈ retryJointAgreement T root (run T s₁ (List.ofFn z.1)).2.2 (run T s₂ (List.ofFn z.1)).2.2 m

/-! ## 2. Identifying the marked and the fresh walk after the forcing block -/

theorem run_translate_state (T : Table (Cell d) I L) (g : Cell d) (i : I)
    (H : Marks (Cell d) I) (p : List Row) :
    run T (g,i,H) p = translate g (run T (0,i,H) p) := by
  have e : ((g,i,H) : State) = translate g (0,i,H) := by simp [translate]
  rw [e]
  exact translatedRun T g (0,i,H) p

theorem run_state_split (T : Table (Cell d) I L) (S : State) (p : List Row) :
    (run T S p).1 = S.1 + (run T (0,S.2.1,S.2.2) p).1 ∧
      (run T S p).2.1 = (run T (0,S.2.1,S.2.2) p).2.1 := by
  obtain ⟨g, i, H⟩ := S
  have e := run_translate_state T g i H p
  rw [e]
  exact ⟨rfl,rfl⟩

/-- Two walks at the same type, both following the same reference from the root, have the same
displacement since their common start and the same types. -/
theorem agree_from_state (T : Table (Cell d) I L) (S₁ S₂ : State) (root : I)
    (h₁ : S₁.2.1 = root) (h₂ : S₂.2.1 = root) (p : List Row) (z : State)
    (g₁ : ((run T (0,root,S₁.2.2) p).1, (run T (0,root,S₁.2.2) p).2.1) = (z.1, z.2.1))
    (g₂ : ((run T (0,root,S₂.2.2) p).1, (run T (0,root,S₂.2.2) p).2.1) = (z.1, z.2.1)) :
    (run T S₁ p).1 - S₁.1 = (run T S₂ p).1 - S₂.1 ∧ (run T S₁ p).2.1 = (run T S₂ p).2.1 := by
  obtain ⟨a₁, b₁⟩ := run_state_split T S₁ p
  obtain ⟨a₂, b₂⟩ := run_state_split T S₂ p
  rw [h₁] at a₁ b₁
  rw [h₂] at a₂ b₂
  have x₁ : (run T (0,root,S₁.2.2) p).1 = z.1 := (Prod.mk.inj g₁).1
  have y₁ : (run T (0,root,S₁.2.2) p).2.1 = z.2.1 := congrArg Prod.snd g₁
  have x₂ : (run T (0,root,S₂.2.2) p).1 = z.1 := (Prod.mk.inj g₂).1
  have y₂ : (run T (0,root,S₂.2.2) p).2.1 = z.2.1 := congrArg Prod.snd g₂
  refine ⟨?_, ?_⟩
  · rw [a₁, a₂, x₁, x₂]
    abel
  · rw [b₁, b₂, y₁, y₂]

theorem offset_eq_of_sub {G : Type*} [AddCommGroup G] (x y s x₀ y₀ : G) (h : x - x₀ = y - y₀) :
    x - s - y = x₀ - s - y₀ := by
  calc x - s - y = (x - x₀) + x₀ - s - y := by abel
    _ = (y - y₀) + x₀ - s - y := by rw [h]
    _ = x₀ - s - y₀ := by abel

/-- **The deterministic core.**  After a forcing block that brings both walks to the root type, joint
agreement with the common reference keeps the recorded offset constant and the types equal on the
whole agreement window. -/
theorem block_agreement (T : Table (Cell d) I L) (s : State) (root : I) {M : ℕ}
    (a h m : ℕ) (fit : a + (h+m) ≤ M) (w : Fin M → Row)
    (r₁ : (run T (run T s ((List.ofFn w).take a)) (List.ofFn (forceBlock a h m fit w))).2.1 = root)
    (r₂ : (run T (run T (0,s.2.1,∅) ((List.ofFn w).take a))
      (List.ofFn (forceBlock a h m fit w))).2.1 = root)
    (ag : agreeBlock a h m fit w ∈ retryJointAgreement T root
      (run T (run T s ((List.ofFn w).take a)) (List.ofFn (forceBlock a h m fit w))).2.2
      (run T (run T (0,s.2.1,∅) ((List.ofFn w).take a))
        (List.ofFn (forceBlock a h m fit w))).2.2 m)
    (t : ℕ) (ht₁ : a + h ≤ t) (ht₂ : t ≤ a + h + m) :
    recordedOffset T s (List.ofFn w) t = recordedOffset T s (List.ofFn w) (a+h) ∧
    (run T s ((List.ofFn w).take t)).2.1 = (run T (0,s.2.1,∅) ((List.ofFn w).take t)).2.1 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht₁
  have hu : u ≤ m := Nat.le_of_add_le_add_left ht₂
  have e1 : (List.ofFn w).take (a+h) =
      (List.ofFn w).take a ++ List.ofFn (forceBlock a h m fit w) := by
    rw [List.take_add (i := a) (j := h), ofFn_forceBlock]
  have e2 : (List.ofFn w).take (a+h+u) =
      (List.ofFn w).take (a+h) ++ (List.ofFn (agreeBlock a h m fit w)).take u := by
    rw [List.take_add (i := a+h) (j := u), ofFn_agreeBlock, List.take_take, min_eq_left hu]
  have R1 : run T s ((List.ofFn w).take (a+h)) =
      run T (run T s ((List.ofFn w).take a)) (List.ofFn (forceBlock a h m fit w)) := by
    rw [e1, ORRW.InnerHitContinuation.run_append]
  have F1 : run T (0,s.2.1,∅) ((List.ofFn w).take (a+h)) =
      run T (run T (0,s.2.1,∅) ((List.ofFn w).take a)) (List.ofFn (forceBlock a h m fit w)) := by
    rw [e1, ORRW.InnerHitContinuation.run_append]
  have Rt : run T s ((List.ofFn w).take (a+h+u)) =
      run T (run T (run T s ((List.ofFn w).take a)) (List.ofFn (forceBlock a h m fit w)))
        ((List.ofFn (agreeBlock a h m fit w)).take u) := by
    rw [e2, ORRW.InnerHitContinuation.run_append, R1]
  have Ft : run T (0,s.2.1,∅) ((List.ofFn w).take (a+h+u)) =
      run T (run T (run T (0,s.2.1,∅) ((List.ofFn w).take a)) (List.ofFn (forceBlock a h m fit w)))
        ((List.ofFn (agreeBlock a h m fit w)).take u) := by
    rw [e2, ORRW.InnerHitContinuation.run_append, F1]
  simp only [retryJointAgreement, Set.mem_setOf_eq] at ag
  obtain ⟨g₁, g₂⟩ := ag u hu
  have key := agree_from_state T _ _ root r₁ r₂
    ((List.ofFn (agreeBlock a h m fit w)).take u) _ g₁ g₂
  simp only [recordedOffset, pos]
  rw [Rt, Ft, R1, F1]
  exact ⟨offset_eq_of_sub _ _ _ _ _ key.1, key.2⟩

/-! ## 3. The inclusion into `successfulAttempt` -/

theorem recordedOffset_prefix (T : Table (Cell d) I L) (s : State) {m M : ℕ} (hm : m ≤ M)
    (v : Fin M → Row) {t : ℕ} (ht : t ≤ m) :
    recordedOffset T s (List.ofFn (proposalPrefix m hm v)) t = recordedOffset T s (List.ofFn v) t := by
  simp only [recordedOffset, pos, prefixList, List.take_take, min_eq_left ht]

/-- **Event inclusion.**  On the padded word `v`, success of the synchronization blocks read at the
start tick `a` of the retry word `proposalPrefix m hm v` puts that retry word in
`successfulAttempt`.  Killing (`kill ≤ m`) inside the forcing block makes the agreement clause
vacuous, and a forcing window running past the retry word only constrains rows `j < m`. -/
theorem successful_of_blocks_length (T : Table (Cell d) I L) (s : State) (root : I) (lab : I → L)
    {m h M q : ℕ} (cover : m-1 ≤ h+q) (hm : m ≤ M) (start kill : (Fin m → Row) → ℕ) (hkill : ∀ v, kill v ≤ m)
    (v : Fin M → Row) (a : ℕ) (hav : start (proposalPrefix m hm v) = a) (fit : a + (h+q) ≤ M)
    (s₁ s₂ : State) (hs₁ : s₁ = run T s ((List.ofFn v).take a))
    (hs₂ : s₂ = run T (0,s.2.1,∅) ((List.ofFn v).take a))
    (ok : BlockSuccess T root lab s₁ s₂ h q (forceBlock a h q fit v, agreeBlock a h q fit v)) :
    proposalPrefix m hm v ∈ successfulAttempt T s lab h start kill := by
  subst hs₁ hs₂
  simp only [BlockSuccess] at ok
  obtain ⟨hB, r₁, r₂, ag⟩ := ok
  simp only [successfulAttempt, Set.mem_setOf_eq]
  refine ⟨fun j hj₁ hj₂ => ?_, fun t ht₁ ht₂ => ?_⟩
  · rw [hav] at hj₁ hj₂
    have hlt : j.val - a < h := by omega
    have mem := (Set.mem_pi.mp hB) ⟨j.val - a, hlt⟩ (Set.mem_univ _)
    have eq : forceBlock a h q fit v ⟨j.val - a, hlt⟩ = proposalPrefix m hm v j :=
      congrArg v (Fin.ext (show a + (j.val - a) = j.val by omega))
    rw [← eq]
    exact mem
  · rw [hav] at ht₁ ⊢
    have hle : t ≤ m := le_of_lt (lt_of_lt_of_le ht₂ (hkill _))
    have hah : a + h ≤ m := by omega
    rw [recordedOffset_prefix T s hm v hle, recordedOffset_prefix T s hm v hah,
      prefixList, List.take_take, min_eq_left hle]
    have live := ht₂.trans_le (hkill _)
    exact block_agreement T s root a h q fit v r₁ r₂ ag t (by omega) (by omega)

theorem successful_of_blocks (T : Table (Cell d) I L) (s : State) (root : I) (lab : I → L)
    {m h M : ℕ} (hm : m ≤ M) (start kill : (Fin m → Row) → ℕ) (hkill : ∀ v, kill v ≤ m)
    (v : Fin M → Row) (a : ℕ) (hav : start (proposalPrefix m hm v) = a) (fit : a + (h+m) ≤ M)
    (s₁ s₂ : State) (hs₁ : s₁ = run T s ((List.ofFn v).take a))
    (hs₂ : s₂ = run T (0,s.2.1,∅) ((List.ofFn v).take a))
    (ok : BlockSuccess T root lab s₁ s₂ h m (forceBlock a h m fit v, agreeBlock a h m fit v)) :
    proposalPrefix m hm v ∈ successfulAttempt T s lab h start kill :=
  successful_of_blocks_length T s root lab (by omega) hm start kill hkill v a hav fit s₁ s₂ hs₁ hs₂ ok

/-! ## 4. Padding and the conditional bound -/

theorem exists_pad [Nonempty L] {m M : ℕ} (hm : m ≤ M) (w : Fin m → Row) :
    ∃ w₀ : Fin M → Row, proposalPrefix m hm w₀ = w := by
  let ρ : Row := fun _ => (Classical.arbitrary L, true)
  refine ⟨fun j => if hj : j.val < m then w ⟨j.val, hj⟩ else ρ, ?_⟩
  funext j
  simp [proposalPrefix]

theorem cond_preimage_prefix [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (ν : Measure Row) [IsProbabilityMeasure ν] {m M : ℕ}
    (hm : m ≤ M) (H F : Set (Fin m → Row)) :
    (ProbabilityTheory.cond (words ν M) (proposalPrefix m hm ⁻¹' H)) (proposalPrefix m hm ⁻¹' F) =
      (ProbabilityTheory.cond (words ν m) H) F := by
  have mp : MeasurePreserving (proposalPrefix (A := Row) m hm) (words ν M) (words ν m) :=
    selectRows ν ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  have mH : MeasurableSet H := (Set.to_countable H).measurableSet
  have mH' : MeasurableSet (proposalPrefix (A := Row) m hm ⁻¹' H) :=
    (Set.to_countable _).measurableSet
  rw [ProbabilityTheory.cond_apply mH', ProbabilityTheory.cond_apply mH, ← Set.preimage_inter,
    mp.measure_preimage (Set.to_countable H).measurableSet.nullMeasurableSet,
    mp.measure_preimage (Set.to_countable (H ∩ F)).measurableSet.nullMeasurableSet]

theorem cond_real_le_of_subset {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Countable Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (P E F : Set Ω)
    (sub : ∀ v ∈ P, v ∈ E → v ∈ F) (_mass : μ P ≠ 0) :
    (ProbabilityTheory.cond μ P).real E ≤ (ProbabilityTheory.cond μ P).real F := by
  have mP : MeasurableSet P := (Set.to_countable P).measurableSet
  have key : (ProbabilityTheory.cond μ P) E ≤ (ProbabilityTheory.cond μ P) F := by
    rw [ProbabilityTheory.cond_apply mP, ProbabilityTheory.cond_apply mP]
    have incl : P ∩ E ⊆ P ∩ F := fun v hv => ⟨hv.1, sub v hv.1 hv.2⟩
    exact mul_le_mul_left' (measure_mono incl) _
  exact ENNReal.toReal_mono (measure_ne_top _ _) key

set_option maxHeartbeats 1000000 in
/-- **Conditional lower bound for one forcing-and-agreement attempt** at an observed start history.

`start` is the retry start tick on the `m`-word (a stopping rule with `start ≤ m`), `kill ≤ m` the
cap/exit clock.  The first clause of `RecordedLocalInputs` specializes this statement with `L₀ = h`,
`lab = G.label`, `start = retryStartTick (ready ·) (fail ·) (kill ·) k` and `H` the atom of the
observed history up to `start`.  The inputs `green` and `support` are those of
`retrySynchronizedAtStop`. -/
theorem attempt_conditional_length {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i)) (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (s : State) (h m M q : ℕ) (cover : m-1 ≤ h+q) (hM : m + (h+q) ≤ M) (height : ∀ i, G.parent^[h] i = G.root)
    (start kill : (Fin m → Row) → ℕ) (stop : ProposalStoppingRule start)
    (hstart : ∀ v, start v ≤ m) (hkill : ∀ v, kill v ≤ m) (w : Fin m → Row)
    (A : (Fin h → Row) → Finset (Cell d)) (C V : ℝ) (C0 : 0 ≤ C)
    (green : ∀ x, proposalGreenSum T G.root x q q a ha ≤ C/(1+‖x‖)^2)
    (support : ∀ z, z ∈ Set.pi Set.univ (fun _ : Fin h => forcingRows G.label) →
      MarkSupport (A z : Set (Cell d))
        (run T (run T s ((List.ofFn w).take (start w))) (List.ofFn z)).2.2 ∧
      MarkSupport (A z : Set (Cell d))
        (run T (run T (0,s.2.1,∅) ((List.ofFn w).take (start w))) (List.ofFn z)).2.2 ∧
      retryPotential (A z) ≤ V)
    (mass : (words (tickLaw I L a ha) m)
      (stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}) ≠ 0) :
    let c := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    0 < c ∧ c * Real.exp (-(2*(1-a.toReal)*C*V)) ≤
      (ProbabilityTheory.cond (words (tickLaw I L a ha) m)
        (stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w})).real
        (successfulAttempt T s G.label h start kill) := by
  intro c
  obtain ⟨H, hH⟩ : ∃ H : Set (Fin m → Row),
      H = stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w} := ⟨_, rfl⟩
  rw [← hH] at mass ⊢
  have hm : m ≤ M := by omega
  obtain ⟨w₀, hw₀⟩ := exists_pad hm w
  have hist (v : Fin M → Row) :
      stoppedProposalHistory (start ∘ proposalPrefix m hm) v =
        stoppedProposalHistory start (proposalPrefix m hm v) := by
    change (start (proposalPrefix m hm v), (List.ofFn v).take (start (proposalPrefix m hm v))) =
      (start (proposalPrefix m hm v),
        (List.ofFn (proposalPrefix m hm v)).take (start (proposalPrefix m hm v)))
    rw [prefixList, List.take_take, min_eq_left (hstart _)]
  have pastEq : stoppedProposalHistory (start ∘ proposalPrefix m hm) ⁻¹'
      {stoppedProposalHistory (start ∘ proposalPrefix m hm) w₀} = proposalPrefix m hm ⁻¹' H := by
    rw [hH]
    ext v
    change stoppedProposalHistory (start ∘ proposalPrefix m hm) v =
        stoppedProposalHistory (start ∘ proposalPrefix m hm) w₀ ↔
      stoppedProposalHistory start (proposalPrefix m hm v) = stoppedProposalHistory start w
    rw [hist, hist, hw₀]
  have mp : MeasurePreserving (proposalPrefix (A := Row) m hm)
      (words (tickLaw I L a ha) M) (words (tickLaw I L a ha) m) :=
    selectRows (tickLaw I L a ha) ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  have mH : MeasurableSet H := (Set.to_countable H).measurableSet
  have mass' : (words (tickLaw I L a ha) M)
      (stoppedProposalHistory (start ∘ proposalPrefix m hm) ⁻¹'
        {stoppedProposalHistory (start ∘ proposalPrefix m hm) w₀}) ≠ 0 := by
    rw [pastEq, mp.measure_preimage mH.nullMeasurableSet]
    exact mass
  have ha₀ : (start ∘ proposalPrefix m hm) w₀ = start w := by
    change start (proposalPrefix m hm w₀) = start w
    rw [hw₀]
  have fit : (start ∘ proposalPrefix m hm) w₀ + (h+q) ≤ M := by
    rw [ha₀]
    have := hstart w
    omega
  obtain ⟨hc, low⟩ := retrySynchronizedAtStop G noLoop a ha weak holdHalf
    (run T s ((List.ofFn w).take (start w)))
    (run T (0,s.2.1,∅) ((List.ofFn w).take (start w)))
    h q M height A C V C0 green support (start ∘ proposalPrefix m hm)
    (stop_prefix stop hm) w₀ fit mass'
  refine ⟨hc, low.trans ?_⟩
  have eqq : (ProbabilityTheory.cond (words (tickLaw I L a ha) M)
      (stoppedProposalHistory (start ∘ proposalPrefix m hm) ⁻¹'
        {stoppedProposalHistory (start ∘ proposalPrefix m hm) w₀})).real
      (proposalPrefix m hm ⁻¹' successfulAttempt T s G.label h start kill) =
      (ProbabilityTheory.cond (words (tickLaw I L a ha) m) H).real
        (successfulAttempt T s G.label h start kill) := by
    rw [pastEq]
    unfold Measure.real
    rw [cond_preimage_prefix (tickLaw I L a ha) hm H]
  refine (cond_real_le_of_subset (words (tickLaw I L a ha) M) _ _
    (proposalPrefix m hm ⁻¹' successfulAttempt T s G.label h start kill) ?_ mass').trans eqq.le
  intro v hv hE
  rw [pastEq] at hv
  have hvH : stoppedProposalHistory start (proposalPrefix m hm v) =
      stoppedProposalHistory start w := by
    rw [hH] at hv
    exact hv
  have ha_eq : start (proposalPrefix m hm v) = start w := congrArg Prod.fst hvH
  have hsnd : (List.ofFn (proposalPrefix m hm v)).take (start (proposalPrefix m hm v)) =
      (List.ofFn w).take (start w) := congrArg Prod.snd hvH
  rw [ha_eq, prefixList, List.take_take, min_eq_left (hstart w)] at hsnd
  exact successful_of_blocks_length T s G.root G.label cover hm start kill hkill v
    ((start ∘ proposalPrefix m hm) w₀) (ha_eq.trans ha₀.symm) fit
    (run T s ((List.ofFn w).take (start w)))
    (run T (0,s.2.1,∅) ((List.ofFn w).take (start w)))
    (by rw [ha₀, hsnd]) (by rw [ha₀, hsnd]) hE

theorem attempt_conditional_lower_bound {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i)) (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (s : State) (h m M : ℕ) (hM : m + (h+m) ≤ M) (height : ∀ i, G.parent^[h] i = G.root)
    (start kill : (Fin m → Row) → ℕ) (stop : ProposalStoppingRule start)
    (hstart : ∀ v, start v ≤ m) (hkill : ∀ v, kill v ≤ m) (w : Fin m → Row)
    (A : (Fin h → Row) → Finset (Cell d)) (C V : ℝ) (C0 : 0 ≤ C)
    (green : ∀ x, proposalGreenSum T G.root x m m a ha ≤ C/(1+‖x‖)^2)
    (support : ∀ z, z ∈ Set.pi Set.univ (fun _ : Fin h => forcingRows G.label) →
      MarkSupport (A z : Set (Cell d))
        (run T (run T s ((List.ofFn w).take (start w))) (List.ofFn z)).2.2 ∧
      MarkSupport (A z : Set (Cell d))
        (run T (run T (0,s.2.1,∅) ((List.ofFn w).take (start w))) (List.ofFn z)).2.2 ∧
      retryPotential (A z) ≤ V)
    (mass : (words (tickLaw I L a ha) m)
      (stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}) ≠ 0) :
    let c := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    0 < c ∧ c * Real.exp (-(2*(1-a.toReal)*C*V)) ≤
      (ProbabilityTheory.cond (words (tickLaw I L a ha) m)
        (stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w})).real
        (successfulAttempt T s G.label h start kill) :=
  attempt_conditional_length G noLoop a ha weak holdHalf s h m M m (by omega) hM height
    start kill stop hstart hkill w A C V C0 green support mass

/-- The first clause of `RecordedLocalInputs`, from the potential bound `2(1-a) C V ≤ α log m`. -/
theorem attempt_clause_of_synchronization {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i)) (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (s : State) (h m M : ℕ) (hM : m + (h+m) ≤ M) (height : ∀ i, G.parent^[h] i = G.root)
    (start kill : (Fin m → Row) → ℕ) (stop : ProposalStoppingRule start)
    (hstart : ∀ v, start v ≤ m) (hkill : ∀ v, kill v ≤ m) (w : Fin m → Row)
    (A : (Fin h → Row) → Finset (Cell d)) (C V α : ℝ) (C0 : 0 ≤ C)
    (green : ∀ x, proposalGreenSum T G.root x m m a ha ≤ C/(1+‖x‖)^2)
    (support : ∀ z, z ∈ Set.pi Set.univ (fun _ : Fin h => forcingRows G.label) →
      MarkSupport (A z : Set (Cell d))
        (run T (run T s ((List.ofFn w).take (start w))) (List.ofFn z)).2.2 ∧
      MarkSupport (A z : Set (Cell d))
        (run T (run T (0,s.2.1,∅) ((List.ofFn w).take (start w))) (List.ofFn z)).2.2 ∧
      retryPotential (A z) ≤ V)
    (budget : 2*(1-a.toReal)*C*V ≤ α * Real.log (m:ℝ))
    (mass : (words (tickLaw I L a ha) m)
      (stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}) ≠ 0) :
    let c := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    0 < c ∧ c * Real.exp (-(α * Real.log (m:ℝ))) ≤
      (ProbabilityTheory.cond (words (tickLaw I L a ha) m)
        (stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w})).real
        (successfulAttempt T s G.label h start kill) := by
  intro c
  obtain ⟨hc, low⟩ := attempt_conditional_lower_bound G noLoop a ha weak holdHalf s h m M hM height
    start kill stop hstart hkill w A C V C0 green support mass
  refine ⟨hc, le_trans ?_ low⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg budget)) hc.le

/-! ## 5. The Green input and the support potential -/

/-- The Green sum does not depend on the word supply once the tick horizon fits. -/
theorem greenSum_prefix [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (i : I) (x : Cell d) {n M M' : ℕ}
    (hn : n ≤ M) (hM : M ≤ M') (a : ℝ≥0∞) (ha : a ≤ 1) :
    proposalGreenSum T i x n M' a ha = proposalGreenSum T i x n M a ha := by
  unfold proposalGreenSum
  apply Finset.sum_congr rfl
  intro t ht
  have tn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have mp : MeasurePreserving (proposalPrefix (A := Row) M hM)
      (words (tickLaw I L a ha) M') (words (tickLaw I L a ha) M) :=
    selectRows (tickLaw I L a ha) ⟨Fin.castLE hM, Fin.castLE_injective hM⟩
  have e : {w : Fin M' → Row | pos T i (List.ofFn w) t = x} =
      proposalPrefix M hM ⁻¹' {w : Fin M → Row | pos T i (List.ofFn w) t = x} := by
    ext w
    change pos T i (List.ofFn w) t = x ↔ pos T i (List.ofFn (proposalPrefix M hM w)) t = x
    simp only [pos, prefixList, List.take_take, min_eq_left (tn.trans hn)]
  unfold Measure.real
  rw [e, mp.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]

/-- The `green` input of `attempt_conditional_lower_bound` from the Green bound at horizon `m`
(word supply `m+1`).  The shorter-block version below uses horizon `m-1`. -/
theorem green_of_greenBound [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1) (K : ℝ)
    (m : ℕ) (Gr : GreenBound T a ha K m) (i : I) (x : Cell d) :
    proposalGreenSum T i x m m a ha ≤ K/(1+‖x‖)^2 := by
  rw [← greenSum_prefix T i x (le_refl m) (Nat.le_succ m) a ha]
  exact Gr i x (m+1) le_rfl

/-- A live agreement is only tested through tick m-1, so the shorter Green horizon suffices. -/
theorem attempt_clause_of_previous_green {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i)) (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (s : State) (h m M : ℕ) (hM : m + (h+m) ≤ M) (height : ∀ i, G.parent^[h] i = G.root)
    (start kill : (Fin m → Row) → ℕ) (stop : ProposalStoppingRule start)
    (hstart : ∀ v, start v ≤ m) (hkill : ∀ v, kill v ≤ m) (w : Fin m → Row)
    (A : (Fin h → Row) → Finset (Cell d)) (C V α : ℝ) (C0 : 0 ≤ C)
    (Gr : GreenBound T a ha C (m-1))
    (support : ∀ z, z ∈ Set.pi Set.univ (fun _ : Fin h => forcingRows G.label) →
      MarkSupport (A z : Set (Cell d))
        (run T (run T s ((List.ofFn w).take (start w))) (List.ofFn z)).2.2 ∧
      MarkSupport (A z : Set (Cell d))
        (run T (run T (0,s.2.1,∅) ((List.ofFn w).take (start w))) (List.ofFn z)).2.2 ∧
      retryPotential (A z) ≤ V)
    (budget : 2*(1-a.toReal)*C*V ≤ α * Real.log (m:ℝ))
    (mass : (words (tickLaw I L a ha) m)
      (stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}) ≠ 0) :
    let c := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    0 < c ∧ c * Real.exp (-(α * Real.log (m:ℝ))) ≤
      (ProbabilityTheory.cond (words (tickLaw I L a ha) m)
        (stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w})).real
        (successfulAttempt T s G.label h start kill) := by
  intro c
  obtain ⟨hc, low⟩ := attempt_conditional_length G noLoop a ha weak holdHalf s h m M (m-1) (by omega) (by omega) height
    start kill stop hstart hkill w A C V C0 (green_of_greenBound T a ha C (m-1) Gr G.root) support mass
  refine ⟨hc, le_trans ?_ low⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg budget)) hc.le

theorem retryPotential_eq_potentialAt (A : Finset (Cell d)) :
    retryPotential A = potentialAt A 0 := by
  simp [retryPotential, potentialAt]

/-- What readiness controls.  The near part around the current cell `x` is bounded by the
potential of the trace restricted to the ball of radius `R` around the cut `c` when the ball
of radius `r` around `x` lies inside it, i.e. `‖x - c‖ + r ≤ R`.  The far part costs `card/r²`. -/
theorem potential_split_ready {E : Type*} [NormedAddCommGroup E] (tr : Finset E) (x c : E)
    {R r : ℝ} (hr : 0 < r) (inside : ‖x - c‖ + r ≤ R) :
    potentialAt tr x ≤ potentialAt (tr.filter (fun y => ‖y - c‖ ≤ R)) x + (tr.card : ℝ) / r ^ 2 := by
  have far := potential_far_part tr x hr
  have sub : tr.filter (fun y => ‖y - x‖ ≤ r) ⊆ tr.filter (fun y => ‖y - c‖ ≤ R) := by
    intro y hy
    obtain ⟨hyt, hyr⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hyt, ?_⟩
    calc ‖y - c‖ = ‖(y - x) + (x - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - x‖ + ‖x - c‖ := norm_add_le _ _
      _ ≤ R := by linarith
  have mono : potentialAt (tr.filter (fun y => ‖y - x‖ ≤ r)) x ≤
      potentialAt (tr.filter (fun y => ‖y - c‖ ≤ R)) x := by
    unfold potentialAt
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  linarith

#print axioms attempt_clause_of_previous_green
#print axioms block_agreement
#print axioms successful_of_blocks
#print axioms attempt_conditional_lower_bound
#print axioms attempt_clause_of_synchronization
#print axioms green_of_greenBound
#print axioms potential_split_ready
end ORRW.Theorem11.Coupling
