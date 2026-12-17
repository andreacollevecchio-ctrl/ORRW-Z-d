import JumpChoiceRows

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.JumpClock
open ORRW.Theorem11.GridCoupling.GenuineJump
open private ORRW.FreshLatticeSymmetry.NN.Terminal ORRW.FreshLatticeSymmetry.NN.cut_word
  ORRW.FreshLatticeSymmetry.NN.prefix_take from LatticeStoppedProposalLaw

variable {d : ℕ}
local notation "T" => latticeTable d
local notation "s₀" => start0 d
local instance : MeasurableSpace (JumpWord d) := ⊤
local instance : MeasurableSingletonClass (JumpWord d) := ⟨fun _ => trivial⟩

private noncomputable def decodeJump (k : ℕ) (w : JumpWord d) : Zd d :=
  (run T s₀ (w.take (sInf {t : ℕ | k ≤ jumpCount T s₀ (w.take t)}))).1

private theorem decode_at_prefix {k : ℕ} {p w : JumpWord d} (first : ORRW.FreshLatticeSymmetry.NN.Terminal k p)
    (pre : p <+: w) : decodeJump k w = (run T s₀ p).1 := by
  obtain ⟨v,rfl⟩ := pre
  let A := {t : ℕ | k ≤ jumpCount T s₀ ((p++v).take t)}
  have yes : p.length ∈ A := by simpa only [A,Set.mem_setOf_eq,List.take_left] using first.1
  have eq : sInf A = p.length := by
    apply le_antisymm (Nat.sInf_le yes)
    by_contra! small
    have hit := Nat.sInf_mem (show A.Nonempty from ⟨_,yes⟩)
    change k ≤ jumpCount T s₀ ((p++v).take (sInf A)) at hit
    rw [List.take_append_of_le_length small.le] at hit
    exact (not_le_of_gt (first.2 _ small)) hit
  change (run T s₀ ((p++v).take (sInf A))).1 = _
  rw [eq,List.take_left]

private theorem history_prefix {n : ℕ} (v : Fin n → JumpRow d) {k : ℕ} (hk : k ≤ n) :
    jumpRowHistory k (proposalPrefix k hk v) <+: jumpRowHistory n v := by
  induction n with
  | zero =>
    obtain rfl : k=0 := by omega
    exact ⟨[],rfl⟩
  | succ n ih =>
    by_cases h : k = n+1
    · subst k; exact ⟨[],by rw [List.append_nil]; rfl⟩
    · have q := ih (fun j : Fin n => v j.castSucc) (by omega : k ≤ n)
      apply List.IsPrefix.trans q
      exact ⟨_,rfl⟩

variable [NeZero d]

private theorem decode_actual (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (n : ℕ) :
    ∀ᵐ ω ∂law d a ha, ∀ t : Fin (n+1), decodeJump t.val (spent n ω) = Wpos d t.val ω := by
  filter_upwards [jump_times_finite a ha ap] with ω reach
  intro t
  have fit : t.val ≤ n := by omega
  have le : cut t.val ω ≤ cut n ω :=
    Nat.sInf_le (s := {s | t.val ≤ jcAt T s₀ ω s}) (fit.trans (genTime_spec (reach s₀ n)).1)
  have pre : spent t.val ω <+: spent n ω := by
    refine ⟨(spent n ω).drop (cut t.val ω),?_⟩
    change prefixRows ω (cut t.val ω) ++ _ = _
    rw [← ORRW.FreshLatticeSymmetry.NN.prefix_take ω le]
    exact List.take_append_drop ..
  exact (decode_at_prefix (ORRW.FreshLatticeSymmetry.NN.cut_word ω _ (reach s₀ _)) pre).trans (congrArg Prod.fst (state_of_spent _ _)).symm

private theorem hist_terminal (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (k : ℕ) :
    ∀ᵐ v ∂jumpRowsLaw d a ha k, ORRW.FreshLatticeSymmetry.NN.Terminal k (jumpRowHistory k v) := by
  have idl := jumpRowHistory_law (d := d) a ha ap k
  have actual : ∀ᵐ ω ∂law d a ha, ORRW.FreshLatticeSymmetry.NN.Terminal k (spent k ω) :=
    (jump_times_finite a ha ap).mono fun ω h => ORRW.FreshLatticeSymmetry.NN.cut_word ω k (h s₀ k)
  have eq := idl.measure_mem_eq (Set.to_countable {p : JumpWord d | ¬ORRW.FreshLatticeSymmetry.NN.Terminal k p}).measurableSet
  rw [ae_iff] at actual ⊢
  exact eq.trans actual

/-- Joint law of all the positions, including the initial position and
the endpoint. Each choice table uses a common row for every local marking. -/
theorem choice_trajectory_law (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (n : ℕ) :
    IdentDistrib
      (fun (w : Fin n → Choices d) (t : Fin (n+1)) => (jumpRun (0,∅) ((List.ofFn w).take t.val)).1)
      (fun (ω : Stream d) (t : Fin (n+1)) => Wpos d t.val ω)
      (iid (choiceLaw (d := d) a ha) n) (law d a ha) := by
  let F := fun (w : Fin n → Choices d) (t : Fin (n+1)) => (jumpRun (0,∅) ((List.ofFn w).take t.val)).1
  let obs := fun (v : Fin n → JumpRow d) (j : Fin n) => observe (v j)
  let read := fun (p : JumpWord d) (t : Fin (n+1)) => decodeJump t.val p
  have measF : Measurable F := measurable_of_countable _
  have obsLaw := choices_preserving (d := d) a ha n
  have idobs : IdentDistrib obs id (jumpRowsLaw d a ha n) (iid (choiceLaw a ha) n) :=
    ⟨obsLaw.measurable.aemeasurable,measurable_id.aemeasurable,by rw [obsLaw.map_eq,Measure.map_id]⟩
  have idread := (jumpRowHistory_law (d := d) a ha ap n).comp (measurable_of_countable read)
  have eq : F ∘ obs =ᵐ[jumpRowsLaw d a ha n] read ∘ jumpRowHistory n := by
    have each (t : Fin (n+1)) : ∀ᵐ v ∂jumpRowsLaw d a ha n,
        F (obs v) t = read (jumpRowHistory n v) t := by
      have ht : t.val ≤ n := by omega
      have mp := selectRows (rowLaw' (Dir d) a ha)
        (⟨Fin.castLE ht,Fin.castLE_injective _⟩ : Fin t.val ↪ Fin n)
      filter_upwards [mp.quasiMeasurePreserving.ae (hist_terminal a ha ap t.val),
        mp.quasiMeasurePreserving.ae (choice_position_ae a ha ap t.val)] with v tm pos
      have sub := history_prefix v ht
      have dec := decode_at_prefix tm sub
      change (jumpRun (0,∅) ((List.ofFn (obs v)).take t.val)).1 = decodeJump t.val (jumpRowHistory n v)
      rw [dec,←prefixList ht (obs v)]
      exact pos
    exact (ae_all_iff.mpr each).mono fun v h => funext h
  have actual := (decode_actual (d := d) a ha ap n).mono fun ω h => funext h
  exact ((idobs.comp measF).symm.trans (IdentDistrib.of_ae_eq ((idobs.comp measF).aemeasurable_fst) eq)).trans
    (idread.trans (IdentDistrib.of_ae_eq idread.aemeasurable_snd actual))

#print axioms choice_trajectory_law
end ORRW.FreshLatticeSymmetry.NN
