import PeriodicGreenCoordinates
import PeriodicProposalRealization

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock
variable {d : ℕ} {I L : Type*}

noncomputable def streamVertex (T : Table (Cell d) I L) (i : I) (ω : ℕ → Rows I L) (t : ℕ) :=
  vertex (run T (0,i,∅) (List.ofFn fun k : Fin t => ω k))

section Green
variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
variable (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1) (K : ℝ)

local notation "streamLaw" => Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha)

/-- The finite-horizon Green estimate controls the whole series of visit probabilities
on the infinite product, with its original constant. -/
theorem streamGreen_of_finite_bounds (green : ∀ n, GreenBound T a ha K n) (i : I) (x : Cell d) :
    (∑' t : ℕ, streamLaw {ω | (streamVertex T i ω t).1 = x}) ≤ ENNReal.ofReal (K/(1+‖x‖)^2) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  cases N with
  | zero => simp
  | succ n =>
    let M := n+1
    let ν := tickLaw I L a ha
    let rows := fun (ω : ℕ → Rows I L) (k : Fin M) => ω k
    have law : (streamLaw).map rows = words ν M := coordinate_law ν M
    have mr : Measurable rows := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have atTime (t : ℕ) (ht : t < M) :
        streamLaw {ω | (streamVertex T i ω t).1 = x} =
        words ν M {w | pos T i (List.ofFn w) t = x} := by
      rw [← law,Measure.map_apply mr (Set.to_countable _).measurableSet]
      congr 1
      ext ω
      change (run T (0,i,∅) (List.ofFn fun k : Fin t => ω k)).1 = x ↔
        (run T (0,i,∅) ((List.ofFn (rows ω)).take t)).1 = x
      have eq : ((List.ofFn (rows ω)).take t) = List.ofFn (fun k : Fin t => ω k) :=
        (prefixList ht.le (rows ω)).symm
      rw [eq]
    have bound := ENNReal.ofReal_le_ofReal (green n i x M le_rfl)
    unfold proposalGreenSum at bound
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at bound
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t ht => ?_)) bound
    exact (atTime t (Finset.mem_range.mp ht)).trans (ofReal_measureReal (measure_ne_top _ _)).symm

/-- Simultaneous transience on the proposal clock for all cells, including when the ambient
cell space is uncountable. Only countably many finite words can ever be visited. -/
theorem stream_finite_cell_visits (green : ∀ n, GreenBound T a ha K n) (i : I) :
    ∀ᵐ ω ∂streamLaw, ∀ x : Cell d, {t | (streamVertex T i ω t).1=x}.Finite := by
  have atCell (x : Cell d) : ∀ᵐ ω ∂streamLaw, {t | (streamVertex T i ω t).1=x}.Finite :=
    ae_finite_setOf_mem (μ := streamLaw) (s := fun t => {ω | (streamVertex T i ω t).1=x})
      ((streamGreen_of_finite_bounds T a ha K green i x).trans_lt ENNReal.ofReal_lt_top).ne
  have wordsOK : ∀ᵐ ω ∂streamLaw, ∀ p : List (Rows I L),
      {t | (streamVertex T i ω t).1=(run T (0,i,∅) p).1}.Finite :=
    ae_all_iff.mpr (fun p => atCell _)
  filter_upwards [wordsOK] with ω ok
  intro x
  by_cases visit : ∃ t, (streamVertex T i ω t).1 = x
  · obtain ⟨t,rfl⟩ := visit
    exact ok (List.ofFn fun k : Fin t => ω k)
  · exact Set.finite_empty.subset fun _ h => False.elim (visit ⟨_,h⟩)
end Green

/-- Finite visits to every cell force arbitrarily many genuine jumps. This argument
also counts changes of type at a fixed cell, using the same counter as the clock limit. -/
theorem countAt_unbounded_of_finite_visits (T : Table (Cell d) I L) (i : I) (ω : ℕ → Rows I L)
    (fin : ∀ x : Cell d, {t | (streamVertex T i ω t).1=x}.Finite) (m : ℕ) :
    ∃ n : ℕ, (m:ℝ) ≤ countAt T i (fun t w => w t) n ω := by
  classical
  let C := fun n => countAt T i (fun t w => w t) n ω
  let Y := streamVertex T i ω
  have mono : Monotone C := monotone_nat_of_le_succ fun n => countAt_mono T i _ n ω
  have changeCount (n : ℕ) : C (n+1) = C n + (jump (Y n) (Y (n+1)) : ℝ) := by
    rw [show C (n+1) = _ from countAt_succ T i _ n ω, freshCount_snoc]
    congr 2
    unfold Y streamVertex
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,Fin.coe_castSucc,Fin.val_last]
  induction m with
  | zero => exact ⟨0,by simp [countAt_zero]⟩
  | succ m ih =>
    obtain ⟨n,hn⟩ := ih
    have existsChange : ∃ t ≥ n, Y t ≠ Y (t+1) := by
      by_contra missing
      have stable (t : ℕ) (ht : n ≤ t) : Y t = Y (t+1) :=
        Classical.byContradiction fun ne => missing ⟨t,ht,ne⟩
      have constant (k : ℕ) : Y (n+k) = Y n := by
        induction k with
        | zero => rfl
        | succ k ih => exact (stable (n+k) (by omega)).symm.trans ih
      have all : (Set.Ici n).Finite := (fin (Y n).1).subset (by
        intro t ht
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
        exact congrArg Prod.fst (constant k))
      obtain ⟨B,hB⟩ := all.bddAbove
      have le := hB (show n+B+1 ∈ Set.Ici n by change n ≤ n+B+1; omega)
      omega
    obtain ⟨t,ht,move⟩ := existsChange
    refine ⟨t+1,?_⟩
    change (↑(m+1):ℝ) ≤ C (t+1)
    rw [changeCount, jump, if_neg move]
    push_cast
    exact add_le_add_right (hn.trans (mono ht)) _

section Transience
variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Sample the actual marked proposal path at the first tick of the m-th genuine jump.
A uniform finite-horizon fresh Green bound alone suffices for fresh jump transience. -/
theorem genuineJump_transience_of_green (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    (K : ℝ) (green : ∀ n, GreenBound T a ha K n) (i : I) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha), ∀ v : Cell d × I,
      {m : ℕ | streamVertex T i ω (invClock (fun t => countAt T i (fun k w => w k) t ω) m) = v}.Finite := by
  filter_upwards [stream_finite_cell_visits T a ha K green i] with ω fin
  let C := fun t => countAt T i (fun k w => w k) t ω
  have lower (m : ℕ) : m ≤ invClock C m := by
    have hit : (m:ℝ) ≤ C (invClock C m) := Nat.sInf_mem (s := {n : ℕ | (m:ℝ) ≤ C n})
      (countAt_unbounded_of_finite_visits T i ω fin m)
    exact_mod_cast hit.trans (countAt_bounds T i _ _ ω).2
  intro v
  obtain ⟨B,hB⟩ := (fin v.1).bddAbove
  apply (Set.finite_Iic B).subset
  intro m hm
  exact (lower m).trans (hB (congrArg Prod.fst hm))
end Transience

#print axioms streamGreen_of_finite_bounds
#print axioms stream_finite_cell_visits
#print axioms countAt_unbounded_of_finite_visits
#print axioms genuineJump_transience_of_green
end ORRW.Theorem11.Coupling
