import ClockRetryAgreement
import PeriodicProposalRealization

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology
namespace ORRW.Theorem11.JumpClock
open ProposalArrays PathMaximum TypeSynchronization Coupling

variable {V I L : Type*} [AddCommGroup V]
open private ORRW.Theorem11.JumpClock.count_cut from JumpCountSplice

/-- At the end of a forcing block the two fresh suffix counts have the same
type, and cancel exactly. Only the initial prefix and the two cut errors remain. -/
private theorem after_common_type (T : Table V I L) (o l root : I)
    (B : Set (Rows I L)) (h k : ℕ)
    (force : ∀ (s : State V I) (b : List (Rows I L)), b.length=h →
      (∀ r ∈ b,r ∈ B) → (run T s b).2.1=root)
    (w : List (Rows I L)) (fit : k*h≤w.length) (hit : ¬Avoid B h k w)
    (D : ℝ) (cuts : ∀ p≤k*h, ∀ i ∈ ({o,l}:Finset I),
      |cutError T i (w.take p) (w.drop p)|≤D) :
    |freshCount T o w - freshCount T l w| ≤ 2*D + (k*h:ℕ) := by
  classical
  obtain ⟨u,b,v,rfl,len,bound,ok⟩ := findBlock B h k w fit hit
  have size : (u++b).length ≤ k*h := by simpa [len] using bound
  have eq (i : I) : (cutState T i (u++b)).2.1=root := by
    simpa only [cutState,run,List.foldl_append] using force (cutState T i u) b len ok
  have a := ORRW.Theorem11.JumpClock.count_cut T o (u++b) v
  have c := ORRW.Theorem11.JumpClock.count_cut T l (u++b) v
  rw [eq] at a c
  have left := cuts _ size o (by simp)
  have right := cuts _ size l (by simp)
  simp only [List.take_left,List.drop_left] at left right
  have op := freshCount_le_length T o (u++b)
  have lp := freshCount_le_length T l (u++b)
  have on := freshCount_nonneg T o (u++b)
  have ln := freshCount_nonneg T l (u++b)
  have hs : ((u++b).length:ℝ) ≤ (k*h:ℕ) := by exact_mod_cast size
  rw [abs_le] at left right ⊢
  constructor <;> linarith

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Summable finite-word estimate for changing the starting type on the same
proposal stream. The constants and the exceptional probability are uniform
over both types. -/
theorem start_count_difference_tail (T : Table V I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (root : I) (B : Set (Rows I L)) (h : ℕ) (hp : 0<h)
    (force : ∀ (s : State V I) (b : List (Rows I L)), b.length=h → (∀ r ∈ b,r ∈ B) → (run T s b).2.1=root)
    (q : ℝ) (q0 : 0≤q) (ql : q<1) (miss : (words ν h).real {w | ¬∀ r ∈ List.ofFn w,r ∈ B} ≤ q)
    (retry : RetryHypotheses T ν h) :
    ∀ᶠ n : ℕ in atTop, ∀ o l : I, (words ν n).real
      {w | (2+(h:ℝ))*scale n < |freshCount T o (List.ofFn w)-freshCount T l (List.ofFn w)|} ≤
        5/(n:ℝ)^2 := by
  classical
  filter_upwards [badCutBound T ν h hp retry,trialWindow h q q0 ql,eventually_ge_atTop 1] with n cuts win big
  intro o l
  let k := ⌊scale n⌋₊
  let μ := words ν n
  let A := {w : Word I L n | Avoid B h k (List.ofFn w)}
  let E := fun (p : Fin (n+1)) => badCut T o p.val n ∪ badCut T l p.val n
  have inc : {w : Word I L n | (2+(h:ℝ))*scale n < |freshCount T o (List.ofFn w)-freshCount T l (List.ofFn w)|} ⊆
      A ∪ ⋃ p, E p := by
    intro w hw
    by_contra clear
    have ok := after_common_type T o l root B h k force (List.ofFn w) (by simpa using win.1)
      (fun z => clear (Or.inl z)) (scale n) (by
        intro p bp s hs
        have idx : p < n+1 := by have lim : k*h≤n := win.1; omega
        have excl : w ∉ E ⟨p,idx⟩ := fun z => clear (Or.inr (Set.mem_iUnion.mpr ⟨⟨p,idx⟩,z⟩))
        simp only [Finset.mem_insert,Finset.mem_singleton] at hs
        rcases hs with rfl|rfl
        · exact le_of_not_gt (fun z => excl (Or.inl z))
        · exact le_of_not_gt (fun z => excl (Or.inr z)))
    have floor_bd : (k:ℝ) ≤ scale n := Nat.floor_le (scale_nonneg n)
    have scaled := mul_le_mul_of_nonneg_right floor_bd (Nat.cast_nonneg h (α:=ℝ))
    rw [Nat.cast_mul] at ok
    exact (not_lt_of_ge (by linarith only [ok,scaled] : |freshCount T o (List.ofFn w)-freshCount T l (List.ofFn w)| ≤ _)) hw
  have each (p : Fin (n+1)) : μ.real (E p) ≤ 1/(n:ℝ)^3 + 1/(n:ℝ)^3 :=
    (measureReal_union_le _ _).trans (add_le_add (cuts o _ (by omega)) (cuts l _ (by omega)))
  have union := (measureReal_iUnion_fintype_le (μ:=μ) E).trans (Finset.sum_le_sum (s:=Finset.univ) (fun p _ => each p))
  have rare := (measureReal_mono (μ:=μ) inc).trans ((measureReal_union_le _ _).trans
    (add_le_add (avoidProbability ν B h q q0 miss k n win.1) union))
  have one : (1:ℝ)≤n := by exact_mod_cast big
  have np : 0<(n:ℝ) := by linarith
  have decay : q^k ≤ 1/(n:ℝ)^2 := (le_div_iff₀ (pow_pos np 2)).mpr
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide : 2≤205)) (pow_nonneg q0 k)).trans win.2)
  apply rare.trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  calc _ ≤ 1/(n:ℝ)^2 + ((n:ℝ)+1)*(1/(n:ℝ)^3+1/(n:ℝ)^3) := add_le_add_right decay _
       _ = (3*(n:ℝ)+2)/(n:ℝ)^3 := by field_simp; ring
       _ ≤ _ := (div_le_div_iff₀ (pow_pos np 3) (pow_pos np 2)).mpr (by
         nlinarith only [mul_nonneg (sub_nonneg.mpr one) (sq_nonneg (n:ℝ))])

/-- Finite-word bounds transport to the infinite product before Borel–Cantelli
is applied. One almost-sure event works for all starting types. -/
theorem count_difference_sublinear (T : Table V I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (D : ℝ) (root : I) (tails : ∀ᶠ n : ℕ in atTop, ∀ o : I,
      (words ν n).real {w | D*scale n < |freshCount T o (List.ofFn w)-freshCount T root (List.ofFn w)|}
        ≤ 5/(n:ℝ)^2) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => ν)), ∀ o : I, Tendsto (fun n : ℕ =>
      (countAt T o (fun k v => v k) n ω-countAt T root (fun k v => v k) n ω)/(n:ℝ)) atTop (𝓝 0) := by
  rw [ae_all_iff]
  intro o
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let X := fun (k : ℕ) (v : ℕ → Rows I L) => v k
  let s := fun n => {ω | D*scale n < |countAt T o X n ω-countAt T root X n ω|}
  have ev : ∀ᶠ n : ℕ in atTop, P.real (s n) ≤ 5/(n:ℝ)^2 := by
    filter_upwards [tails] with n bd
    let read := fun (v : ℕ → Rows I L) (k : Fin n) => v k.val
    have mp : MeasurePreserving read P (words ν n) := ⟨measurable_pi_lambda _ (fun _ => measurable_pi_apply _),coordinate_law ν n⟩
    let E := {w : Word I L n | D*scale n < |freshCount T o (List.ofFn w)-freshCount T root (List.ofFn w)|}
    have pul := congrArg ENNReal.toReal (mp.measure_preimage E.to_countable.measurableSet.nullMeasurableSet)
    exact pul.le.trans (bd o)
  have sum : Summable (fun n : ℕ => P.real (s n)) := by
    apply Summable.of_norm_bounded_eventually (fun n : ℕ => 5*(1/(n:ℝ)^2))
      (((Real.summable_one_div_nat_pow (p:=2)).2 (by norm_num)).mul_left 5)
    rw [Nat.cofinite_eq_atTop]
    simpa only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,mul_one_div] using ev
  have ne : ∑' n, P (s n) ≠ ∞ := by
    have eq := ENNReal.ofReal_tsum_of_nonneg (fun n => (measureReal_nonneg : 0≤P.real (s n))) sum
    simp only [ofReal_measureReal (measure_ne_top _ _)] at eq
    rw [← eq]
    exact ENNReal.ofReal_ne_top
  filter_upwards [measure_zero_iff_ae_nmem.1 (measure_limsup_atTop_eq_zero ne)] with ω clear
  have good := not_frequently.mp (fun z => clear (mem_limsup_iff_frequently_mem.mpr z))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g := fun n : ℕ => D*(scale n/(n:ℝ))) (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [good] with n hn
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n),← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_of_not_gt hn) (Nat.cast_nonneg n)
  · simpa only [mul_div_assoc,mul_zero] using (scale_div_tendsto.const_mul D)

#print axioms start_count_difference_tail
#print axioms count_difference_sublinear
end ORRW.Theorem11.JumpClock
