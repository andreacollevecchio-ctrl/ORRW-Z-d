import JumpSpliceWindows

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal BigOperators
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum
open ORRW.Theorem11.GridCoupling.GenuineJump
variable {d : ℕ} [NeZero d]

/-- Expected fresh departures through time n-1 from a finite set of cells. -/
noncomputable def jumpVisitCost (a : ℝ≥0∞) (ha : a≤1) (n : ℕ) (A : Finset (Zd d)) : ℝ :=
  ∑ x ∈ A, ∑ t ∈ Finset.range n, (law d a ha).real {ω | Wpos d t ω=x}

def siteReady (a : ℝ≥0∞) (ha : a≤1) (n : ℕ) (V : ℝ) (s : MarkedSite d) : Prop :=
  ∃ A : Finset (Zd d), (∀ x u, edgeFrom x u ∈ recenteredMarks s → x∈A) ∧ jumpVisitCost a ha n A ≤ V

/-- All complete windows on one fresh trajectory have at least 3/5 of
their ticks within the single-site visit budget. The cost always uses horizon n. -/
def singleJumpWindows (a : ℝ≥0∞) (ha : a≤1) (n H : ℕ) (V : ℝ) (w : List (Choices d)) : Prop :=
  ∀ b, b+H ≤ w.length → (3:ℝ)/5 * H ≤ rc (fun t =>
    siteReady a ha n V (jumpRun (0,∅) (w.take t))) b H

private theorem joint_ready (a : ℝ≥0∞) (ha : a≤1) {n j t : ℕ} (fit : j-t ≤ n)
    {s u : MarkedSite d} {v : Fin j → Choices d} {V : ℝ}
    (one : siteReady a ha n V (atJump s v t)) (two : siteReady a ha n V (atJump u v t)) :
    canRetry a ha s u (2*V) v t := by
  obtain ⟨A,hA,aV⟩ := one
  obtain ⟨B,hB,bV⟩ := two
  refine ⟨A ∪ B,fun x l hx => (Finset.mem_union.mp hx).elim
    (fun h => Finset.mem_union_left B (hA x l h)) (fun h => Finset.mem_union_right A (hB x l h)),?_⟩
  have nonneg : 0 ≤ jumpVisitCost a ha n (A ∩ B) := by unfold jumpVisitCost; positivity
  have add : jumpVisitCost a ha n (A ∪ B) + jumpVisitCost a ha n (A ∩ B) =
      jumpVisitCost a ha n A + jumpVisitCost a ha n B := Finset.sum_union_inter
  apply le_trans _ (show jumpVisitCost a ha n (A ∪ B) ≤ 2*V by linarith)
  apply Finset.sum_le_sum
  intro x _
  rw [Fin.sum_univ_eq_sum_range (fun k => (law d a ha).real {ω | Wpos d k ω=x})]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono fit) (fun _ _ _ => measureReal_nonneg)

private theorem single_take (a : ℝ≥0∞) (ha : a≤1) {n H : ℕ} {V : ℝ} {w : List (Choices d)}
    (good : singleJumpWindows a ha n H V w) (k : ℕ) : singleJumpWindows a ha n H V (w.take k) := by
  intro b fit
  have bound := good b (fit.trans (List.length_take_le' ..))
  convert bound using 1
  unfold rc
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have le : b+t ≤ k := by have := Finset.mem_range.mp ht; have := List.length_take_le k w; omega
  simp only [List.take_take,Nat.min_eq_left le]

private theorem pair_of_single (a : ℝ≥0∞) (ha : a≤1) (i j H : ℕ) (hH : 0<H) (V : ℝ)
    (p : (Fin i → Choices d) × (Fin j → Choices d))
    (main : singleJumpWindows a ha (i+j) H V (List.ofFn p.1 ++ List.ofFn p.2))
    (fresh : singleJumpWindows a ha (i+j) H V (List.ofFn p.2)) :
    pairReadyWindows a ha H (2*V) p := by
  intro b fit
  let s := jumpRun (0,∅) (List.ofFn p.1)
  let A := fun t => siteReady a ha (i+j) V (atJump s p.2 t)
  let B := fun t => siteReady a ha (i+j) V (atJump (0,∅) p.2 t)
  have g := main (i+b) (by simp; omega)
  have eq : rc (fun t => siteReady a ha (i+j) V (jumpRun (0,∅) ((List.ofFn p.1++List.ofFn p.2).take t)))
      (i+b) H = rc A b H := by
    unfold rc
    apply Finset.sum_congr rfl
    intro k _
    have takeLeft : (List.ofFn p.1).take (i+(b+k)) = List.ofFn p.1 := List.take_of_length_le (by simp)
    simp [A,atJump,s,jumpRun,Nat.add_assoc,List.take_append_eq_append_take,
      takeLeft]
  rw [eq] at g
  have f := fresh b (by simpa using fit)
  have both := rc_inter A B b H
  have counts : (rc A b H : ℝ) + rc B b H ≤ rc (fun t => A t ∧ B t) b H + H := by exact_mod_cast both
  change (3:ℝ)/5 * H ≤ rc B b H at f
  have hpos : (0:ℝ) < rc (fun t => A t ∧ B t) b H := by
    have pos : (0:ℝ) < H := by exact_mod_cast hH
    linarith
  obtain ⟨k,hk,h1,h2⟩ := exists_of_rc_pos _ _ _ (show 0 < rc _ b H by exact_mod_cast hpos)
  exact ⟨b+k,by omega,by omega,joint_ready a ha (by omega) h1 h2⟩

/-- Only the window law of one fresh walk up to the full horizon is needed.
The continuing path and the fresh suffix may use the same random choices. -/
theorem jump_pair_exception (a : ℝ≥0∞) (ha : a≤1) (i j H : ℕ) (hH : 0<H) (V : ℝ) :
    let ν := choiceLaw (d := d) a ha
    let bad := {w : Fin (i+j) → Choices d | ¬singleJumpWindows a ha (i+j) H V (List.ofFn w)}
    ((iid ν i).prod (iid ν j)).real {p | ¬pairReadyWindows a ha H (2*V) p} ≤
      2*(iid ν (i+j)).real bad := by
  intro ν bad
  let P := iid ν i
  let Q := iid ν j
  let main := {p : (Fin i → Choices d) × (Fin j → Choices d) |
    ¬singleJumpWindows a ha (i+j) H V (List.ofFn p.1++List.ofFn p.2)}
  let suffix := {v : Fin j → Choices d | ¬singleJumpWindows a ha (i+j) H V (List.ofFn v)}
  have mainEq : (P.prod Q).real main = (iid ν (i+j)).real bad :=
    (ORRW.Theorem11.TypeSynchronization.eventAppend ν i j (fun w => ¬singleJumpWindows a ha (i+j) H V w)).symm
  let read := proposalPrefix (A := Choices d) j (Nat.le_add_left j i)
  have mp : MeasurePreserving read (iid ν (i+j)) Q :=
    selectRows ν ⟨Fin.castLE (Nat.le_add_left j i),Fin.castLE_injective _⟩
  have suffixLe : Q.real suffix ≤ (iid ν (i+j)).real bad := by
    rw [← show (iid ν (i+j)).real (read ⁻¹' suffix)=Q.real suffix from
      congrArg ENNReal.toReal (mp.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet)]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w failed good
    apply failed
    change singleJumpWindows a ha (i+j) H V (List.ofFn (proposalPrefix j _ w))
    rw [prefixList]; exact single_take a ha good j
  have sndLaw : MeasurePreserving Prod.snd (P.prod Q) Q := ⟨measurable_snd,Measure.snd_prod⟩
  have sndEq := congrArg ENNReal.toReal (sndLaw.measure_preimage
    (Set.to_countable suffix).measurableSet.nullMeasurableSet)
  calc
    _ ≤ (P.prod Q).real (main ∪ Prod.snd ⁻¹' suffix) := measureReal_mono (by
      intro p fail
      by_cases left : p ∈ main
      · exact Or.inl left
      · right
        by_contra right
        exact fail (pair_of_single a ha i j H hH V p (Classical.not_not.mp left) (Classical.not_not.mp right)))
    _ ≤ (P.prod Q).real main + (P.prod Q).real (Prod.snd ⁻¹' suffix) := measureReal_union_le _ _
    _ ≤ _ := by change _ + ((P.prod Q) (Prod.snd ⁻¹' suffix)).toReal ≤ _; rw [mainEq,sndEq]; change _ + Q.real suffix ≤ _; linarith

#print axioms jump_pair_exception
end ORRW.FreshLatticeSymmetry.NN
