import JumpTraceVariance

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal BigOperators
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum
open private ORRW.FreshLatticeSymmetry.NN.coin_mass ORRW.FreshLatticeSymmetry.NN.count_succ from LatticeStoppedProposalLaw
open private ORRW.FreshLatticeSymmetry.NN.accepted from LatticeJumpCalibration
variable {d : ℕ} [NeZero d]

private def passCount (ω : Stream d) (s L : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin L => (ω (s+j.val) ()).2=true)).card

/-- A bad block requires at least L+1-H rejected coins. The estimate uses
the independent proposal coins and holds even with arbitrary marks at the start. -/
theorem few_passes_bound (a : ℝ≥0∞) (ha : a≤1) (s L H : ℕ) :
    (law d a ha).real {ω | passCount ω s L < H} ≤ (2:ℝ)^L * (1-a.toReal)^(L+1-H) := by
  let ν := tickLaw Unit (Dir d) a ha
  let F : Set (TickRow d) := {r | (r ()).2=true}ᶜ
  have mF : ν F = 1-a := by
    rw [show ν F = ν {r | (r ()).2=true}ᶜ from rfl,measure_compl (Set.to_countable _).measurableSet
      (measure_ne_top _ _),measure_univ,ORRW.FreshLatticeSymmetry.NN.coin_mass]
  let emb : Fin L ↪ ℕ := ⟨fun j => s+j.val,fun x y eq => Fin.ext (Nat.add_left_cancel eq)⟩
  let E := fun (A : Finset (Fin L)) => if L+1-H ≤ A.card then
    Set.pi ((A.map emb) : Set ℕ) (fun _ => F) else ∅
  have sub : {ω : Stream d | passCount ω s L < H} ⊆ ⋃ A, E A := by
    intro ω few
    let B := Finset.univ.filter (fun j : Fin L => (ω (s+j.val) ()).2=true)
    have card : L+1-H ≤ Bᶜ.card := by
      rw [Finset.card_compl,Fintype.card_fin]; change B.card < H at few; omega
    apply Set.mem_iUnion.mpr
    refine ⟨Bᶜ,?_⟩
    rw [show E Bᶜ = _ from if_pos card]
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    simpa [emb,B,F] using (Finset.mem_compl.mp hj)
  have le : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have fiber (A : Finset (Fin L)) : (law d a ha).real (E A) ≤ (1-a.toReal)^(L+1-H) := by
    unfold E
    split_ifs with h
    · unfold Measure.real; change (Measure.infinitePi (fun _ : ℕ => ν) _).toReal ≤ _
      rw [Measure.infinitePi_pi _ (fun _ _ => (Set.to_countable F).measurableSet)]
      simp only [mF,Finset.prod_const,Finset.card_map,ENNReal.toReal_pow,ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top,ENNReal.toReal_one]
      exact pow_le_pow_of_le_one (sub_nonneg.mpr le) (by simp) h
    · simp [sub_nonneg.mpr le]
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (measureReal_iUnion_fintype_le E).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun A _ => fiber A)

omit [NeZero d] in
private theorem pass_le_count (ω : Stream d) (s L : ℕ) :
    jcAt (latticeTable d) (start0 d) ω s + passCount ω s L ≤ jcAt (latticeTable d) (start0 d) ω (s+L) := by
  have sum (k : ℕ) : passCount ω s k =
      ∑ j ∈ Finset.range k, (if (ω (s+j) ()).2=true then 1 else 0 : ℕ) := by
    unfold passCount
    rw [Finset.card_filter,Fin.sum_univ_eq_sum_range (fun j => if (ω (s+j) ()).2=true then (1:ℕ) else 0)]
  rw [sum]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc s L 1,ORRW.FreshLatticeSymmetry.NN.count_succ]
    split_ifs with pass
    · rw [(ORRW.FreshLatticeSymmetry.NN.accepted _ _ pass).2]; omega
    · omega

/-- The first requirement keeps all candidate starting times in a finite
range. The second bounds the length of every H-jump segment of the path. -/
def shortJumpWindows (n H L : ℕ) (ω : Stream d) : Prop :=
  cut n ω ≤ 2*n ∧ ∀ b, b+H ≤ n → cut (b+H) ω ≤ cut b ω + L

set_option maxHeartbeats 1200000 in
theorem shortJumpWindows_bound (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (n H L : ℕ) :
    (law d a ha).real {ω | ¬shortJumpWindows n H L ω} ≤
      (2:ℝ)^(2*n)*(1-a.toReal)^(2*n+1-n) +
      ((2*n+1:ℕ):ℝ)*((2:ℝ)^L*(1-a.toReal)^(L+1-H)) := by
  let A := {ω : Stream d | passCount ω 0 (2*n)<n}
  let B := fun s : Fin (2*n+1) => {ω : Stream d | passCount ω s.val L<H}
  have inc : ∀ᵐ ω ∂law d a ha, ω ∈ {v | ¬shortJumpWindows n H L v} → ω ∈ A ∪ ⋃ s, B s := by
    filter_upwards [jump_times_finite a ha ap] with ω reach
    intro bad
    by_contra outside
    have good : n ≤ passCount ω 0 (2*n) := le_of_not_gt (fun h => outside (Or.inl h))
    have cover : ∀ t ≤ 2*n, H ≤ passCount ω t L := fun t ht => le_of_not_gt
      (fun h => outside (Or.inr (Set.mem_iUnion.mpr ⟨⟨t,by omega⟩,h⟩)))
    have nfit : n ≤ jcAt (latticeTable d) (start0 d) ω (2*n) := by
      have q := pass_le_count ω 0 (2*n); simp only [zero_add] at q; omega
    have endfit : cut n ω ≤ 2*n := Nat.sInf_le (s := {t | n ≤ jcAt (latticeTable d) (start0 d) ω t}) nfit
    apply bad
    refine ⟨endfit,?_⟩
    intro b hb
    have bs : b ≤ jcAt (latticeTable d) (start0 d) ω (cut n ω) :=
      (Nat.le_add_right b H).trans (hb.trans (genTime_spec (reach _ n)).1)
    have sb : cut b ω ≤ cut n ω := Nat.sInf_le (s := {t | b ≤ jcAt (latticeTable d) (start0 d) ω t}) bs
    exact Nat.sInf_le (s := {t | b+H ≤ jcAt (latticeTable d) (start0 d) ω t})
      ((Nat.add_le_add (genTime_spec (reach _ b)).1 (cover _ (sb.trans endfit))).trans (pass_le_count ω _ L))
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)).trans
  apply (measureReal_union_le A _).trans
  apply add_le_add (few_passes_bound a ha 0 (2*n) n)
  apply (measureReal_iUnion_fintype_le B).trans
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2*n+1)))) (fun t _ => few_passes_bound a ha t.val L H)

#print axioms few_passes_bound
#print axioms shortJumpWindows_bound
end ORRW.FreshLatticeSymmetry.NN
