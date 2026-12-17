import ExcursionUniformBudget
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- A radial exit before the change of comparison length, with earlier
ticks in the wide region. A tie with the list interruption costs nothing. -/
def earlyRadial (Y : Ω → ℕ → Cell d) (T : Ω → ℕ) (wide : Set (Cell d))
    (s n : ℕ) (ρ : ℝ) : Set Ω :=
  {v | ∃ j ≤ n, s+j < T v ∧ (∀ k < j, Y v (s+k) ∈ wide) ∧ ρ < ‖Y v (s+j)‖}

/-- This auxiliary horizon is only used in the deterministic dyadic
bound. No stopping-time claim or conditioning on the exit event is needed. -/
noncomputable def shortCap (T : Ω → ℕ) (s : ℕ) (bad : Set Ω) (v : Ω) :=
  if v ∈ bad then min s (T v) else T v

theorem mixed_atom {ν : Measure Ω} {B : OccupationBrownian d Ξ}
    {Y : Ω → ℕ → Cell d} {T τ σ : Ω → ℕ} {narrow wide : Set (Cell d)}
    {s r h R : ℕ} {ρ : ℝ}
    (sub : ∀ y ∈ wide, ‖y‖ ≤ ρ → y ∈ narrow)
    (tn : ∀ v, T v ≤ τ v) (tw : ∀ v, T v ≤ σ v)
    (cn : AtomCoupling ν B Y τ narrow s r R)
    (cw : AtomCoupling ν B Y σ wide s h R) :
    AtomCoupling ν B Y (shortCap T s (earlyRadial Y T wide s (h^2) ρ)) wide s r R := by
  intro m lo hi
  let bad := earlyRadial Y T wide s (h^2) ρ
  have le (v) : shortCap T s bad v ≤ T v := by unfold shortCap; split <;> omega
  by_cases big : h^2 ≤ m
  · obtain ⟨π,pr,w,b,F,mF,c,track⟩ := cw m big hi
    exact ⟨π,pr,w,b,F,mF,c,fun p hp j hj live mem =>
      track p hp j hj (live.trans ((le _).trans (tw _))) mem⟩
  obtain ⟨π,pr,w,b,F,mF,c,track⟩ := cn m lo hi
  refine ⟨π,pr,w,b,F,mF,c,?_⟩
  intro p hp j hj live mem
  have lt := live.trans (le p.1)
  apply track p hp j hj (lt.trans (tn _))
  intro k hk
  apply sub _ (mem k hk)
  by_contra! out
  have exit : p.1 ∈ bad := ⟨k,by omega,by omega,fun i hi => mem i (hi.trans hk),out⟩
  change s+j ≤ shortCap T s bad p.1 at live
  rw [shortCap,if_pos exit] at live
  omega

theorem earlyRadial_bound (hall : ∀ A : Set Ω, MeasurableSet A)
    {ν : Measure Ω} [IsFiniteMeasure ν] {B : OccupationBrownian d Ξ}
    {Y : Ω → ℕ → Cell d} {T τ : Ω → ℕ} {narrow wide : Set (Cell d)}
    {s r n R : ℕ} {ρ gap : ℝ} {A : Set Ω} (hd : 1 ≤ d)
    (sub : ∀ y ∈ wide, ‖y‖ ≤ ρ → y ∈ narrow) (tn : ∀ v, T v ≤ τ v)
    (cn : AtomCoupling ν B Y τ narrow s r R) (lo : r^2 ≤ n) (hi : n ≤ 4*R^2)
    (null : ν.real Aᶜ = 0) (g : 0 ≤ gap)
    (start : ∀ v ∈ A, ‖Y v s‖ + (n:ℝ)^(0.492:ℝ) + gap ≤ ρ) :
    ν.real (earlyRadial Y T wide s n ρ) ≤ (n:ℝ)^(-6:ℝ) +
      2*d*Real.exp (-(5/(11*d)*(gap^2/n))) := by
  let D := earlyRadial Y T wide s n ρ
  let E := ⋃ j ∈ Finset.range (n+1), {w | gap ≤ ‖B.path (j:ℝ) w‖}
  have me : MeasurableSet E := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (B.measurablePath j).norm
  obtain ⟨π,pr,w,b,F,_,c,tr⟩ := cn n lo hi
  haveI : IsProbabilityMeasure π := pr
  have inc : D ⊆ (D ∩ A) ∪ Aᶜ := fun v hv => by
    by_cases a : v ∈ A
    · exact Or.inl ⟨hv,a⟩
    · exact Or.inr a
  apply (measureReal_mono inc).trans
  apply (measureReal_union_le _ _).trans
  rw [null,add_zero]
  refine (coupling_transfer B π w b F _ E (hall _) me ?_).trans
    (add_le_add c (integer_maximal_tail B hd n gap g))
  rintro p hp ⟨⟨j,hj,live,mem,out⟩,pa⟩
  by_contra miss
  have stay (k : ℕ) (hk : k ≤ j) : ‖Y p.1 (s+k)‖ ≤ ρ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have close := tr p hp k (hk.trans hj) (le_trans (by omega) (tn _))
        (fun i hi => sub _ (mem i (hi.trans_le hk)) (ih i hi (hi.le.trans hk)))
      have small : ‖B.path k p.2‖ < gap := lt_of_not_ge fun h =>
        miss (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),h⟩⟩)
      rw [dist_eq_norm] at close
      linarith only [start p.1 pa,small,close,norm_add_le (Y p.1 s) (B.path k p.2),
        norm_sub_norm_le (Y p.1 (s+k)) (Y p.1 s+B.path k p.2)]
  exact (not_le.mpr out) (stay _ le_rfl)

/-- Charge the first exit through a hole on the original live path.
The two atoms need not carry the same coupling or use the same clock. -/
theorem mixed_hole_bound (hall : ∀ A : Set Ω, MeasurableSet A)
    {ν : Measure Ω} [IsFiniteMeasure ν] {B : OccupationBrownian d Ξ}
    {Y : Ω → ℕ → Cell d} {T τ σ : Ω → ℕ} {narrow wide : Set (Cell d)}
    {s r h R J m0 : ℕ} {ρ gap Lh p : ℝ} {A : Set Ω} {x : Cell d}
    (hd : 4 ≤ d) (centres : Finset (Cell d)) (card : centres.card ≤ J)
    (par : HoleParams d J Lh r R m0 p)
    (sub : ∀ y ∈ wide, ‖y‖ ≤ ρ → y ∈ narrow)
    (tn : ∀ v, T v ≤ τ v) (tw : ∀ v, T v ≤ σ v)
    (cn : AtomCoupling ν B Y τ narrow s r R)
    (cw : AtomCoupling ν B Y σ wide s h R)
    (lo : r^2 ≤ h^2) (hi : h^2 ≤ 4*R^2)
    (null : ν.real Aᶜ = 0) (hx : ∀ v ∈ A, Y v s = x)
    (far : ∀ u ∈ centres, Lh * r < dist x u)
    (g : 0 ≤ gap) (start : ‖x‖ + ((h^2:ℕ):ℝ)^(0.492:ℝ) + gap ≤ ρ)
    (cost : ((h^2:ℕ):ℝ)^(-6:ℝ) +
      2*d*Real.exp (-(5/(11*d)*(gap^2/((h^2:ℕ):ℝ)))) ≤ p/8) :
    ν.real (excHoleFirst centres r Y T wide s (2*R^2)) ≤ p/4 := by
  let bad := earlyRadial Y T wide s (h^2) ρ
  have early : ν.real bad ≤ p/8 :=
    (earlyRadial_bound hall (by omega : 1 ≤ d) sub tn cn lo hi null g
      (fun v hv => by rw [hx v hv]; exact start)).trans cost
  have cmp := mixed_atom sub tn tw cn cw
  have holes := hole_atom_bound_through hall B Y (shortCap T s bad) wide s r R centres x
    A hx null cmp hd J card par.Lh500 par.dr m0 par.lo par.hi _ par.m0R (by omega)
    par.eps par.big far
  have inc : excHoleFirst centres r Y T wide s (2*R^2) ⊆
      bad ∪ excHoleFirst centres r Y (shortCap T s bad) wide s (2*R^2) := by
    rintro v ⟨i,hi,live,prior,hit⟩
    by_cases ev : v ∈ bad
    · exact Or.inl ev
    · exact Or.inr ⟨i,hi,by rw [shortCap,if_neg ev]; exact live,prior,hit⟩
  have hp : 0 ≤ p := by linarith [par.tail,Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) (2*R^2)) (-6:ℝ)]
  exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    ((add_le_add early (holes.trans par.hole)).trans (by linarith)))

end ORRW.Theorem11.Coupling.OuterEntrance
