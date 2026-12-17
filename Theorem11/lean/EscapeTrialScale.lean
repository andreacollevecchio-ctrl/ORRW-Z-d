import BothEscapeInduction
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
namespace OuterEntrance.Family
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
variable {I L : Type*}

/-- Constants to be matched by the Brownian comparison inequalities.
They may be fixed before either trigger count. -/
structure TrialScalars where
  c₀ : ℝ
  A₀ : ℝ
  H : ℝ
  C : ℝ
  c : ℝ
  c₀pos : 0 < c₀
  Apos : 0 < A₀
  slack : A₀ + 5 ≤ H
  Cmin : 4 ≤ C
  cpos : 0 < c
  small : c ≤ 1

noncomputable def trialCount (d : ℕ) (s : TrialScalars) (e p : ℝ) : ℕ :=
  1 + ⌈(2*((⌈4/eta d⌉₊:ℝ)+1)/e)^2⌉₊ +
    ⌈(3*(4/s.c₀ + 2)/(weightedTrialLambda s.H s.C s.c * eta d * (p*(e/2))))^2⌉₊

theorem trialCount_spec (d : ℕ) (s : TrialScalars) (e p : ℝ)
    {k : ℕ} (hk : trialCount d s e p ≤ k) :
    1 ≤ k ∧ (2*((⌈4/eta d⌉₊:ℝ)+1)/e)^2 ≤ (k:ℝ) ∧
      (3*(4/s.c₀ + 2)/(weightedTrialLambda s.H s.C s.c * eta d * (p*(e/2))))^2 ≤ (k:ℝ) := by
  unfold trialCount at hk
  refine ⟨by omega,(Nat.le_ceil _).trans ?_,(Nat.le_ceil _).trans ?_⟩ <;>
    apply Nat.cast_le.mpr <;> omega

def CountsFit (g : Mesh d) (s : TrialScalars) (e p q : ℝ) : Prop :=
  trialCount d s e p ≤ g.k₀ ∧ trialCount d s e q ≤ g.k₁

/-- The fine continuation factor can depend on the previously chosen
annulus width δ. No uniform lower bound as δ tends to zero is needed. -/
theorem mesh_for_trials (d : ℕ) (s : TrialScalars) (e p : ℝ) (q : ℝ → ℝ)
    (K Qmin : ℕ) :
    ∃ g : Mesh d, K ≤ g.k₀ ∧ Qmin ≤ g.Q ∧ CountsFit g s e p (q g.δ) := by
  let k := max K (trialCount d s e p)
  let Q := 1000*(k+1)+Qmin
  have qs : 2 ≤ Q := by unfold Q; omega
  have qp : (0:ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  let δ := 1/(Q:ℝ)
  have dp : 0 < δ := by unfold δ; positivity
  have dq : 1 ≤ δ*Q := (div_mul_cancel₀ _ qp.ne').symm.le
  have small : 1000*δ*(k+1) ≤ 1 := by
    have h : (1000:ℝ)*(k+1) ≤ Q := by exact_mod_cast (show 1000*(k+1) ≤ Q by unfold Q; omega)
    unfold δ
    rw [show 1000*(1/(Q:ℝ))*(k+1) = 1000*(k+1)/Q by ring]
    exact (div_le_iff₀ qp).mpr (by simpa using h)
  let j := trialCount d s e (q δ)
  let B : ℝ := (((1+16*Q:ℕ)^d*j:ℕ)+1:ℝ)
  have bp : 0 < B := by unfold B; positivity
  let ξ := δ/(100*B)
  have xp : 0 < ξ := by unfold ξ; positivity
  have narrow : 100*ξ*B ≤ δ := by
    unfold ξ
    exact le_of_eq (by field_simp; ring)
  exact ⟨⟨k,Q,δ,j,ξ,qs,dq,small,xp,narrow⟩,le_max_left _ _,
    show Qmin ≤ Q by unfold Q; omega,le_max_right _ _,le_rfl⟩

noncomputable def spendFloor (g : Mesh d) : ℝ :=
  (d*g.holes + 4*d*g.holes + 2 : ℕ) + (Pstar d+1) + 5

noncomputable def trialFactor (g : Mesh d) (p q : ℝ) (a : Option g.Tag) : ℝ :=
  if a.isSome then q else p
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
