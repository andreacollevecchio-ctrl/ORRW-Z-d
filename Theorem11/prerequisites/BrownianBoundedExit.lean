import BrownianStoppedRadialIdentity

/-! A bounded stopping time for the annulus in an arbitrary adapted filtration.
Real.sInf_empty is zero, so use horizon N on paths that never exit. -/
open MeasureTheory ProbabilityTheory Set
open scoped Classical InnerProductSpace ENNReal
namespace ORRW.Theorem11.Coupling
open PathMaximum
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

noncomputable def boundedAnnulusExit (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ) (N : ℕ)
    (ω : Ω) : ℝ :=
  if (exitSet B x a b ω).Nonempty then min (exitTime B x a b ω) N else N

omit [MeasurableSpace Ω] in
theorem boundedAnnulusExit_bounds (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ) (N : ℕ) (ω : Ω) :
    0 ≤ boundedAnnulusExit B x a b N ω ∧ boundedAnnulusExit B x a b N ω ≤ N := by
  have nn : 0 ≤ exitTime B x a b ω := Real.sInf_nonneg (fun t ht => ht.1)
  by_cases h : (exitSet B x a b ω).Nonempty <;>
    simp [boundedAnnulusExit, h, nn]

theorem boundedAnnulusExit_stopping (B : ℝ → Ω → Cell d) (x : Cell d) {a b : ℝ}
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (mb : ∀ t, Measurable[ℱ t] (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) (hz : ∀ ω, B 0 ω = 0)
    (hx : a < ‖x‖) (xb : ‖x‖ < b) (N : ℕ) (u : ℝ) :
    MeasurableSet[ℱ u] {ω | boundedAnnulusExit B x a b N ω ≤ u} := by
  by_cases hu : u < 0
  · have e : {ω | boundedAnnulusExit B x a b N ω ≤ u} = ∅ :=
      Set.eq_empty_iff_forall_not_mem.mpr fun ω => not_le_of_gt (hu.trans_le (boundedAnnulusExit_bounds _ _ _ _ _ ω).1)
    rw [e]
    exact @MeasurableSet.empty _ (ℱ u)
  by_cases hN : (N:ℝ) ≤ u
  · have e : {ω | boundedAnnulusExit B x a b N ω ≤ u} = univ :=
      Set.eq_univ_of_forall fun ω => (boundedAnnulusExit_bounds _ _ _ _ _ ω).2.trans hN
    rw [e]
    exact @MeasurableSet.univ _ (ℱ u)
  let Y := fun s => B (min s u)
  have eq : {ω | boundedAnnulusExit B x a b N ω ≤ u} =
      {ω | ∃ s ∈ Icc (0:ℝ) u, 0 ≤ exitFn Y x a b s ω} := by
    ext ω
    simp only [mem_setOf_eq]
    constructor
    · intro le
      have ne : (exitSet B x a b ω).Nonempty := by
        apply Classical.byContradiction
        intro h
        exact hN (by simpa [boundedAnnulusExit,h] using le)
      have bound : exitTime B x a b ω ≤ u := by
        simpa [boundedAnnulusExit,ne,min_le_iff,hN] using le
      have mem := (path_facts B x ω (hc ω) (hz ω) hx xb ne).2.1
      refine ⟨_,⟨mem.1,bound⟩,(exitFn_nonneg_iff _ _ _ _ _ _).2 ?_⟩
      simpa [Y,min_eq_left bound] using mem.2
    · rintro ⟨s,hs,out⟩
      have mem : s ∈ exitSet B x a b ω := by
        refine ⟨hs.1,?_⟩
        simpa [Y,min_eq_left hs.2] using (exitFn_nonneg_iff _ _ _ _ _ _).1 out
      have low : BddBelow (exitSet B x a b ω) := ⟨0,fun t ht => ht.1⟩
      exact (by simpa [boundedAnnulusExit,Set.nonempty_of_mem mem] using
        (min_le_left (exitTime B x a b ω) (N:ℝ)).trans ((csInf_le low mem).trans hs.2))
  rw [eq]
  exact @measurableSet_exitBy d Ω (ℱ u) Y x a b
    (fun ω => (hc ω).comp (continuous_id.min continuous_const))
    (fun s => (mb _).mono (ℱ.mono (min_le_right s u)) le_rfl) _ (le_of_not_gt hu)

theorem boundedAnnulusExit_ae (B : ℝ → Ω → Cell d) (x : Cell d) (a b : ℝ) (N : ℕ)
    (P : Measure Ω) (exits : P {ω | ¬ (exitSet B x a b ω).Nonempty} = 0) :
    boundedAnnulusExit B x a b N =ᵐ[P] fun ω => min (exitTime B x a b ω) N := by
  have h : ∀ᵐ ω ∂P, (exitSet B x a b ω).Nonempty := ae_iff.mpr exits
  filter_upwards [h] with ω hω
  simp [boundedAnnulusExit,hω]

#print axioms boundedAnnulusExit_stopping
#print axioms boundedAnnulusExit_ae
end ORRW.Theorem11.Coupling
