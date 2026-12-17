import EscapeRateLaw
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace OuterEntrance.Family
variable {Ξ : Type} [MeasurableSpace Ξ] (f : Family d)

/-- Support tested on a single motion. The coarse time is chosen before the start. -/
def escapeFor (B : OccupationBrownian d Ξ) (R : ℕ) (c : Cell d) (par : FineEscapeParams)
    {U : Finset (Cell d)} (a : Option f.g.Tag) (F : Finset U) (j : U) (z : Cell d) (w : ℝ) : Prop :=
  0 ≤ w ∧ match a with
  | none =>
      dist j.val c ≤ 1.8 * R ∧ ∃ t : ℕ, (R:ℝ)^2/25 ≤ t ∧ (t:ℝ) ≤ 3*(R:ℝ)^2 ∧
        ∀ y ∈ Metric.closedBall z (3 * (f.scale R none:ℝ)),
          w ≤ B.law.real {b | coarseEscapeEvent B c R F (f.scale R none) t y b}
  | some tag =>
      let ell := f.scale R (some tag)
      ∀ y ∈ Metric.closedBall z (3 * (ell:ℝ)),
        w ≤ B.law.real {b | fineEscapeEvent B F ell z par.D₁ par.M₁ (par.T₁ * ell^2) y b}

theorem escapeSupportAt_iff_one (B : OccupationBrownian d Ξ)
    {rateQ : Cell d → ℝ≥0} (hq : B.rate = rateQ) (R : ℕ) (c : Cell d) (par : FineEscapeParams)
    {U : Finset (Cell d)} (a : Option f.g.Tag) (F : Finset U) (j : U) (z : Cell d) (w : ℝ) :
    f.escapeSupportAt rateQ R c par a F j z w ↔ f.escapeFor B R c par a F j z w := by
  subst rateQ
  cases a with
  | none =>
    constructor
    · intro h
      exact ⟨h.1,h.2.1,h.2.2 Ξ _ B rfl⟩
    · rintro ⟨hw,hu,t,lo,hi,h⟩
      exact coarseSupportAt_of_one B hw hu t lo hi h
  | some tag =>
    constructor
    · intro h
      exact ⟨h.1,h.2 Ξ _ B rfl⟩
    · rintro ⟨hw,h⟩
      exact fineSupportAt_of_one B hw h

/-- It suffices to construct a net for the one motion supplied by the controller.
The centres and weights are unchanged when transferring that net to the rate. -/
theorem tangentNetAt_iff_one (B : OccupationBrownian d Ξ)
    {rateQ : Cell d → ℝ≥0} (hq : B.rate = rateQ) (R : ℕ) (c : Cell d) (par : FineEscapeParams)
    {U : Finset (Cell d)} (a : Option f.g.Tag) (F : Finset U) (ell mass cap : ℝ) (k : ℕ) :
    Nonempty (TangentNet F ell mass cap k (f.escapeSupportAt rateQ R c par a F)) ↔
    Nonempty (TangentNet F ell mass cap k (f.escapeFor B R c par a F)) := by
  have eq := f.escapeSupportAt_iff_one B hq R c par a F
  constructor
  · rintro ⟨N⟩
    exact ⟨N.mapSupport (fun j z w => (eq j z w).mp)⟩
  · rintro ⟨N⟩
    exact ⟨N.mapSupport (fun j z w => (eq j z w).mpr)⟩
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
