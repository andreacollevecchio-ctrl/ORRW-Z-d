import ManuscriptGeometry
import GreenStepFamily

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Matrix
namespace ORRW.ManuscriptGeometry
open ORRW.Theorem11.Coupling ORRW.Theorem11.JumpClock ORRW.Theorem11.ProposalArrays
open ORRW.Theorem11.PathMaximum ORRW.ControllerWindowPredicates
variable {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The existing child-policy induction, with the same constants and
quantifiers as the checked theorem, packaged exactly as nearestChildInduction. -/
def manuscriptChildInduction (G : ManuscriptGraph d I) (hd : 0 < d) : Prop :=
  let Γ := G.periodic hd
  letI : NeZero (2*Γ.Δ) := ⟨G.padded_nonzero hd⟩
  ∃ (A Cv Kc : ℝ) (R0 : ℕ), 153600 ≤ A ∧ A ≤ Cv ∧ 0 ≤ Kc ∧
    ∀ (W : Matrix (Fin d) (Fin d) ℝ), IsUnit W.det → ∀ C : ℝ, 0 < C →
      ∃ a₁ : ℝ≥0∞, a₁ < 1 ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        ∀ R ≥ R0,
          (∀ r ≥ R0, r < R → ChildData S a ha Cv (Pstar d) Kc r) →
          (∀ m ≤ 4*R^2, SpliceStage S ν m ∧ GreenBound S a ha C m) →
          ChildData S a ha Cv (Pstar d) Kc R

end ORRW.ManuscriptGeometry
