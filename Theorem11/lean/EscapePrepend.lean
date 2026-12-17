import EscapePrefixTail
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter Metric

def TangentPrefix (d l : ℕ) (a : ℝ) : Prop :=
  ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
    (z y : Cell d), dist y z ≤ 3*l → ∀ n : ℕ,
    ∀ H : Set (Fin (n+1) → Cell d), MeasurableSet H →
      ENNReal.ofReal (a * ((l:ℝ)^d)⁻¹) *
        (∫⁻ x in closedBall z (2*l), B.law (gridFrom B x 0 n ⁻¹' H) ∂volume) ≤
      B.law (stayInside B y (closedBall z (6*l)) (l^2) ∩ (gridFrom B y (l^2) n ⁻¹' H))

/-- A uniform comparison for every measurable continuation, at the same
constant for all horizons, starting points and allowed rates. -/
theorem prepended_escape_comparison (hd : 1 ≤ d) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ l : ℕ in atTop, TangentPrefix d l a := by
  obtain ⟨a,ha,law⟩ := tangent_prefix_law hd
  refine ⟨a,ha,?_⟩
  filter_upwards [law] with l low
  intro Ξ _ B z y hy n H mH
  rw [tangent_prefix_tail B z y l n mH]
  have h := lintegral_mono' (low Ξ B z y hy)
    (le_refl (fun x => B.law (gridFrom B x 0 n ⁻¹' H)))
  rw [lintegral_smul_measure,smul_eq_mul] at h
  exact h

/-- A test written in reverse order, evaluated on the tail after the prefix. -/
def backwardsTest (n : ℕ) (D : Set (Fin (n+1) → Cell d)) :=
  (fun x : Fin (n+1) → Cell d => fun i : Fin (n+1) => x ⟨n-i.val,by omega⟩) ⁻¹' D

theorem backwardsTest_measurable (n : ℕ) {D : Set (Fin (n+1) → Cell d)}
    (mD : MeasurableSet D) : MeasurableSet (backwardsTest n D) :=
  (measurable_pi_lambda _ fun _ => measurable_pi_apply _) mD
end ORRW.Theorem11.Coupling
