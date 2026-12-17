import GreenAnnulusLaw
import PeriodicFreshGreen

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock
universe uBM
variable {d : ℕ} {I : Type*}
/-- The periodic fresh Green and transience theorem, with the stopped annulus law
discharged on every coupling space. -/
theorem periodic_fresh_green_of_realization {F : Type*} [Fintype I] [DecidableEq I] [Fintype F]
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (a₀ : ℝ≥0∞) (b₀ : ℕ),
      2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ ∀ b ≥ b₀, ∀ A : ℝ, 153600 ≤ A → ∃ K : ℝ, 0 < K ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        let μ := Measure.infinitePi (fun _ : ℕ => ν)
        (∀ m, SpliceStage S ν m) →
        (∀ n j, 100*(greenScale b j)^2 < n →
          EntranceFailureFam S a ha A 1 (fun i x => recordedFailure S i x (greenCap A)) n (greenScale b j)) →
        (∀ n, b ≤ greenTopLevel n → 100*(2^greenTopLevel n)^2 < n →
          StandardRealizationAt.{uBM,_,_} I (Fin (2*Γ.Δ)) n) →
        (∀ n, GreenBound Γ.table a ha K n) ∧
        (∀ v x, (∑' m, μ {ω | (freshJumpVertex Γ.table v ω m).1=x}) ≤ ENNReal.ofReal (K/(1+‖x-v.1‖)^2)) ∧
        ∀ v, ∀ᵐ ω ∂μ, ∀ z, {m | freshJumpVertex Γ.table v ω m=z}.Finite := by
  obtain ⟨W,inv,a₀,b₀,half,lt,chooseK⟩ :=
    periodic_fresh_green_and_transience.{uBM,_,_} Γ G hd connected undirected
  refine ⟨W,inv,a₀,b₀,half,lt,?_⟩
  intro b hb A hA
  obtain ⟨K,hK,h⟩ := chooseK b hb A hA
  refine ⟨K,hK,?_⟩
  intro a ha aa S ν μ stages entrances realization
  exact h a ha aa stages entrances (fun n bt sq =>
    greenBrownianInput_of_realization (by omega : 3 ≤ d) (realization n bt sq))

#print axioms periodic_fresh_green_of_realization
end ORRW.Theorem11.Coupling
