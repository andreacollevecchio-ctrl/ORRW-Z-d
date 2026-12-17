import GenuineJumpGreen
import PeriodicEdgeReversal

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock
variable {d : ℕ} {I L : Type*}

/-- The vertex of the fresh periodic proposal walk at its m-th genuine jump, with m=0
the starting vertex. The count and vertex use the same stream and initial state. -/
noncomputable def freshJumpVertex (T : Table (Cell d) I L) (v : Cell d × I)
    (ω : ℕ → Rows I L) (m : ℕ) : Cell d × I :=
  let rows := fun t => List.ofFn (fun j : Fin t => ω j)
  let C := fun t => (jumpCount T (v.1,v.2,∅) (rows t) : ℝ)
  vertex (run T (v.1,v.2,∅) (rows (invClock C m)))

private theorem visits_of_jump_series [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (K : ℝ) (v : Cell d × I)
    (bound : ∀ x : Cell d, (∑' m, (Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha))
      {ω | (freshJumpVertex T v ω m).1=x}) ≤ ENNReal.ofReal (K/(1+‖x-v.1‖)^2)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha),
      ∀ z : Cell d × I, {m | freshJumpVertex T v ω m=z}.Finite := by
  let μ := Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha)
  have atWord (p : List (Rows I L)) : ∀ᵐ ω ∂μ,
      {m | (freshJumpVertex T v ω m).1=(run T (v.1,v.2,∅) p).1}.Finite :=
    ae_finite_setOf_mem (μ := μ) (s := fun m => {ω | (freshJumpVertex T v ω m).1 = _})
      ((bound (run T (v.1,v.2,∅) p).1).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_all_iff.mpr atWord] with ω allWords
  intro z
  by_cases hz : ∃ m, freshJumpVertex T v ω m=z
  · obtain ⟨m,rfl⟩ := hz
    exact (allWords _).subset (fun _ hit => congrArg Prod.fst hit)
  · exact Set.finite_empty.subset fun _ hit => hz.elim ⟨_,hit⟩

universe uBM
/-- The fresh Green and transience clauses on the actual periodically labelled graph.
A graph-wide choice of reinforcement cutoff and Green constant precedes the starting
vertex and cell. The remaining controller and Brownian hypotheses are explicit. -/
theorem periodic_fresh_green_and_transience {F : Type*} [Fintype I] [DecidableEq I] [Fintype F]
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
          GreenBrownianInput.{uBM,_,_} d I (Fin (2*Γ.Δ)) n) →
        (∀ n, GreenBound Γ.table a ha K n) ∧
        (∀ v x, (∑' m, μ {ω | (freshJumpVertex Γ.table v ω m).1=x}) ≤ ENNReal.ofReal (K/(1+‖x-v.1‖)^2)) ∧
        ∀ v, ∀ᵐ ω ∂μ, ∀ z, {m | freshJumpVertex Γ.table v ω m=z}.Finite := by
  obtain ⟨rev,rt,rd⟩ := periodic_reverse_labels Γ undirected
  obtain ⟨W,inv,a₀,b₀,half,lt,chooseK⟩ :=
    periodicGreen_of_splices_entrances_brownian.{uBM,_,_,_} G hd connected rev rt rd
  refine ⟨W,inv,a₀,b₀,half,lt,?_⟩
  intro b hb A hA
  obtain ⟨K,hK,h⟩ := chooseK b hb A hA
  refine ⟨K,hK,?_⟩
  intro a ha aa S ν μ stages entrances brownian
  have green n := h a ha aa n (fun m _ => stages m) (entrances n) (brownian n)
  have fresh (v : Cell d × I) (x : Cell d) :
      (∑' m, μ {ω | (freshJumpVertex Γ.table v ω m).1=x}) ≤ ENNReal.ofReal (K/(1+‖x-v.1‖)^2) :=
    freshJump_green_from_vertex Γ.table a ha K green v x
  exact ⟨green,fresh,fun v => visits_of_jump_series Γ.table a ha K v (fresh v)⟩

#print axioms periodic_fresh_green_and_transience
end ORRW.Theorem11.Coupling
