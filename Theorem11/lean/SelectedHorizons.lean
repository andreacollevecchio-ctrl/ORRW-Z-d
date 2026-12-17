import SelectedGreenStage
import PeriodicGreenAndClock
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock ORRW.ControllerWindowPredicates

/-- Supply the normalized coordinate witness only once, before the Green constant.
All finite-radius child induction has already taken place inside the controller. -/
def SelectedChild {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L) (o : I) : Prop :=
  ∃ W : Matrix (Fin d) (Fin d) ℝ, IsUnit W.det ∧
  let S := changeCoordinates W T
  ∃ u n, u < 1 ∧ InitialSpectrum S o u n ∧
  ∃ (Cv Kc : ℝ) (R0 : ℕ), 153600 ≤ Cv ∧ 0 ≤ Kc ∧
  ∀ C : ℝ, 0 < C → ∃ v : ℝ≥0∞, v < 1 ∧
  ∀ (a : ℝ≥0∞) (ha : a ≤ 1), v ≤ a →
    let ν := tickLaw I L a ha
    ∀ R ≥ R0, (∀ j ≤ 4*R^2, SpliceStage S ν j ∧ GreenBound S a ha C j) →
      ChildData S a ha Cv (Pstar d) Kc R

/-- Close the simultaneous splice and Green induction, and recover all child
bounds in the same coordinates for the clock and variance arguments. -/
theorem selected_all_horizons {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (lat : LatticeTable Γ.table)
    (input : SelectedChild Γ.table G.root) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (Cv Kc : ℝ) (R0 : ℕ),
    153600 ≤ Cv ∧ 0 ≤ Kc ∧
    ∃ (C Kgreen : ℝ) (a₀ : ℝ≥0∞), 0 < C ∧ 0 < Kgreen ∧ 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        let μ := Measure.infinitePi (fun _ : ℕ => ν)
        (∀ n, SpliceStage S ν n ∧ GreenBound S a ha C n ∧ GreenBound Γ.table a ha Kgreen n) ∧
        (∀ R ≥ R0, ChildData S a ha Cv (Pstar d) Kc R) ∧
        (∀ (v : Cell d × I) (H : Marks (Cell d) I) x,
          (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
            ENNReal.ofReal ((a.toReal^H.card)⁻¹*Kgreen/(1+‖x-v.1‖)^2)) ∧
        ∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite := by
  obtain ⟨W,inv,u,n,ltu,spec,Cv,Kc,R0,hCv,hKc,near⟩ := input
  obtain ⟨B,assemble⟩ := selected_green_data Γ G hd lat W inv u n ltu spec 153600 Cv Kc
    le_rfl hCv hKc R0
  obtain ⟨C,K,c,hC,hK,half,lt,close⟩ := assemble B le_rfl
  obtain ⟨v,hv,step⟩ := near C hC
  refine ⟨W,inv,Cv,Kc,R0,hCv,hKc,C,K,max c v,hC,hK,half.trans (le_max_left ..),max_lt lt hv,?_⟩
  intro a ha weak S ν μ
  have child := step a ha ((le_max_right ..).trans weak)
  obtain ⟨all,green,transient⟩ := close a ha ((le_max_left ..).trans weak)
    (fun _ prev r ge high => child r ge (fun m hm => prev m (by omega)))
  exact ⟨all,fun R hr => child R hr (fun j _ => ⟨(all j).1,(all j).2.1⟩),green,transient⟩

/-- Use the same coordinate witness for the common jump rate. -/
theorem selected_green_and_clock {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (lat : LatticeTable Γ.table)
    (input : SelectedChild Γ.table G.root) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det),
    ∃ (C Kgreen : ℝ) (a₀ : ℝ≥0∞), 0 < C ∧ 0 < Kgreen ∧ 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        let μ := Measure.infinitePi (fun _ : ℕ => ν)
        (∀ n, SpliceStage S ν n ∧ GreenBound S a ha C n ∧ GreenBound Γ.table a ha Kgreen n) ∧
        (∃ θ : ℝ, a.toReal/(2*Γ.Δ:ℕ) ≤ θ ∧ θ ≤ 1/2 ∧ CommonJumpRate Γ.table ν θ) ∧
        (∀ (v : Cell d × I) (H : Marks (Cell d) I) x,
          (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
            ENNReal.ofReal ((a.toReal^H.card)⁻¹*Kgreen/(1+‖x-v.1‖)^2)) ∧
        ∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite := by
  obtain ⟨W,inv,Cv,Kc,R0,hCv,hKc,C,K,c,hC,hK,half,lt,close⟩ :=
    selected_all_horizons Γ G hd lat input
  obtain ⟨u,_,hu,clock⟩ := periodic_common_rate_of_child Γ G lat (by omega) W inv C Cv Kc
    hC.le (by linarith) (by linarith) R0
  refine ⟨W,inv,C,K,max c u,hC,hK,half.trans (le_max_left ..),max_lt lt hu,?_⟩
  intro a ha weak S ν μ
  obtain ⟨all,child,green,transient⟩ := close a ha ((le_max_left ..).trans weak)
  exact ⟨all,clock a ha ((le_max_right ..).trans weak) (fun n => (all n).2.1) child,green,transient⟩

end ORRW.Theorem11.Coupling
