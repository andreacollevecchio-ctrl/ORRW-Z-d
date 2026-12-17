import PeriodicCommonJumpRate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock ORRW.ControllerWindowPredicates

/-- The child-policy induction gives both the marked Green estimate and a
common fresh jump rate, throughout the same reinforcement interval. -/
theorem periodic_marked_green_and_clock_of_child_step {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table) (lat : LatticeTable Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j)
    (A Cv Kc : ℝ) (hA : 153600 ≤ A) (hAC : A ≤ Cv) (hKc : 0 ≤ Kc) (R0 : ℕ)
    (near : ∀ (W : Matrix (Fin d) (Fin d) ℝ), IsUnit W.det → ∀ C : ℝ, 0 < C →
      ∃ a₁ : ℝ≥0∞, a₁ < 1 ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        ∀ R ≥ R0,
          (∀ r ≥ R0, r < R → ChildData S a ha Cv (Pstar d) Kc r) →
          (∀ m ≤ 4*R^2, SpliceStage S ν m ∧ GreenBound S a ha C m) →
          ChildData S a ha Cv (Pstar d) Kc R) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (b₀ : ℕ), ∀ b ≥ b₀,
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
  obtain ⟨W,inv,B,assemble⟩ := periodic_marked_green_of_child_step_near Γ G hd connected lat
    undirected A Cv Kc hA hAC hKc R0 near
  refine ⟨W,inv,B,?_⟩
  intro b hb
  obtain ⟨C,K,c,hC,hK,half,lt,close⟩ := assemble b hb
  obtain ⟨u,_,hu,clock⟩ := periodic_common_rate_of_child Γ G lat (by omega) W inv C Cv Kc
    hC.le (by linarith) (by linarith) R0
  obtain ⟨v,hv,step⟩ := near W inv C hC
  refine ⟨C,K,max c (max u v),hC,hK,half.trans (le_max_left ..),max_lt lt (max_lt hu hv),?_⟩
  intro a ha weak S ν μ
  have hc := (le_max_left ..).trans weak
  have huv := (le_max_right ..).trans weak
  obtain ⟨all,green,transient⟩ := close a ha hc
  have recstep := step a ha ((le_max_right ..).trans huv)
  have child (R : ℕ) : R0 ≤ R → ChildData S a ha Cv (Pstar d) Kc R := by
    induction R using Nat.strong_induction_on with
    | h R ih =>
      intro hr
      exact recstep R hr (fun r r0 ltR => ih r ltR r0)
        (fun m _ => ⟨(all m).1,(all m).2.1⟩)
  exact ⟨all,clock a ha ((le_max_left ..).trans huv) (fun n => (all n).2.1) child,green,transient⟩

#print axioms periodic_marked_green_and_clock_of_child_step
end ORRW.Theorem11.Coupling
