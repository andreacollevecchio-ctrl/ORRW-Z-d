import NearestPositiveClock
import PeriodicGreenAndClock

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.BrownianCovarianceContinuity
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ} [NeZero d]
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

theorem direction_graph_connected (d : ℕ) [NeZero d] :
    LatticeConnected (directionGraph (cellEmbedding d) (cellEmbedding_injective d)).table := by
  obtain ⟨f,same⟩ := periodic_direction_labels (cellEmbedding d) (cellEmbedding_injective d)
  intro x y
  apply (direction_lattice_connected d x y).mono
  rintro ⟨u,⟨⟩⟩ ⟨v,⟨⟩⟩ ⟨j,step⟩
  exact ⟨f (j,true),(same _).trans step⟩

theorem direction_graph_undirected (e : Zd d →+ Cell d) (inj : Function.Injective e) :
    ∀ i x j, (x,j) ∈ (directionGraph e inj).nbr i → (-x,i) ∈ (directionGraph e inj).nbr j := by
  rintro ⟨⟩ x ⟨⟩ mem
  obtain ⟨⟨j,b⟩,_,h⟩ := Finset.mem_image.mp mem
  have cell : e (stepVec (j,b))=x := congrArg Prod.fst h
  have opposite : stepVec (j,!b) = -stepVec (j,b) := by
    funext i;cases b <;> by_cases h : i=j <;> simp [stepVec,h]
  exact Finset.mem_image.mpr ⟨(j,!b),Finset.mem_univ _,Prod.ext (by simp [opposite,cell]) rfl⟩

/-- For the actual nearest-neighbour lattice, one child-induction step supplies
the Green bound, transience, both clock laws and the quantitative variance
estimate. A signed proposal functional limit identifies the jump covariance. -/
theorem nearest_green_clock_variance_of_child_step (hd : 4≤d)
    (A Cv Kc : ℝ) (hA : 153600 ≤ A) (hAC : A ≤ Cv) (hKc : 0 ≤ Kc) (R0 : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    (∀ W : Matrix (Fin d) (Fin d) ℝ, IsUnit W.det → ∀ C : ℝ, 0<C →
      ∃ a₁ : ℝ≥0∞, a₁<1 ∧ ∀ a (ha : a≤1), a₁≤a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw Unit (Fin (2*Γ.Δ)) a ha
        ∀ R ≥ R0, (∀ r ≥ R0, r<R → ChildData S a ha Cv (Pstar d) Kc r) →
          (∀ m≤4*R^2, SpliceStage S ν m ∧ GreenBound S a ha C m) → ChildData S a ha Cv (Pstar d) Kc R) →
    ∃ (a₀ : ℝ≥0∞) (K D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0<K ∧ 0≤D ∧ ∀ a (ha : a≤1), a₀≤a →
      let ν := tickLaw Unit (Fin (2*Γ.Δ)) a ha
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × Unit) (H : Marks (Cell d) Unit) x,
        (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
          ENNReal.ofReal ((a.toReal^H.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite) ∧
      ∃ q θ : ℝ, 0<θ ∧ θ≤1 ∧ CommonJumpRate Γ.table ν (θ/2) ∧
        CommonJumpRate (latticeTable d) (tickLaw Unit (Dir d) a ha) θ ∧
        0.9/d≤q ∧ q≤1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        (∀ (n : ℕ) (i : Fin d), 1≤n → |variance d a ha n i-n*q|≤D*(n:ℝ)^(0.56:ℝ)) ∧
        ∀ (H : ℝ) (hH : 0<H) (hθ : 0<θ) (fit : 1/θ<H) (V : Matrix (Fin d) (Fin d) ℝ),
          V.PosSemidef → Tendsto (signedProposalPolygonLaw a ha H) atTop (𝓝 (jumpBrownianLaw H hH V)) →
          Tendsto (jumpPolygonLaw a ha) atTop (𝓝 (clockBrownianLaw H θ hH hθ fit.le V)) ∧ θ⁻¹ • V=q • 1 := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  intro near
  obtain ⟨geom⟩ := direction_clock_geometry (cellEmbedding d) (cellEmbedding_injective d)
  obtain ⟨W,inv,B,assemble⟩ := periodic_marked_green_of_child_step_near Γ geom hd (direction_graph_connected d)
    (direction_graph_lattice d) (direction_graph_undirected (cellEmbedding d) (cellEmbedding_injective d))
    A Cv Kc hA hAC hKc R0 near
  obtain ⟨C,K,p,hC,hK,half,lt,go⟩ := assemble B le_rfl
  obtain ⟨u,hu,step⟩ := near W inv C hC
  obtain ⟨v,D,_,hv,D0,var⟩ := nearest_variance_identifies_clock_covariance W inv C Cv Kc hC.le
    (by linarith) (by linarith) R0
  obtain ⟨w,_,hw,rate⟩ := signed_clock_of_periodic W inv C Cv Kc hC.le (by linarith) (by linarith) R0
  refine ⟨max (max p u) (max v w),K,D,half.trans ((le_max_left ..).trans (le_max_left ..)),
    max_lt (max_lt lt hu) (max_lt hv hw),hK,D0,?_⟩
  intro a ha weak ν μ
  have first := (le_max_left ..).trans weak
  have second := (le_max_right ..).trans weak
  obtain ⟨all,green,transient⟩ := go a ha ((le_max_left ..).trans first)
  let S := changeCoordinates W Γ.table
  have recstep := step a ha ((le_max_right ..).trans first)
  have child (R : ℕ) : R0≤R → ChildData S a ha Cv (Pstar d) Kc R := by
    induction R using Nat.strong_induction_on with
    | h R ih =>
      intro r0
      exact recstep R r0 (fun r hr ltR => ih r ltR hr) (fun m _ => ⟨(all m).1,(all m).2.1⟩)
  obtain ⟨t,t0,hi,padded,signed⟩ := rate a ha ((le_max_right ..).trans second) (fun n => (all n).2.1) child
  obtain ⟨q,l,h,one,err,conv⟩ := var a ha ((le_max_left ..).trans second) (fun n => (all n).2.1) child
  refine ⟨green,transient,q,2*t,by positivity,by linarith,?_,signed,l,h,one,err,?_⟩
  · rwa [show 2*t/2=t by ring]
  · intro H hH hθ fit V psd
    exact conv H (2*t) hH hθ fit V psd (signed.2.mono fun _ x => (x ()).1)

#print axioms direction_graph_connected
#print axioms direction_graph_undirected
#print axioms nearest_green_clock_variance_of_child_step
end ORRW.FreshLatticeSymmetry.NN
