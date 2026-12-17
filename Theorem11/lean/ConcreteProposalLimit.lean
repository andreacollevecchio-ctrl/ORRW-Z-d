import ConcreteProposalCoupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology Matrix
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ClippedJumpClock ORRW.JumpClockTimeChange
open ORRW.BrownianCovarianceContinuity ORRW.FreshLatticeSymmetry.NN
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L}
local notation "Paths" H:arg => C(Interval H, Fin d → ℝ)
local instance (H : ℝ) : MeasurableSpace (Paths H) := borel _
local instance (H : ℝ) : BorelSpace (Paths H) := ⟨rfl⟩

theorem proposal_polygon_limit_of_splices (G : Geometry F T) {a : ℝ≥0∞} (ha : a≤1)
    (half : 2⁻¹≤a) (splice : ∀ m, Splices T (tickLaw I L a ha) m)
    {Q : Matrix (Fin d) (Fin d) ℝ} (pos : Q.PosSemidef)
    (conv : Tendsto (horizonMatrix T (tickLaw I L a ha) G.root) atTop (𝓝 Q))
    (i : I) (H : ℝ) (hH : 0<H) :
    Tendsto (proposalPolygonLaw T i (tickLaw I L a ha) H) atTop (𝓝 (jumpBrownianLaw H hH Q)) := by
  let m (n : ℕ) := ⌈(n:ℝ)*H⌉₊
  let ν := tickLaw I L a ha
  let A (n : ℕ) := horizonMatrix T ν G.root (m n)
  let B (n : ℕ) := jumpBrownianLaw H hH (A n)
  let Y (n : ℕ) := proposalPolygonLaw T i ν H n
  let E (n : ℕ) : Set (Paths H × Paths H) := {p | (m n:ℝ)^(0.49:ℝ)/Real.sqrt n < dist p.1 p.2}
  obtain ⟨N,hN⟩ := eventually_atTop.1 (concrete_proposal_path_coupling G H hH)
  have couplings (n : ℕ) : ∃ π : Measure (Paths H × Paths H), IsProbabilityMeasure π ∧
      π.map Prod.fst = (B n : Measure _) ∧ π.map Prod.snd = (Y n : Measure _) ∧
      (N≤n → π.real (E n) ≤ (m n:ℝ)^(-(15:ℝ))) := by
    by_cases hn : N≤n
    · obtain ⟨π,prob,b,y,tail⟩ := hN n hn a ha half (splice (m n)) i
      exact ⟨π,prob,b,y,fun _ => tail⟩
    · exact ⟨((B n : Measure _).prod (Y n : Measure _)),inferInstance,by simp,by simp,fun h => (hn h).elim⟩
  choose π prob b y tail using couplings
  letI (n : ℕ) : IsProbabilityMeasure (π n) := prob n
  have bm (n) : lawOf (π n) measurable_fst = B n := Subtype.ext (b n)
  have ym (n) : lawOf (π n) measurable_snd = Y n := Subtype.ext (y n)
  have bc : Tendsto B atTop (𝓝 (jumpBrownianLaw H hH Q)) :=
    jumpBrownianLaw_tendsto hH (conv.comp (ceil_tendsto hH)) (fun n => horizonMatrix_psd T ν G.root (m n)) pos
  apply (weak_limit_of_proposal_coupling π (fun _ => Prod.fst) (fun _ => Prod.snd)
    (fun _ => measurable_fst) (fun _ => measurable_snd) _ (bc.congr (fun n => (bm n).symm))
    H hH ((eventually_ge_atTop N).mono tail)).congr ym

/-- One splice family gives a single proposal covariance for every fresh
starting type and every positive compact horizon. -/
theorem proposal_polygon_limit_of_stages (G : Geometry F T) {a : ℝ≥0∞} (ha : a≤1)
    (half : 2⁻¹≤a) (stages : ∀ m, SpliceStage T (tickLaw I L a ha) m) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosSemidef ∧
      Tendsto (horizonMatrix T (tickLaw I L a ha) G.root) atTop (𝓝 Q) ∧
      ∀ (i : I) (H : ℝ) (hH : 0<H), Tendsto (proposalPolygonLaw T i (tickLaw I L a ha) H)
        atTop (𝓝 (jumpBrownianLaw H hH Q)) := by
  obtain ⟨_,_,all⟩ := horizon_covariance_limit_of_stages G
  obtain ⟨Q,sym,conv,_⟩ := all a ha half stages
  have psd : Q.PosSemidef := by
    refine ⟨sym,fun x => ?_⟩
    have hf : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => dotProduct (star x) (M *ᵥ x) :=
      continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact ge_of_tendsto (hf.continuousAt.tendsto.comp conv)
      (Eventually.of_forall fun n => (horizonMatrix_psd _ _ _ n).2 x)
  exact ⟨Q,psd,conv,proposal_polygon_limit_of_splices G ha half (fun m => splices_of_stages _ _ m
    fun j _ => stages j) psd conv⟩

end ORRW.Theorem11.Coupling
