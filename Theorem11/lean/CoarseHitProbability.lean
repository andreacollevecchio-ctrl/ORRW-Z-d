import CoarseMarkedContinuation
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

open ORRW.ControllerTriggers ORRW.InnerHitContinuation
namespace Family
variable {d : ℕ} {I L F : Type*} [MeasurableSpace L] (f : Family d)

variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSingletonClass L]

set_option maxHeartbeats 2500000 in
/-- The actual probability conclusion on the observed conditional history.
No support witness or selected future set is an input to this statement. -/
theorem coarse_continuation_probability (hd : 1 ≤ d) {T : Table (Cell d) I L}
    (G : Geometry F T) (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (lat : TableInLattice T f.e)
    (R0 : ℕ) (b : f.WeightConstants) (A₀ : ℝ) (par : FineEscapeParams)
    (c₀ : b.c₀ = 1/50) (half : b.factor none = 1/2) :
  ∀ C : ℝ, 0 < C → ∃ (v : ℝ≥0∞) (M : ℕ), v < 1 ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → v ≤ a →
      let ν := tickLaw I L a ha
      ∀ R ≥ M, let q := horizonForm T ν G.root (4*R^2)
        (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha C j) →
        (∀ j ≥ R0, j < R → ChildPolicyBounds T a ha (Pstar d) j (f.tests j)) →
        f.EntranceInputs T ν R G.step → RealizedRate q →
        ∀ (Ξ : Type) (_ : MeasurableSpace Ξ) (β : OccupationBrownian d Ξ),
          f.GateSupply q T ν R G.step A₀ β →
    ∀ n : ℕ, ∀ point : Cell d → Fin n → Cell d,
      (∀ a : Option f.g.Tag, ∀ x z : Cell d, dist z x = 16*(f.scale R a:ℝ) →
          ∃ j, dist (point x j) z ≤ (1/(f.scale R a:ℝ)^2)/2 ∧
            dist (point x j) x = 16*(f.scale R a:ℝ)) →
      ∀ m, 100*R^2 < m → ∀ (i : I) (x : Cell d) (M : ℕ), m+1 ≤ M →
      let N := M+R^2
      ∀ P : CoverPolicy T i R N x (f.tests R x), ∀ U : Finset (Cell d),
      f.Enumerates R x U →
      let supports := f.escapeSupportAt q R x par (U := U)
      ∀ l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2),
        l.1 = none → f.listReady P point l b supports →
        ∀ tm : f.Timing P point l A₀ b,
          let X := f.observedList P point l A₀ b tm
          let μ := iid ν (N+1+(hScale (R:ℝ)+1))
          ∀ j < Fintype.card (Terms l) * (f.test P U l.1).spend,
            let Z := f.observedInner P point l A₀ b tm j
            ∀ w, w ∈ Z.occurred → Z.hit w < X.kill w → μ (histAtom Z.hit w) ≠ 0 →
            ∀ a, X.label w (X.start j w) = some a →
              roundedWeight l a / 2 ≤ (cond μ (histAtom Z.hit w)).real Z.cont := by
  intro C cp
  obtain ⟨v,M,lt,go⟩ := f.coarse_continuation hd G noLoop holdHalf step lat R0 b A₀ par c₀ half C cp
  refine ⟨v,M,lt,?_⟩
  intro a ha low near ν R big q prior earlier entry realized Ξ ms β supply
    n point grid m high i x M₀ length N P U enum supports l tag ready tm X μ
    j hj Z w occ live nz t lab
  have leg := go a ha low near R big prior earlier entry realized Ξ ms β supply
    n point grid m high i x M₀ length P U enum l tag ready tm
  have listed : f.listReady P point l b
      (fun a F j z p => supports a F j z p ∧ ∀ k h, l.2.1 k = some h → h ∈ F) := by
    obtain ⟨lo,mass,F,sub,slots,clear,geo,weights⟩ := ready
    exact ⟨lo,mass,F,sub,slots,clear,geo,fun t => ⟨weights t,slots⟩⟩
  obtain ⟨F,z,sup,close,clear⟩ :=
    f.inner_location P point l A₀ b tm listed j w occ live lab
  have pay := f.escape_of_transfer P point l A₀ b tm ready μ β j w occ live nz _
    (leg j hj w occ live nz t lab F z sup close clear)
  have eq : f.scaledWeight l b t = roundedWeight l t / 2 := by
    unfold scaledWeight
    rw [tag,half]
    ring
  exact eq.ge.trans pay

end Family
end OuterEntrance
end ORRW.Theorem11.Coupling
