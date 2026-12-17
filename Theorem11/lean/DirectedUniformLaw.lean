import DirectedMarkedLaw
import DirectedScales
import ObservedNetSupply
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}
local notation "Row" => Rows I L
variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Common bound for every observed restart at local scale r, with arbitrary
target direction fixed on each history. Its assertion concerns the physical word. -/
def FlightLaw (f : Family d) (T : Table (Cell d) I L) (ν : Measure Row)
    (R r : ℕ) : Prop :=
  let b := (r:ℝ)^(0.999:ℝ)
  let m := ⌈b^2⌉₊
  ∀ (i : I) (N : ℕ) (x : Cell d) (P : CoverPolicy T i R N x (f.tests R x)),
  let M := N+1+(hScale (R:ℝ)+1)
  ∀ (σ : (Fin M → Row) → ℕ), ProposalStoppingRule σ →
  ∀ w, σ w ≤ M → Relaxed (f.tests r x) (through P w (σ w)) (σ w) →
    dist (absoluteCell P w (σ w)) x ≤ 3*R →
    words ν M (histAtom σ w) ≠ 0 → ∀ v : Cell d, ‖v‖ = b →
    (r:ℝ)^(-0.0001:ℝ) ≤
      (cond (words ν M) (histAtom σ w)).real (entranceFlight P (σ w) m b v)

set_option maxHeartbeats 1200000 in
theorem uniform_flight [Fintype F] (hd : 1 ≤ d) (f : Family d)
    {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (hold : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ G.step)
    (Cg : ℝ) (cg : 0 ≤ Cg) :
    ∃ a₀ : ℝ, 1/2 ≤ a₀ ∧ a₀ < 1 ∧ ∀ᶠ r : ℕ in atTop,
    ∀ R ≥ r, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a.toReal →
    let ν := tickLaw I L a ha
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤ (horizonForm T ν G.root (4*R^2) u : ℝ) ∧
      (horizonForm T ν G.root (4*R^2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
      FlightLaw f T ν R r := by
  obtain ⟨m₀,tube⟩ := fresh_directed_tube hd G
  obtain ⟨a₀,half,lt,pay⟩ := directed_price (directedP d) f.K Cg (directedP_pos d) cg
  refine ⟨a₀,half,lt,?_⟩
  filter_upwards [pay,entrance_sizes d m₀ G.step G.step_nonneg] with r cost size
  intro R sr a ha low ν stages spec
  unfold FlightLaw
  intro b m i N x P M σ stop w fit rel parent positive v hv
  have weak : 2⁻¹ ≤ a := by
    apply (ENNReal.toReal_le_toReal (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top ha)).mp
    simpa using half.trans low
  have high : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  obtain ⟨big,up,nm,mn,n0,nb,bn,err,loss⟩ := size.fit
  have h : m ≤ 4*R^2 := up.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sr 2))
  have child : Metric.ball (absoluteCell P w (σ w)) ((f.tests r x).rho*(f.tests r x).S.R)
      ⊆ Metric.closedBall x (4*(R:ℝ)) := by
    intro y hy
    change dist y (absoluteCell P w (σ w)) < (1/100:ℝ)*r at hy
    apply Metric.mem_closedBall.mpr
    have le : (r:ℝ) ≤ R := by exact_mod_cast sr
    linarith only [hy,le,parent,dist_triangle y (absoluteCell P w (σ w)) x,Nat.cast_nonneg (α:=ℝ) r]
  exact marked_entrance noLoop hold P σ stop w fit m (f.tests r x) rel child b G.step
    size.room G.step_nonneg step v a ha (half.trans low) Cg (directedP d) _ cg
    (directedP_pos d) (stages m h).2 (cost _ low high)
    (fun j => tube a ha weak (4*R^2) m ⌊b⌋₊ b j v hv big h nm mn n0 nb bn err loss
      (splices_of_stages T ν _ (fun j hj => (stages j hj).1)) spec) positive
end OuterEntrance
end ORRW.Theorem11.Coupling
