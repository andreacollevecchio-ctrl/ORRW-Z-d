import EscapeTrialScale
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
namespace OuterEntrance.Family
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
variable {I L : Type*}

/-- The scalar budget is produced with the requested comparison constants.
The fine and coarse weights use the same escape coefficient. -/
theorem trial_budget (hd : 4 ≤ d) (f : Family d) (s : TrialScalars)
    {e p q : ℝ} (ep : 0 < e) (hp : p ∈ Ioc (0:ℝ) 1) (hq : q ∈ Ioc (0:ℝ) 1)
    (fit : CountsFit f.g s e p q) (cv : 0 < f.Cv) (slack : spendFloor f.g ≤ f.Cv) :
    ∃ b : f.WeightConstants,
      b.c₀ = s.c₀ ∧ b.H = s.H ∧ b.C = s.C ∧ b.c = s.c ∧
      b.escape = (fun _ => e) ∧ b.factor = trialFactor f.g p q := by
  let g := trialFactor f.g p q
  have range (t : Option f.g.Tag) : g t ∈ Ioc (0:ℝ) 1 := by
    cases t
    · exact hp
    · exact hq
  have count (t : Option f.g.Tag) : trialCount d s e (g t) ≤ f.threshold t := by
    cases t
    · exact fit.1
    · exact fit.2
  have large (t) := (trialCount_spec d s e (g t) (count t)).2.1
  have margin (t) := (trialCount_spec d s e (g t) (count t)).2.2
  have lam : 0 < weightedTrialLambda s.H s.C s.c :=
    (weightedTrialLambda_spec s.H s.C s.c (by linarith [s.Cmin]) s.cpos).1
  have etaP := eta_pos (by omega : 1 ≤ d)
  have cp := s.c₀pos
  refine ⟨⟨s.c₀,s.H,s.C,s.c,fun _ => e,g,cv,cp,by linarith [s.slack,s.Apos],
    by linarith [s.Cmin],s.cpos,slack,?_,fun t => (range t).1.le,fun t => (range t).2,?_⟩,
    rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact fun t => sqrt_threshold (by positivity) ep (large t)
  · intro t
    have gp := (range t).1
    have pos : 0 < weightedTrialLambda s.H s.C s.c * eta d * (g t*(e/2)) := by positivity
    exact (sqrt_threshold (by positivity) pos (margin t)).trans_eq (by ring)

/-- Any larger visit-cap coefficient works as well. -/
theorem spendFloor_pos (g : Mesh d) : 0 < spendFloor g := by
  unfold spendFloor Pstar
  positivity
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
