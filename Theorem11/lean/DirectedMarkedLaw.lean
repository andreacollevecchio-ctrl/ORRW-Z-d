import DirectedPadding
import DirectedInternalRun
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}
local notation "Row" => Rows I L
variable {T : Table (Cell d) I L} {i : I} {R N : ℕ} {x : Cell d} {C : Conc (Cell d)}
local notation "M" => (N+1+(hScale (R:ℝ)+1))
local notation "Word" => Fin M → Row

def entranceFlight (P : CoverPolicy T i R N x C) (k m : ℕ) (b : ℝ) (v : Cell d) :
    Set (Word) :=
  {w | (∀ j ≤ m, k+j ≤ M → dist (absoluteCell P w (k+j)) (absoluteCell P w k) ≤ 3*b/2) ∧
    (k+m ≤ M → dist (absoluteCell P w (k+m)) (absoluteCell P w k + v) ≤ b/16)}

theorem flight_of_agreement (P : CoverPolicy T i R N x C) (k m : ℕ)
    (b J r : ℝ) (room : 3*b/2 + J < r) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J) (v : Cell d)
    (w : Word) (u : Fin m → Row) :
    let s := (policyAt P ((List.ofFn w).take k)).1
    let D := Metric.ball s.1 r
    let H := (internalState D s).2.2
    D ⊆ Metric.closedBall x (4*(R:ℝ)) →
    u ∈ tubeEvent T s.2.1 m b v ∩ retryJointAgreement T s.2.1 H H m →
    (∀ j ≤ m, k+j ≤ M → (List.ofFn u).take j = ((List.ofFn w).drop k).take j) →
    w ∈ entranceFlight P k m b v := by
  intro s D H sub ok agree
  have follow := tube_follows_policy P ((List.ofFn w).take k) b J r room hj step v u sub ok
  have eq (j : ℕ) (jm : j ≤ m) (fits : k+j ≤ M) :
      absoluteCell P w (k+j) = absoluteCell P w k + pos T s.2.1 (List.ofFn u) j := by
    have e := follow j jm
    rw [agree j jm fits,← List.take_add] at e
    exact e
  constructor
  · intro j jm fits
    rw [eq j jm fits,dist_eq_norm,add_sub_cancel_left]
    exact ok.1.1 j jm
  · intro fits
    rw [eq m le_rfl fits,dist_add_left]
    exact ok.1.2

set_option maxHeartbeats 1000000 in
/-- Apply safe-row reweighting to the tube, given just the observed prefix.
The restricted marking is centered at the site at time σ, including that site. -/
theorem marked_entrance [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (hold : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (P : CoverPolicy T i R N x C) (σ : (Word) → ℕ) (stop : ProposalStoppingRule σ)
    (w : Word) (fit : σ w ≤ M) (m : ℕ) (V : Conc (Cell d))
    (rel : Relaxed V (through P w (σ w)) (σ w))
    (child : Metric.ball (absoluteCell P w (σ w)) (V.rho*V.S.R) ⊆ Metric.closedBall x (4*(R:ℝ)))
    (b J : ℝ) (room : 3*b/2 + J < V.rho*V.S.R) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J) (v : Cell d)
    (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 1/2 ≤ a.toReal)
    (Cg p price : ℝ) (cg : 0 ≤ Cg) (pp : 0 < p)
    (green : GreenBound T a ha Cg m)
    (cost : ∀ s : ℝ, s ≤ V.K*Real.log V.S.R →
      price ≤ p*Real.exp (-(2*(1-a.toReal)*Cg*s/p))) :
    let ν := tickLaw I L a ha
    (∀ j : I, p ≤ (words ν m).real (tubeEvent T j m b v)) →
    words ν M (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0 →
    price ≤ (cond (words ν M) (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w})).real
      (entranceFlight P (σ w) m b v) := by
  intro ν fresh positive
  let s := (policyAt P ((List.ofFn w).take (σ w))).1
  let D := Metric.ball s.1 (V.rho*V.S.R)
  let H := (internalState D s).2.2
  obtain ⟨A,marks,weight⟩ := local_mark_support P w (σ w) fit V rel child
  have joint := retryOneAttempt T noLoop a ha weak hold s.2.1 A H H marks marks m Cg p cg pp
    (fun y _ => green_of_greenBound T a ha Cg m green s.2.1 y)
    (tubeEvent T s.2.1 m b v) (tube_known T s.2.1 m b v) (fresh _)
  refine (cost (retryPotential A) weight).trans (joint.trans
    (entrance_suffix ν σ stop w fit positive _ _ ?_))
  intro w' he u good part
  have eq := (atom_take_eq σ (w:=w) (v:=w') he).2
  have sd : (policyAt P ((List.ofFn w').take (σ w))).1 = s := by rw [eq]
  apply flight_of_agreement P (σ w) m b J (V.rho*V.S.R) room hj step v w' u _ _ part
  · rw [sd]; exact child
  · rw [sd]; exact good
end OuterEntrance
end ORRW.Theorem11.Coupling
