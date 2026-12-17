import ObservedRowConditioning
import ControllerWindowPredicates

/-! Concrete strict-before-cap tests for the controller observing consumed rows. -/
open MeasureTheory Set
open scoped ENNReal Classical
namespace ORRW.ObservedRowController
open ORRW.ChildRestriction ORRW.InfiniteControllerWindows ORRW.Theorem11.ProposalArrays
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.Theorem11.Coupling
variable {G I L Ξ : Type*} [NormedAddCommGroup G] [MeasurableSpace Ξ] [MeasurableSpace L]
  [Countable (St G I)] [Countable (Rows I L)] [MeasurableSingletonClass (Rows I L)]

theorem restricted_child_failure_concreteR {Ω : Type*} [MeasurableSpace Ω]
    (S : Streams Ω I L Ξ) (M : SetupR G I L Ξ) (hpc : PcRLvl M) (s₀ : St G I) (H n : ℕ)
    (hn : H ≤ n) (ρ₀ : ℕ → Rows I L) (C : Conc G) (hM : 1 ≤ C.M) (q : ℝ)
    (hq : ∀ A : ChildPolicy (childTest (Conditioning.entrySetup M) (recTest (fun xs => flConc C xs ∧ ¬ cpConc C xs))
        (recTest (cpConc C))) n (s₀, []),
      (iid S.ν n).real {w | childPolicyFails A w} ≤ q)
    {F : Set Ω} (hF : MeasurableSet[MeasurableSpace.comap S.xData inferInstance] F) :
    S.P (F ∩ {ω | horizonFail C.S
        (recW C (interiorBeforeR M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H))
        (interiorBeforeR M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H).length ()})
      ≤ ENNReal.ofReal q * S.P F := by
  have h := Conditioning.restricted_child_failure_before_capR S M hpc s₀ H n hn ρ₀ (flConc C) (cpConc C) q hq hF
  have e : {ω | BeforeCapFail (flConc C) (cpConc C)
        (interiorBeforeR M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H)} =
      {ω | horizonFail C.S
        (recW C (interiorBeforeR M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H))
        (interiorBeforeR M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H).length ()} := by
    ext ω
    exact beforeCapFail_iff_horizonFail C _ hM
  rw [e] at h
  exact h

#print axioms restricted_child_failure_concreteR
end ORRW.ObservedRowController
