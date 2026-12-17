import SelectedParentInputs
import ControllerInductionStep

open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C)
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "Y" => policyPath T i R N c C P

/-- On a failing leaf the departure record is uncapped, including the last departure. -/
theorem failure_uncapped (w : Word)
    (failure : childPolicyFails P (padRestrict (N+1) (hScale (R:ℝ)+1) w))
    (k : ℕ) (hk : k < endpoint P w) : ¬ cpConc C (through P w k) := by
  let v := padRestrict (N+1) (hScale (R:ℝ)+1) w
  have fail := (childPolicyFails_iff_record (freshSetup T (Metric.closedBall c (4*(R:ℝ))))
    (recTest (cpConc C)) (fun xs => flConc C xs ∧ ¬ cpConc C xs) P v).mp failure
  have bound : endpoint P w ≤ N+1 := policyDepth_le P v
  let recd := through P w (endpoint P w)
  have eq : recd.take (endpoint P w) =
      stoppedRec (fun p => (policyAt P p).1) (endpoint P w) (List.ofFn w) := by
    unfold recd through
    rw [stoppedRec_take_prefix _ _ _ _ (Nat.le_succ _)]
    unfold stoppedRec
    apply List.map_congr_left
    intro j hj
    rw [List.take_take,min_eq_left (List.mem_range.mp hj).le]
  have nc := fail.2
  dsimp only [v] at nc
  erw [List.nil_append,ofFn_padRestrict,stoppedRec_take (fun p => (policyAt P p).1)
    (List.ofFn w) (N+1) _ bound,← eq] at nc
  intro cap
  apply nc
  apply cpConc_mono C recd (show k+1 ≤ endpoint P w from hk)
  rwa [show recd.take (k+1) = through P w k from through_take P w hk.le]

/-- A valid annulus and a covering list of final flags. This is a property
of the observed record alone, independent of the occupation comparison. -/
structure ValidCandidate (F : FineData d) (w : Word) : Prop where
  flags : ∀ y ∈ F.centres, y+c ∈ finalFlags P F w
  cover : ∀ x ∈ finalFlags P F w, ∃ u ∈ F.centres, dist (x-c) u ≤ (F.sc.r:ℝ)/10
  small : ¬ F.fineTrigger c (through P w (endpoint P w))
  band : ∀ k < endpoint P w, let recd := through P w k
    ¬ F.bandFailure c recd (4*F.δ) (F.test F.coarse c).S.h ∧
    ¬ F.bandFailure c recd (5*F.sc.ξ) (F.test F.coarse c).S.h' ∧
    ((recd.filter (fun z => F.band c (4*F.δ) z.1)).length:ℝ) ≤
      F.bandConstant*(F.sc.R:ℝ)^2*Real.log F.sc.R

def candidateBad (F : FineData d) := occBadSet F.sc F.centres Y (clock P F)

def missingCandidate (cat : Finset (FineData d)) (paid : Set (Word)) : Set (Word) :=
  {w | w ∉ paid ∧ childPolicyFails P (padRestrict (N+1) (hScale (R:ℝ)+1) w) ∧
    ¬ ∃ F ∈ cat, ValidCandidate P F w}

structure CatalogueFit (cat : Finset (FineData d)) (e : Cell d ≃L[ℝ] Cell d)
    (Hmax : ℕ) (J k : ℝ) : Prop where
  fits : ∀ F ∈ cat, PromotionFit F e Hmax J
  radius : ∀ F ∈ cat, F.sc.R = R
  contains : ∀ F ∈ cat, ∀ x, (∃ v : Fin d → ℤ, e.symm x = latticePoint v) → x ∈ F.lattice
  test : ∀ F ∈ cat, C = F.test R c
  bound : ∀ F ∈ cat, F.centres.card ≤ Hmax
  count : ∀ F ∈ cat, (F.k₁:ℝ) ≤ k

/-- The two unpaid trigger terms are selection failure and the union of
fixed-candidate occupation violations. Every candidate uses its own clock. -/
theorem inputs_from_catalogue (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e)
    (Hmax : ℕ) (J k : ℝ) (hJ : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (cat : Finset (FineData d)) (fit : CatalogueFit (C:=C) (R:=R) (c:=c) cat e Hmax J k)
    (paid : Set (Word)) :
    PolicyInputsW T i R N c C (packingFactor e) k J P
      (paid ∪ (missingCandidate P cat paid ∪ ⋃ F ∈ cat, candidateBad P F)) := by
  intro w outside failure
  have ok : ∃ F ∈ cat, ValidCandidate P F w := by
    by_contra missing
    exact outside (.inr (.inl ⟨fun h => outside (.inl h),failure,missing⟩))
  obtain ⟨F,hF,cand⟩ := ok
  have good : w ∉ candidateBad P F := fun h =>
    outside (.inr (.inr (Set.mem_iUnion₂.mpr ⟨F,hF,h⟩)))
  have sel : Selected P F w := ⟨cand.flags,cand.cover,cand.small,
    fun j hj => ⟨failure_uncapped P w failure j hj,cand.band j hj⟩,good⟩
  obtain ⟨A,matchA⟩ := selected_match P F e lat Hmax J hJ step (fit.fits F hF)
    (fit.radius F hF) (fit.contains F hF) (fit.test F hF) (fit.bound F hF) w sel
  refine ⟨A,{ matchA with hEx := matchA.hEx.trans ?_ }⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (fit.count F hF) (by unfold packingFactor; positivity)

end OuterEntrance
end ORRW.Theorem11.Coupling
