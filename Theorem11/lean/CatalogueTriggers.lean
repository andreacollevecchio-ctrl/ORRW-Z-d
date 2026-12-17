import CatalogueMonitor

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)}
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
namespace Family
variable (f : Family d) (P : CoverPolicy T i R N c C)

open private ORRW.Theorem11.Coupling.OuterEntrance.depth_decided from PolicyOuterEntranceClock

noncomputable def scale (R : ℕ) (a : Option f.g.Tag) : ℕ :=
  if a.isSome then rScale d R else R/f.g.Q

def threshold (a : Option f.g.Tag) := if a.isSome then f.g.k₁ else f.g.k₀

def eligible (R : ℕ) (c : Cell d) (a : Option f.g.Tag) (x : Cell d) : Prop :=
  match a with
  | none => dist x c ≤ 1.4*R
  | some b => (f.frame R b).tracked c x

def priorBad (R : ℕ) (c : Cell d) (C : Conc (Cell d)) (a : Option f.g.Tag)
    (l : List (St (Cell d) I)) : Prop :=
  cpConc C l ∨ match a with
  | none => False
  | some b =>
    let F := f.frame R b
    F.bandFailure c l (4*F.δ) (F.test F.coarse c).S.h ∨
    F.bandFailure c l (5*F.sc.ξ) (F.test F.coarse c).S.h' ∨
    F.bandConstant*(F.sc.R:ℝ)^2*Real.log F.sc.R <
      ((l.filter (fun z => F.band c (4*F.δ) z.1)).length:ℝ)

noncomputable def test (U : Finset (Cell d)) (a : Option f.g.Tag) :
    ORRW.ControllerTriggers.Test (Word) U :=
  let A := Finset.univ.filter (fun j : U => f.eligible R c a j.val)
  { record := f.monitor P U (f.scale R a)
    tracked := if a.isSome then A else Finset.univ
    triggerRegion := A
    triggerSubset := by split; exact Finset.Subset.refl _; exact Finset.subset_univ _
    ell := f.scale R a
    spend := visitCap f.Cv (f.scale R a)/2
    threshold := f.threshold a
    deadline := fun w => firstRecordTick (fun t => f.priorBad R c C a (through P w t)) (endpoint P w) }

theorem observed (U : Finset (Cell d)) (a : Option f.g.Tag) :
    (f.test P U a).Observed := by
  have endRule : ProposalStoppingRule (endpoint P) := by
    apply proposalStoppingRule_of_stop
    intro n w v h
    exact ORRW.Theorem11.Coupling.OuterEntrance.depth_decided P _ _ n
      (fun j hj => padRestrict_eq_of_take_eq w v n h j hj)
  have eq (t) (w v : Word) (h : ∀ j : Fin _, j.val < t → w j = v j) :
      through P w t = through P v t := by
    unfold through
    rw [proposalReadPrefix_eq t w v h]
  constructor
  · apply firstRecordTick_stop _ _ endRule
    intro t w v h
    rw [eq t w v h]
  · intro t w v h j
    simp only [test,monitor,eq t w v h]
  · intro t w v h j
    simp only [test,monitor,absoluteCell,proposalReadPrefix_eq t w v h]

def validTag (a : Option f.g.Tag) (w : Word) : Prop :=
  match a with
  | none => True
  | some b => f.BandOK P b w

theorem deadline_eq (U : Finset (Cell d)) (a : Option f.g.Tag) (w : Word)
    (fail : childPolicyFails P (padRestrict (N+1) (hScale (R:ℝ)+1) w))
    (ok : f.validTag P a w) : (f.test P U a).deadline w = endpoint P w := by
  let bad := fun t => f.priorBad R c C a (through P w t)
  obtain ⟨le,_,early⟩ := firstRecordTick_spec bad (endpoint P w)
  apply le.antisymm
  by_contra! lt
  rcases early lt with cap|ann
  · exact failure_uncapped P w fail _ lt cap
  · cases a with
    | none => exact ann
    | some b =>
      have band : f.BandOK P b w := ok
      obtain ⟨o,q,h⟩ := band _ lt
      exact ann.elim o (fun x => x.elim q (not_lt_of_ge h))

theorem test_hit (U : Finset (Cell d)) (a : Option f.g.Tag) (w : Word)
    (fail : childPolicyFails P (padRestrict (N+1) (hScale (R:ℝ)+1) w))
    (ok : f.validTag P a w) (S : Finset (Cell d))
    (sz : f.threshold a ≤ S.card)
    (sub : ∀ x ∈ S, x ∈ U ∧ f.eligible R c a x ∧ f.Flag P (f.scale R a) w x)
    (sep : separated id (f.scale R a) S) : (f.test P U a).hit (fun j : U => j.val) w := by
  let D := f.test P U a
  let emb : S → U := fun x => ⟨x.val,(sub x.val x.property).1⟩
  have inj : Function.Injective emb := fun _ _ eq => Subtype.ext (congrArg (fun z : U => z.val) eq)
  apply triggerTick_detects _ _ _ _ _ _ _ (s:=endpoint P w) (f.deadline_eq P U a w fail ok).ge
  refine ⟨Finset.univ.image emb,?_,?_,?_⟩
  · intro j hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨_,inR,flag⟩ := sub x.val x.property
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,inR⟩,
      f.monitor_flag P U _ w (emb x) flag⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
    exact sz
  · intro x hx y hy diff
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    exact sep x.property y.property (fun h => diff (congrArg emb (Subtype.ext h)))

local notation "H" => N+1+(hScale (R:ℝ)+1)
noncomputable def paid (U : Finset (Cell d)) : Set (Word) :=
  let failures := fun j => parentSeparatedFailures T P j (f.tests j) U (H) ⌈4/eta d⌉₊
  failures (R/f.g.Q) ∪ failures (rScale d R)

/-- Every unpaid selection failure yields a genuine stopped trigger, with no
separated failure tuple, at the coarse scale or in a valid fine annulus. -/
theorem missing_trigger {J : ℝ} (sc : f.Scales R J) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (U : Finset (Cell d)) (enum : f.Enumerates R c U) (lat : TableInLattice T f.e)
    (w : Word) (miss : w ∈ missingCandidate P (f.catalogue R c U) (f.paid P U)) :
    ∃ a : Option f.g.Tag, let D := f.test P U a
      f.validTag P a w ∧ D.hit (fun j : U => j.val) w ∧
      ¬ FailureTuple (fun j : U => j.val) D.ell ⌈4/eta d⌉₊ (D.record w)
        (D.stop (fun j : U => j.val) w) := by
  obtain ⟨out,fail,all⟩ := (f.missing_iff P U enum sc.rp (f.paid P U) w).mp miss
  have lift (a : Option f.g.Tag) (ok : f.validTag P a w) :
      ¬ FailureTuple (fun j : U => j.val) (f.test P U a).ell ⌈4/eta d⌉₊
        ((f.test P U a).record w) ((f.test P U a).stop (fun j : U => j.val) w) := by
    intro bad
    let D := f.test P U a
    have le : D.stop (fun j : U => j.val) w ≤ D.deadline w := (triggerTick_spec ..).1
    have ev := f.paid_failure P U (f.scale R a) _ w _ (le.trans (f.deadline_eq P U a w fail ok).le) bad
    apply out
    cases a with
    | none => exact Or.inl ev
    | some b => exact Or.inr ev
  by_cases coarse : f.CoarseHit P w
  · obtain ⟨S,sz,sub,sep⟩ := coarse
    refine ⟨none,trivial,f.test_hit P U none w fail trivial S sz ?_ sep,lift none trivial⟩
    intro x hx
    obtain ⟨latx,near,flag⟩ := sub x hx
    exact ⟨(enum x).2 ⟨by linarith [dist_nonneg (x:=x) (y:=c)],latx⟩,near,flag⟩
  · obtain ⟨a,ok⟩ := f.valid_band P sc hj step U enum lat w coarse
    obtain ⟨S,sz,sub,sep⟩ := all a ok
    refine ⟨some a,ok,f.test_hit P U (some a) w fail ok S sz ?_ sep,lift (some a) ok⟩
    intro x hx
    exact ⟨f.flags_inside P a w U enum x (sub x hx),sub x hx⟩

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

