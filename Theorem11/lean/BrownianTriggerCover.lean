import BrownianProtectedHit
import CatalogueSimultaneous
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
namespace OuterEntrance.Family
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
variable {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)}
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
variable (f : Family d) (P : CoverPolicy T i R N c C)

/-- Only flags in the trigger region are covered. Old ones fit in fewer
than k balls. Simultaneous new flags, including at time zero, lie within
4ℓ of the observed position. The extra ball therefore fits within k. -/
theorem trigger_flags_cover (U : Finset (Cell d)) (a : Option f.g.Tag)
    (w : Word) (lp : 0 < (f.scale R a : ℝ)) (kp : 1 ≤ f.threshold a)
    (sp : 0 < (f.test P U a).spend) :
    let D := f.test P U a
    let F := D.finalFlags (fun j : U => j.val) w
    ∃ S : Finset (Cell d), S.card ≤ f.threshold a ∧
      ∀ j ∈ F, f.eligible R c a j.val → ∃ x ∈ S, dist j.val x ≤ 10 * D.ell := by
  intro D F
  let val := fun j : U => j.val
  let t := D.stop val w
  let x := absoluteCell P w t
  let A := fun s => (D.record w).flags D.triggerRegion D.spend s
  let old := if t = 0 then ∅ else A (t-1)
  have no : ¬Trigger val D.ell D.threshold old := by
    unfold old
    split
    · rintro ⟨S,sub,h,_⟩
      have : S = ∅ := Finset.subset_empty.mp sub
      rw [this,Finset.card_empty] at h
      exact (not_lt.mpr h) (show 0 < D.threshold from kp)
    · exact (triggerTick_spec (D.record w) D.triggerRegion val D.ell D.threshold D.spend
        (D.deadline w)).2.1 (t-1) (by change t-1 < t; omega)
  obtain ⟨Z,sub,sep,near⟩ := exists_separated_net val lp old
  have size : Z.card < f.threshold a := lt_of_not_ge fun ge => no ⟨Z,sub,ge,sep⟩
  refine ⟨insert x (Z.image val), (Finset.card_insert_le _ _).trans
    ((Nat.add_le_add_right Finset.card_image_le 1).trans size),?_⟩
  intro j hj el
  change ∃ y ∈ insert x (Z.image val), dist j.val y ≤ 10*(f.scale R a:ℝ)
  by_cases far : 4*(f.scale R a:ℝ) < dist j.val x
  · have flag := (Finset.mem_filter.mp hj).2
    obtain ⟨s,e,earlier⟩ := f.prior_flag P U (f.scale R a) D.spend sp w t j flag far
    have mem : j ∈ old := by
      have nz : t ≠ 0 := by omega
      unfold old
      rw [if_neg nz,show t-1=s by omega]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,el⟩,earlier⟩
    obtain ⟨i,hi,h⟩ := near j mem
    exact ⟨val i,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi),
      h.le.trans (by linarith)⟩
  · exact ⟨x,Finset.mem_insert_self _ _,(not_lt.mp far).trans (by linarith)⟩

theorem eligible_inner (R : ℕ) (c : Cell d) (a : Option f.g.Tag)
    (x : Cell d) (el : f.eligible R c a x) : dist x c ≤ 1.4*R := by
  cases a with
  | none => exact el
  | some b =>
    rw [dist_eq_norm]
    exact el.2.trans (mul_le_mul_of_nonneg_right
      (show f.g.theta b - 2*f.g.ξ ≤ 1.4 by linarith [(f.g.range b).2,f.g.pos]) (Nat.cast_nonneg _))

/-- The witnesses for a hit lie in the inner region even when D.tracked
also contains distant flags. -/
theorem trigger_inner_separated (U : Finset (Cell d)) (a : Option f.g.Tag)
    (w : Word) (hit : (f.test P U a).hit (fun j : U => j.val) w) :
    innerSeparated c R (f.scale R a) (f.threshold a)
      ((f.test P U a).finalFlags (fun j : U => j.val) w) := by
  obtain ⟨E,sub,sz,sep⟩ := hit
  refine ⟨E,sub.trans (Finset.filter_subset_filter _ (f.test P U a).triggerSubset),sz,?_,?_⟩
  · intro j hj
    exact f.eligible_inner R c a _ (Finset.mem_filter.mp (Finset.mem_filter.mp (sub hj)).1).2
  · intro j hj k hk ne
    exact sep hj hk ne

/-- On the coarse test all flags closer than 1.3R belong to the trigger region. -/
theorem coarse_trigger_cover (U : Finset (Cell d)) (w : Word)
    (lp : 0 < (R/f.g.Q:ℕ)) (kp : 1 ≤ f.g.k₀) (sp : 0 < (f.test P U none).spend) :
    ∃ S : Finset (Cell d), S.card ≤ f.g.k₀ ∧
      coarseFlagCover c R (R/f.g.Q) ((f.test P U none).finalFlags (fun j : U => j.val) w) S := by
  obtain ⟨S,sz,cov⟩ := f.trigger_flags_cover P U none w
    (by exact_mod_cast (show 0 < f.scale R none from lp)) kp sp
  refine ⟨S,sz,fun j hj near => cov j hj ?_⟩
  change dist j.val c ≤ 1.4*R
  linarith [dist_nonneg (x:=j.val) (y:=c)]

/-- On a fine test every final flag is covered. -/
theorem fine_trigger_cover (U : Finset (Cell d)) (b : f.g.Tag) (w : Word)
    (lp : 0 < (rScale d R:ℝ)) (kp : 1 ≤ f.g.k₁) (sp : 0 < (f.test P U (some b)).spend) :
    let D := f.test P U (some b)
    let F := D.finalFlags (fun j : U => j.val) w
    ∃ S : Finset (Cell d), S.card ≤ f.g.k₁ ∧
      ∀ j ∈ F, dist j.val c ≤ 1.4*R ∧ ∃ x ∈ S, dist j.val x ≤ 10 * D.ell := by
  intro D F
  obtain ⟨S,sz,cov⟩ := f.trigger_flags_cover P U (some b) w lp kp sp
  refine ⟨S,sz,?_⟩
  intro j hj
  have el : f.eligible R c (some b) j.val :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  exact ⟨f.eligible_inner _ _ _ _ el,cov j hj el⟩
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
