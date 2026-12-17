import CatalogueFamily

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

/-- The two annulus tests use only prefixes ending strictly before the endpoint. -/
def BandOK (a : f.g.Tag) (w : Word) : Prop :=
  let F := f.frame R a
  ∀ k < endpoint P w, let recd := through P w k
    ¬ F.bandFailure c recd (4*F.δ) (F.test F.coarse c).S.h ∧
    ¬ F.bandFailure c recd (5*F.sc.ξ) (F.test F.coarse c).S.h' ∧
    ((recd.filter (fun z => F.band c (4*F.δ) z.1)).length:ℝ) ≤
      F.bandConstant*(F.sc.R:ℝ)^2*Real.log F.sc.R

def FineHit (a : f.g.Tag) (w : Word) : Prop :=
  (f.frame R a).fineTrigger c (through P w (endpoint P w))

theorem flags_inside (a : f.g.Tag) (w : Word) (U : Finset (Cell d))
    (enum : f.Enumerates R c U) :
    ∀ x ∈ finalFlags P (f.frame R a) w, x ∈ U := by
  intro x hx
  refine (enum x).2 ⟨?_,hx.1.1⟩
  rw [dist_eq_norm]
  exact hx.1.2.trans (mul_le_mul_of_nonneg_right
    (show f.g.theta a-2*f.g.ξ ≤ 2 by linarith [(f.g.range a).2,f.g.pos]) (Nat.cast_nonneg R))

/-- Choose the smaller net from the actual final flags, in absolute coordinates. -/
theorem fine_net (a : f.g.Tag) (w : Word) (U : Finset (Cell d))
    (enum : f.Enumerates R c U) (rp : 0 < (rScale d R:ℝ)) (no : ¬ f.FineHit P a w) :
    ∃ A : Finset (Cell d), A ⊆ U ∧ A.card ≤ f.g.holes ∧
      (∀ x ∈ A, x ∈ finalFlags P (f.frame R a) w) ∧
      ∀ x ∈ finalFlags P (f.frame R a) w, ∃ y ∈ A, dist x y < (rScale d R:ℝ)/10 := by
  let F := f.frame R a
  let B := U.filter (fun x => x ∈ finalFlags P F w)
  obtain ⟨S,sz,_,cover⟩ := net_of_no_trigger P F w rp no
  obtain ⟨A,sub,sep,near⟩ := exists_separated_net id
    (show 0 < (rScale d R:ℝ)/10 by positivity) B
  have flags (x) (hx : x ∈ A) := (Finset.mem_filter.mp (sub hx)).2
  have size := refined_packing A S _ rp sep (fun x hx => cover x (flags x hx))
  refine ⟨A,sub.trans (Finset.filter_subset _ _),size.trans ((Nat.mul_le_mul_right _ sz.le).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))),flags,?_⟩
  intro x hx
  exact near x (Finset.mem_filter.mpr ⟨f.flags_inside P a w U enum x hx,hx⟩)

/-- The catalogue contains the translated net. Its centres translate back to flags. -/
theorem select (a : f.g.Tag) (w : Word) (U : Finset (Cell d))
    (enum : f.Enumerates R c U) (rp : 0 < (rScale d R:ℝ))
    (ok : f.BandOK P a w) (no : ¬ f.FineHit P a w) :
    ∃ F ∈ f.catalogue R c U, ValidCandidate P F w := by
  obtain ⟨A,sub,sz,flags,net⟩ := f.fine_net P a w U enum rp no
  refine ⟨_,f.mem_catalogue R c U a A sub sz,?_,?_,no,ok⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [sub_add_cancel]
    exact flags x (Finset.mem_filter.mp hx).1
  · intro x hx
    obtain ⟨y,hy,h⟩ := net x hx
    refine ⟨y-c,Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,(flags y hy).1⟩,rfl⟩,?_⟩
    rw [dist_sub_right]
    exact h.le

/-- The coarse flag record uses the same test family at the coarse radius. -/
def Flag (ell : ℕ) (w : Word) (x : Cell d) : Prop :=
  let V := f.tests ell x
  let recd := childTrace (Metric.closedBall x (4*(ell:ℝ))) (through P w (endpoint P w))
  BeforeCapFail (flConc V) (cpConc V) recd ∨
    V.M/2 ≤ (recd.filter (fun z => z.1 ∈ Metric.ball x ell)).length

def CoarseHit (w : Word) : Prop :=
  ∃ S : Finset (Cell d), f.g.k₀ ≤ S.card ∧
    (∀ x ∈ S, x ∈ f.lattice ∧ dist x c ≤ 1.4*R ∧ f.Flag P (R/f.g.Q) w x) ∧
    separated id ((R/f.g.Q:ℕ):ℝ) S

/-- No conditioning on the selected net is used. -/
theorem missing_iff (U : Finset (Cell d)) (enum : f.Enumerates R c U)
    (rp : 0 < (rScale d R:ℝ)) (paid : Set (Word)) (w : Word) :
    w ∈ missingCandidate P (f.catalogue R c U) paid ↔
      w ∉ paid ∧ childPolicyFails P (padRestrict (N+1) (hScale (R:ℝ)+1) w) ∧
      ∀ a, f.BandOK P a w → f.FineHit P a w := by
  constructor
  · rintro ⟨out,fail,miss⟩
    refine ⟨out,fail,fun a ok => by_contradiction (fun no =>
      miss (f.select P a w U enum rp ok no))⟩
  · rintro ⟨out,fail,all⟩
    refine ⟨out,fail,?_⟩
    rintro ⟨F,hF,valid⟩
    obtain ⟨a,_,_,rfl⟩ := f.member hF
    exact valid.small (all a valid.band)

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

