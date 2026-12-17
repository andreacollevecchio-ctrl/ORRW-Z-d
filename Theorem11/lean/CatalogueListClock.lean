import CatalogueTriggers
import CatalogueTrialUnion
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

variable {Pt : Type*} {Jp M : ℕ} {U : Finset (Cell d)}
abbrev ListId (U : Finset (Cell d)) (Pt : Type*) (Jp M : ℕ) :=
  Code (Option f.g.Tag) U Pt f.g.holes Jp M

def extra (l : f.ListId U Pt Jp M) (w : Word) (t : ℕ) : Prop :=
  match l.1 with
  | none => False
  | some a => clock P (f.candidate R c a (slotSet U l.2.1)) w ≤ t

theorem slot_mem {X : Type*} {U : Finset X} {n : ℕ} (s : Fin n → Option U) (i : Fin n) (j : U) (eq : s i = some j) :
    j.val ∈ slotSet U s := by
  let v : Occupied s := ⟨i,by simp [eq]⟩
  exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,by simp [readSlot,v,eq]⟩

set_option maxHeartbeats 1200000 in
theorem no_extra (enum : f.Enumerates R c U) (w : Word)
    (fail : childPolicyFails P (padRestrict (N+1) (hScale (R:ℝ)+1) w))
    (good : w ∉ ⋃ F ∈ f.catalogue R c U, candidateBad P F)
    (point : U → Pt → Cell d) (tag : Option f.g.Tag) (ok : f.validTag P tag w)
    (l : f.ListId U Pt Jp M) (eq : l.1 = tag)
    (net : ∀ i h, l.2.1 i = some h →
      h ∈ (f.test P U tag).finalFlags (fun j : U => j.val) w)
    (clean : FlagClear (fun j : U => j.val) point l (f.test P U tag).ell
      ((f.test P U tag).finalFlags (fun j : U => j.val) w))
    (t : ℕ) (lt : t < (f.test P U tag).stop (fun j : U => j.val) w) :
    ¬ f.extra P l w t := by
  unfold extra
  rw [eq]
  cases tag with
  | none => exact id
  | some a =>
    let D := f.test P U (some a)
    let val := fun j : U => j.val
    let F := f.candidate R c a (slotSet U l.2.1)
    have mem : F ∈ f.catalogue R c U := Finset.mem_image.mpr ⟨(a,l.2.1),Finset.mem_univ _,rfl⟩
    have h : w ∉ candidateBad P F := fun h => good (Set.mem_iUnion₂.mpr ⟨F,mem,h⟩)
    have clk : clock P F w = terminal P F w := by
      rcases firstStop_mem (fun n => occViolated F.sc F.centres (policyPath T i R N c C P w) n)
        (terminal P F w) with q|q
      · exact (h q).elim
      · exact q
    change ¬clock P F w ≤ t
    rw [clk,terminal_le_iff]
    have le : D.stop val w ≤ D.deadline w := (triggerTick_spec ..).1
    have te := lt.trans_le (le.trans (f.deadline_eq P U (some a) w fail ok).le)
    rintro (⟨k,hk,bad⟩|late)
    case inr => exact not_le.mpr te late
    have ke := hk.trans_lt te
    have ks := hk.trans_lt lt
    have band : f.BandOK P a w := ok
    obtain ⟨ord,fast,num⟩ := band k ke
    have inside (x : Cell d) (tr : F.tracked c x) (fl : F.flagged (through P w k) x) :
        x ∈ U := f.flags_inside P a w U enum x ⟨tr,flag_persists P F w ke.le x fl⟩
    have mark (j : U) (tr : F.tracked c j.val) (fl : F.flagged (through P w k) j.val) :
        j ∈ (D.record w).flags D.triggerRegion D.spend k := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,tr⟩,?_⟩
      rcases fl with b|spent
      · exact Or.inl ⟨k,le_rfl,b⟩
      · right
        change _ ≤ (f.monitor P U (rScale d R) w).visitsThrough k j
        rw [monitor_visits]
        exact spent
    rcases bad with h|h|h|h|⟨x,tr,fl,out⟩|⟨S,sz,sub,sep⟩
    · exact failure_uncapped P w fail k ke h
    · exact ord h
    · exact fast h
    · exact not_lt.mpr num h
    · let j : U := ⟨x,inside x tr fl⟩
      have hj : j ∈ D.finalFlags val w :=
        (D.record w).flags_mono D.tracked ks.le (mark j tr fl)
      obtain ⟨v,b,hb,near⟩ := clean.1 j hj
      have trb : F.tracked c b.val :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (net v b hb)).1).2
      have hb' : b.val-c ∈ F.centres := Finset.mem_image.mpr
        ⟨b.val,Finset.mem_filter.mpr ⟨slot_mem _ _ _ hb,trb⟩,rfl⟩
      have far := out _ hb'
      rw [dist_sub_right] at far
      exact not_le.mpr near far.le
    · let emb : S → U := fun x => ⟨x.val,inside x.val (sub x.val x.property).1 (sub x.val x.property).2⟩
      have inj : Function.Injective emb := fun _ _ e => Subtype.ext (congrArg val e)
      apply (triggerTick_spec (D.record w) D.triggerRegion val D.ell D.threshold D.spend
        (D.deadline w)).2.1 k ks
      refine ⟨Finset.univ.image emb,?_,?_,?_⟩
      · intro j hj
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
        exact mark (emb x) (sub x.val x.property).1 (sub x.val x.property).2
      · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
        exact sz
      · intro x hx y hy diff
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
        exact sep x.property y.property (fun h => diff (congrArg emb (Subtype.ext h)))

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

