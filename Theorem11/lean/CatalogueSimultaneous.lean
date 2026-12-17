import CatalogueTriggers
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

theorem last_cell (w : Word) (t : ℕ) :
    through P w t = (through P w t).take t ++ [(policyAt P ((List.ofFn w).take t)).1] := by
  unfold through stoppedRec
  rw [← List.map_take,List.take_range,min_eq_left (Nat.le_succ _),List.range_succ,List.map_append]
  simp only [List.map_cons,List.map_nil,List.take_take,min_self]

theorem prior_flag (U : Finset (Cell d)) (ell spend : ℕ) (hp : 0 < spend)
    (w : Word) (t : ℕ) (j : U) (flag : (f.monitor P U ell w).flagged spend t j)
    (far : 4*(ell:ℝ) < dist j.val (absoluteCell P w t)) :
    ∃ s, t = s+1 ∧ (f.monitor P U ell w).flagged spend s j := by
  let A := Metric.closedBall j.val (4*(ell:ℝ))
  have out : (policyAt P ((List.ofFn w).take t)).1.1 ∉ A := by
    rw [dist_comm] at far
    exact fun h => not_le.mpr far (Metric.mem_closedBall.mp h)
  have eq : childTrace A (through P w t) = childTrace A ((through P w t).take t) := by
    conv => lhs; rw [last_cell P w t]
    simp only [childTrace,List.filter_append,List.filter_cons,decide_eq_false out,Bool.false_eq_true,if_false,List.filter_nil,List.append_nil]
  rcases flag with ⟨s,hs,bad⟩|spent
  · rcases hs.lt_or_eq with lt|rfl
    · exact ⟨t-1,by omega,Or.inl ⟨s,by omega,bad⟩⟩
    · change BeforeCapFail (flConc (f.tests ell j.val)) (cpConc (f.tests ell j.val))
        (childTrace A (through P w s)) at bad
      rw [eq] at bad
      cases s with
      | zero =>
        simp only [List.take_zero,childTrace,List.filter_nil] at bad
        exact (beforeCapFail_nil _ bad).elim
      | succ n =>
        rw [through_take P w (Nat.le_succ n)] at bad
        exact ⟨n,rfl,Or.inl ⟨n,le_rfl,bad⟩⟩
  · rw [monitor_visits] at spent
    unfold A at eq
    rw [eq] at spent
    cases t with
    | zero => simp [childTrace] at spent; omega
    | succ n =>
      rw [through_take P w (Nat.le_succ n)] at spent
      refine ⟨n,rfl,Or.inr ?_⟩
      rw [monitor_visits]
      exact spent

theorem two_part_pack (A B : Finset (Cell d)) (x : Cell d) (r : ℝ) (rp : 0 < r)
    (sep : separated id (r/10) A)
    (cover : ∀ y ∈ A, 4*r < dist y x → ∃ b ∈ B, dist y b < r) :
    A.card ≤ B.card * 21^d + 81^d := by
  let F := A.filter (fun y => 4*r < dist y x)
  let G := A.filter (fun y => dist y x ≤ 4*r)
  have sub : A ⊆ F ∪ G := fun y hy => Finset.mem_union.mpr
    ((lt_or_ge (4*r) (dist y x)).imp (fun h => Finset.mem_filter.mpr ⟨hy,h⟩)
      (fun h => Finset.mem_filter.mpr ⟨hy,h⟩))
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · exact refined_packing F B r rp
      (fun _ hx _ hy => sep (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)
      (fun y hy => cover y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
  · have bound := packing_count G x (4*r) (r/10) (by positivity) (by positivity)
      (fun _ hx _ hy => sep (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)
      (fun _ hy => (Finset.mem_filter.mp hy).2)
    rw [show 1+2*(4*r)/(r/10) = 81 by field_simp; ring] at bound
    exact_mod_cast bound

theorem trigger_packing {J : ℝ} (sc : f.Scales R J) (U : Finset (Cell d))
    (enum : f.Enumerates R c U) (a : Option f.g.Tag) (w : Word)
    (hp : 0 < (f.test P U a).spend)
    (S : Finset U) (sub : S ⊆ (f.test P U a).finalFlags (fun j : U => j.val) w)
    (sep : separated (fun j : U => j.val) ((f.test P U a).ell/10) S) :
    S.card ≤ f.g.holes := by
  let val := fun j : U => j.val
  let A := S.image val
  have eq : A.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have sa : separated id ((f.test P U a).ell/10) A := by
    intro x hx y hy diff
    obtain ⟨x,hxS,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hyS,rfl⟩ := Finset.mem_image.mp hy
    exact sep hxS hyS (fun e => diff (congrArg val e))
  rw [← eq]
  cases a with
  | none =>
    let s : ℝ := (R/f.g.Q:ℕ)
    have sp : 0 < s := by unfold s; exact_mod_cast (show 0 < R/f.g.Q from lt_of_lt_of_le (by decide) sc.sp)
    have est := packing_count A c (2*R) (s/10) (by positivity) (by positivity)
      (fun _ hx _ hy => sa hx hy) (by
        intro x hx
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
        exact ((enum _).mp j.property).1)
    have q : (R:ℝ) ≤ 2*f.g.Q*s := f.coarse_scale R sc.large
    have h : 1+2*(2*(R:ℝ))/(s/10) ≤ 1+80*(f.g.Q:ℝ) := by
      apply add_le_add le_rfl
      apply (div_le_iff₀ (by positivity : 0 < s/10)).2
      linarith
    apply le_trans _ (Nat.le_add_left _ _ : (1+80*f.g.Q)^d ≤ f.g.holes)
    exact_mod_cast est.trans (pow_le_pow_left₀ (by positivity) h d)
  | some b =>
    let D := f.test P U (some b)
    let t := D.stop val w
    let old := (D.record w).flags D.tracked D.spend (t-1)
    obtain ⟨B,sz,cover⟩ : ∃ B : Finset (Cell d), B.card ≤ f.g.k₁ ∧
        ∀ y ∈ A, 4*(rScale d R:ℝ) < dist y (absoluteCell P w t) →
          ∃ x ∈ B, dist y x < (rScale d R:ℝ) := by
      have lift (y) (hy : y ∈ A) (far : 4*(rScale d R:ℝ) < dist y (absoluteCell P w t)) :
          0 < t ∧ ∃ j ∈ old, y = val j := by
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨inD,mark⟩ := Finset.mem_filter.mp (sub hj)
        obtain ⟨s,eqs,earlier⟩ := f.prior_flag P U (rScale d R) D.spend hp w t j mark far
        have e : t-1 = s := by omega
        refine ⟨by omega,j,Finset.mem_filter.mpr ⟨inD,?_⟩,rfl⟩
        rw [e]
        exact earlier
      by_cases ht : 0 < t
      · obtain ⟨Z,hz,apart,near⟩ := exists_separated_net val sc.rp old
        have no : ¬Trigger val D.ell D.threshold old :=
          (triggerTick_spec (D.record w) D.triggerRegion val D.ell D.threshold D.spend
            (D.deadline w)).2.1 (t-1) (Nat.sub_lt ht (by decide))
        have small : Z.card < f.g.k₁ := lt_of_not_ge (fun h => no ⟨Z,hz,h,apart⟩)
        refine ⟨Z.image val,Finset.card_image_le.trans small.le,?_⟩
        intro y hy far
        obtain ⟨_,j,hj,rfl⟩ := lift y hy far
        obtain ⟨x,hx,distx⟩ := near j hj
        exact ⟨val x,Finset.mem_image_of_mem _ hx,distx⟩
      · exact ⟨∅,by simp,fun y hy h => (ht (lift y hy h).1).elim⟩
    exact (two_part_pack A B _ _ sc.rp sa cover).trans
      ((Nat.add_le_add (Nat.mul_le_mul_right _ sz) le_rfl).trans (Nat.le_add_right _ _))

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

