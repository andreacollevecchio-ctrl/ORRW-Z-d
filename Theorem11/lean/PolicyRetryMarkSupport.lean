import PolicyStoppedComparison
import RecordedReadySupport

/-! Marks on edges internal to the child at any observed departure of a fresh child policy. -/

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

open ORRW.ChildRestriction ORRW.PolicyRecord ProposalArrays PathMaximum TypeSynchronization
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation

variable {d : ℕ} {I L : Type*}
local notation "State" => St (Cell d) I

/-- Membership of an edge specified by its absolute endpoint cells. -/
private def edgeAt (z : State) (u v : Cell d) (i j : I) : Prop :=
  s((u-z.1,i),(v-z.1,j)) ∈ z.2.2

private theorem edgeAt_tick (T : Table (Cell d) I L) (z : State) (row : Rows I L)
    (u v : Cell d) (i j : I) (he : edgeAt (tick T row z) u v i j) :
    edgeAt z u v i j ∨
      (u = z.1 ∧ v = (tick T row z).1) ∨ (v = z.1 ∧ u = (tick T row z).1) := by
  rcases z with ⟨g,o,H⟩
  cases tab : T o (row o).1 with
  | none => exact Or.inl (by simpa [edgeAt,tick,localTick,tab] using he)
  | some target =>
    rcases target with ⟨b,l⟩
    by_cases acc : s(((0 : Cell d),o),(b,l)) ∈ H ∨ (row o).2 = true
    · simp only [edgeAt,tick,localTick,tab,if_pos acc,mem_image_shift,Sym2.map_pair_eq,
        Finset.mem_insert] at he
      have eu : u - (g+b) + b = u-g := by abel
      have ev : v - (g+b) + b = v-g := by abel
      rw [eu,ev] at he
      rcases he with fresh | old
      · right
        change (u = g ∧ v = _) ∨ (v = g ∧ u = _)
        simp only [tick,localTick,tab,if_pos acc]
        rcases Sym2.eq_iff.mp fresh with ⟨hu,hv⟩ | ⟨hu,hv⟩
        · left
          exact ⟨sub_eq_zero.mp (congrArg Prod.fst hu),
            (sub_eq_iff_eq_add.mp (congrArg Prod.fst hv)).trans (add_comm b g)⟩
        · right
          exact ⟨sub_eq_zero.mp (congrArg Prod.fst hv),
            (sub_eq_iff_eq_add.mp (congrArg Prod.fst hu)).trans (add_comm b g)⟩
      · exact Or.inl old
    · exact Or.inl (by simpa [edgeAt,tick,localTick,tab,acc] using he)

/-- An internal marked edge has both endpoints in the retained history, including the current cell. -/
private def recordedInside (D : Set (Cell d)) (x : CRec (Cell d) I) : Prop :=
  ∀ u v i j, u ∈ D → v ∈ D → edgeAt x.1 u v i j →
    (u ∈ x.2.map Prod.fst ∨ u = x.1.1) ∧ (v ∈ x.2.map Prod.fst ∨ v = x.1.1)

private theorem recorded_depart (T : Table (Cell d) I L) {D : Set (Cell d)}
    {x : CRec (Cell d) I} (hx : recordedInside D x) (row : Rows I L) :
    recordedInside D (cdepart T x row) := by
  intro u v i j hu hv he
  have hist (y : Cell d) (h : y ∈ x.2.map Prod.fst ∨ y = x.1.1) :
      y ∈ (cdepart T x row).2.map Prod.fst := by simpa [cdepart] using h
  rcases edgeAt_tick T x.1 row u v i j he with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨a,b⟩ := hx _ _ _ _ hu hv old
    exact ⟨Or.inl (hist _ a), Or.inl (hist _ b)⟩
  · exact ⟨Or.inl (hist _ (Or.inr rfl)), Or.inr rfl⟩
  · exact ⟨Or.inr rfl, Or.inl (hist _ (Or.inr rfl))⟩

private theorem recorded_ext (T : Table (Cell d) I L) {D : Set (Cell d)}
    {s z : State} (h : Ext (freshSetup T D) s z) (past : List State)
    (hs : recordedInside D (s,past)) : recordedInside D (z,past) := by
  cases h with
  | tickIn hout _ =>
    intro u v i j hu hv he
    rcases edgeAt_tick T _ _ u v i j he with prev | eq | eq
    · obtain ⟨a,b⟩ := hs _ _ _ _ hu hv prev
      exact ⟨Or.inl (a.resolve_right (fun e => hout (e ▸ hu))),
        Or.inl (b.resolve_right (fun e => hout (e ▸ hv)))⟩
    · exact False.elim (hout (eq.1 ▸ hu))
    · exact False.elim (hout (eq.1 ▸ hv))
  | ctrl _ _ _ hout => exact False.elim (hout (Set.mem_univ _))
  | exitCtrl _ _ hout => exact False.elim (hout (Set.mem_univ _))

private theorem recorded_entry (T : Table (Cell d) I L) {D : Set (Cell d)}
    {fl cp : CRec (Cell d) I → Prop} {s z : CRec (Cell d) I}
    (entry : (childTest (freshSetup T D) fl cp).enter s z) (hs : recordedInside D s) :
    recordedInside D z := by
  rcases entry with rfl | ⟨_,_,_,past,_,path⟩
  · exact hs
  · have lift {u v : State} (path : Relation.ReflTransGen (Ext (freshSetup T D)) u v)
        (h : recordedInside D (u,s.2)) : recordedInside D (v,s.2) := by
      induction path with
      | refl => exact h
      | tail _ last ih => exact recorded_ext T last s.2 ih
    simpa only [← past, Prod.mk.eta] using lift path hs

private theorem recorded_policy (T : Table (Cell d) I L) {D : Set (Cell d)}
    {fl cp : CRec (Cell d) I → Prop} {n : ℕ} {s : CRec (Cell d) I}
    (A : ChildPolicy (childTest (freshSetup T D) fl cp) n s) :
    recordedInside D s → ∀ p, recordedInside D (policyAt A p) := by
  induction A with
  | @finish n s x entry =>
    intro hs p
    have inner := recorded_entry T entry hs
    change recordedInside D (p.foldl (cdepart T) x)
    clear entry hs
    induction p generalizing x with
    | nil => exact inner
    | cons row rest ih => exact ih (recorded_depart T inner row)
  | @depart n s x entry live next ih =>
    intro hs p
    have inner := recorded_entry T entry hs
    cases p with
    | nil => simpa only [policyAt] using inner
    | cons row rest => simpa only [policyAt] using ih row (recorded_depart T inner row) rest

/-- Endpoints of every mark with both endpoints in the child ball are observed by the policy. -/
theorem policy_internal_endpoints (T : Table (Cell d) I L) (i : I) (R N : ℕ)
    (c : Cell d) (C : Conc (Cell d)) (A : CoverPolicy T i R N c C) (p : List (Rows I L)) :
    let x := policyAt A p
    ∀ u v (o l : I), u ∈ Metric.closedBall c (4 * (R : ℝ)) →
      v ∈ Metric.closedBall c (4 * (R : ℝ)) →
      s((u-x.1.1,o),(v-x.1.1,l)) ∈ x.1.2.2 →
      (u ∈ x.2.map Prod.fst ∨ u = x.1.1) ∧ (v ∈ x.2.map Prod.fst ∨ v = x.1.1) := by
  apply recorded_policy T A _ p
  intro u v o l _ _ he
  simp [edgeAt] at he

open private ORRW.Theorem11.Coupling.support_centered ORRW.Theorem11.Coupling.potential_centered
  from RecordedReadySupport

/-- The distinct cells of the retained record through its pending departure. -/
noncomputable def policyCells (x : CRec (Cell d) I) : Finset (Cell d) :=
  insert x.1.1 (x.2.map Prod.fst).toFinset

/-- Restrict marks to the comparison domain before measuring their support. -/
theorem policy_internal_support (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (A : CoverPolicy T i R N c C) (p : List (Rows I L))
    (D : Set (Cell d)) (sub : D ⊆ Metric.closedBall c (4*(R:ℝ))) :
    let x := policyAt A p
    let U := (policyCells x).filter (· ∈ D)
    ∃ S : Finset (Cell d), MarkSupport (S : Set (Cell d)) (internalState D x.1).2.2 ∧
      retryPotential S = potentialAt U x.1.1 := by
  intro x U
  refine ⟨U.image (fun y => y-x.1.1), ORRW.Theorem11.Coupling.support_centered U (internalState D x.1) ?_,
    ORRW.Theorem11.Coupling.potential_centered U x.1.1⟩
  intro e he
  obtain ⟨old,inside⟩ := Finset.mem_filter.mp he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ha := inside a (by simp)
    have hb := inside b (by simp)
    have mark : s((x.1.1+a.1-x.1.1,a.2),(x.1.1+b.1-x.1.1,b.2)) ∈ x.1.2.2 := by
      simpa only [add_sub_cancel_left,Prod.mk.eta] using old
    have ends := policy_internal_endpoints T i R N c C A p (x.1.1+a.1) (x.1.1+b.1)
      a.2 b.2 (sub ha) (sub hb) mark
    change (_ ∈ x.2.map Prod.fst ∨ _ = x.1.1) ∧ (_ ∈ x.2.map Prod.fst ∨ _ = x.1.1) at ends
    have incl (y : Cell d) (hy : y ∈ x.2.map Prod.fst ∨ y = x.1.1) (Dy : y ∈ D) : y ∈ U :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (hy.elim (fun h => Or.inr (List.mem_toFinset.mpr h)) Or.inl), Dy⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact incl _ ends.1 ha
    · exact incl _ ends.2 hb

/-- At a relaxed departure the observed local trace pays for nearby marks; the far part
costs at most the number of distinct retained cells in D divided by the squared cutoff. -/
theorem relaxed_policy_potential (C : Conc (Cell d)) (x : CRec (Cell d) I)
    (D : Set (Cell d)) {b : ℝ} (hb : 0 < b) (small : b < C.rho * C.S.R)
    (ready : Relaxed C (x.2 ++ [x.1]) x.2.length) :
    let U := (policyCells x).filter (· ∈ D)
    potentialAt U x.1.1 ≤ C.K * Real.log C.S.R + (U.card : ℝ) / b^2 := by
  intro U
  obtain ⟨z,hz,weight⟩ := ready
  have ez : z = x.1 := by simpa using hz.symm
  subst z
  have cells : cellsThrough (x.2 ++ [x.1]) x.2.length = policyCells x := by
    ext y; simp [cellsThrough,policyCells,List.take_append,or_comm]
  rw [cells] at weight
  refine (potential_far_part U x.1.1 hb).trans (add_le_add_right (le_trans ?_ weight) _)
  rw [show pot ((policyCells x).filter (fun y => y ∈ Metric.ball x.1.1 (C.rho*C.S.R))) x.1.1 =
    potentialAt ((policyCells x).filter (fun y => y ∈ Metric.ball x.1.1 (C.rho*C.S.R))) x.1.1 by
      simp [pot,potentialAt,dist_eq_norm,inv_pow]]
  apply potentialAt_mono
  intro y hy
  obtain ⟨hy,near⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, by
    rw [Metric.mem_ball,dist_eq_norm]; exact near.trans_lt small⟩

end ORRW.Theorem11.Coupling
