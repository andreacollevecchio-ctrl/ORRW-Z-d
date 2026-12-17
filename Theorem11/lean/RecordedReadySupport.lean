import RecordedAttemptRestriction

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L
local notation "State" => Cell d × I × Marks (Cell d) I

/-- All endpoints in the marks of the initially fresh process are in its visited trace. -/
private theorem in_trace (T : Table (Cell d) I L) (i : I) (p : List Row) :
    let z := run T (0,i,∅) p
    let tr := traceSet (pos T i p) p.length
    ∀ e ∈ z.2.2, internalEdge (tr : Set (Cell d)) z.1 e := by
  intro z tr
  have same := internal_run T (tr : Set (Cell d)) (0,i,∅) p (by
    intro k hk
    simp only [tr,traceSet,Finset.mem_coe,Finset.mem_image]
    exact ⟨k,Finset.mem_range.mpr (by omega),rfl⟩)
  have empty : internalState (tr : Set (Cell d)) ((0,i,∅) : State) = (0,i,∅) := by
    simp [internalState,internalMarks]
  rw [empty] at same
  have marks := congrArg (fun u : State => u.2.2) same
  change z.2.2 = internalMarks _ _ _ at marks
  intro e he
  exact (Finset.mem_filter.mp (marks ▸ he : e ∈ internalMarks (tr : Set (Cell d)) z.1 z.2.2)).2

private theorem support_centered (A : Finset (Cell d)) (s : State)
    (inside : ∀ e ∈ s.2.2, internalEdge (A : Set (Cell d)) s.1 e) :
    MarkSupport (↑(A.image (fun y => y-s.1))) s.2.2 := by
  intro p q h
  have mem (v : Cell d × I) (hv : v ∈ s(p,q)) : v.1 ∈ A.image (fun y => y-s.1) :=
    Finset.mem_image.mpr ⟨s.1+v.1,inside _ h v hv,by abel⟩
  exact ⟨mem p (by simp),mem q (by simp)⟩

private theorem potential_centered (A : Finset (Cell d)) (g : Cell d) :
    retryPotential (A.image (fun y => y-g)) = potentialAt A g := by
  unfold retryPotential potentialAt
  rw [Finset.sum_image (by intro a _ b _ e; simpa using e : Set.InjOn (fun y => y-g) (A : Set (Cell d)))]

/-- The marked support at a live retry can be measured using exactly the filtered trace
in contUsable, even if the retry starts near the boundary of the ball. -/
theorem ready_marked_support (T : Table (Cell d) I L) (i : I) (x : Cell d)
    (b cap : ℕ) (B : ℝ) (p : List Row) {m t : ℕ} (v : Fin m → Row)
    (live : t < recordedKill T i x cap b p v) (ready : contUsable T i b B p ((List.ofFn v).take t)) :
    let s := recordedState T i p p.length
    let D := {y | ‖y-s.1‖ ≤ (b:ℝ)/2}
    let z := run T (internalState D s) ((List.ofFn v).take t)
    ∃ A : Finset (Cell d), MarkSupport (A : Set (Cell d)) z.2.2 ∧
      retryPotential A ≤ B*Real.log (b^2:ℕ) := by
  intro s D z
  let q := (List.ofFn v).take t
  let u := run T (0,i,∅) (p++q)
  let tr := traceSet (pos T i (p++q)) (p++q).length
  let A := tr.filter (fun y => ‖y-s.1‖ ≤ (b:ℝ)/2)
  have same : z = internalState D u := by
    have append : u = run T s q := by simp [u,s,recordedState,ORRW.InnerHitContinuation.run_append]
    rw [append]
    apply internal_run
    intro k hk
    have kt : k ≤ t := hk.trans (by simp [q])
    have h := (firstRecordTick_spec _ m).2.1 k (kt.trans_lt live)
    change ¬(_ ∨ (b:ℝ)/2 < ‖pos T i (p++(List.ofFn v).take k) (p.length+k)-s.1‖) at h
    have len : (p++(List.ofFn v).take k).length ≤ p.length+k := by simp
    have bound := le_of_not_gt (fun over => h (Or.inr over))
    simpa only [q,List.take_take,min_eq_left kt,D,Set.mem_setOf_eq,s,recordedState,List.take_length,
      pos,List.take_of_length_le len,ORRW.InnerHitContinuation.run_append] using bound
  refine ⟨A.image (fun y => y-z.1),support_centered A z ?_,?_⟩
  · rw [same]
    intro e he v' hv
    obtain ⟨old,inner⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨in_trace T i (p++q) e old v' hv,inner v' hv⟩
  · rw [potential_centered,same]
    simpa only [contUsable, pos,List.take_length,internalState,s,recordedState,A,u,q,tr] using ready

theorem ready_fresh_support (T : Table (Cell d) I L) (i : I) (b : ℕ) (K : ℝ) (q : List Row)
    (ready : freshUsable T i b K q) :
    let s := run T (0,i,∅) q
    ∃ A : Finset (Cell d), MarkSupport (A : Set (Cell d)) s.2.2 ∧
      retryPotential A ≤ (K+1)*Real.log (b^2:ℕ) := by
  intro s
  let tr := traceSet (pos T i q) q.length
  refine ⟨tr.image (fun y => y-s.1),support_centered tr s (in_trace T i q),?_⟩
  rw [potential_centered]
  simpa only [freshUsable,ReadyAt,pos,List.take_length,s,tr] using ready


private theorem potential_insert (A : Finset (Cell d)) (z : Cell d) :
    retryPotential (insert z A) ≤ 1+retryPotential A := by
  by_cases hz : z ∈ A
  · rw [Finset.insert_eq_of_mem hz]; linarith
  · simp only [retryPotential,Finset.sum_insert hz]
    apply add_le_add_right
    have h : (1+‖z‖)⁻¹ ≤ (1:ℝ) := inv_le_one_of_one_le₀ (by linarith [norm_nonneg z])
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+(1+‖z‖)⁻¹ by positivity)]

private theorem support_advance (T : Table (Cell d) I L) (s : State) (row : Row)
    (A : Finset (Cell d)) (old : MarkSupport (A : Set (Cell d)) s.2.2) (J : ℝ)
    (J0 : 0≤J) (step : ‖(tick T row s).1-s.1‖ ≤ J) :
    ∃ U : Finset (Cell d), MarkSupport (U : Set (Cell d)) (tick T row s).2.2 ∧
      1+retryPotential U ≤ (3*(1+J)^2)*(1+retryPotential A) := by
  rcases s with ⟨g,i,H⟩
  have W := retryPotential_nonneg A
  have fac : 1≤(1+J)^2 := by nlinarith [sq_nonneg J]
  have hold (eq : (tick T row (g,i,H)).2.2 = H) :
      ∃ U : Finset (Cell d), MarkSupport (U : Set (Cell d)) (tick T row (g,i,H)).2.2 ∧
        1+retryPotential U ≤ (3*(1+J)^2)*(1+retryPotential A) := by
    refine ⟨A,by rw [eq]; exact old,?_⟩
    have := mul_le_mul_of_nonneg_right fac (by linarith : 0≤1+retryPotential A)
    linarith
  cases tab : T i (row i).1 with
  | none => apply hold; simp [tick,localTick,tab]
  | some dj =>
    rcases dj with ⟨u,j⟩
    let e : Sym2 (Cell d × I) := s((0,i),(u,j))
    by_cases active : e∈H ∨ (row i).2=true
    · change s((0,i),(u,j)) ∈ H ∨ _ at active
      have uj : ‖u‖ ≤ J := by simpa [tick,localTick,tab,active] using step
      let B := insert (0:Cell d) (insert u A)
      refine ⟨B.image (fun y => y-u),?_,?_⟩
      · intro p q mem
        simp only [tick,localTick,tab,if_pos active,ORRW.ChildRestriction.mem_image_shift,
          Sym2.map_pair_eq,Finset.mem_insert] at mem
        have both : p.1+u ∈ B ∧ q.1+u ∈ B := by
          rcases mem with eq | prev
          · rcases Sym2.eq_iff.mp eq with eq | eq <;>
              obtain ⟨hp,hq⟩ := eq <;>
              have pval := congrArg Prod.fst hp <;> have qval := congrArg Prod.fst hq <;>
              simp_all [B]
          · rcases old _ _ prev with ⟨hp,hq⟩
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)⟩
        exact ⟨Finset.mem_image.mpr ⟨_,both.1,add_sub_cancel_right _ _⟩,
          Finset.mem_image.mpr ⟨_,both.2,add_sub_cancel_right _ _⟩⟩
      · have t := retryPotential_translate B u
        have bnd : retryPotential B ≤ 2+retryPotential A := by
          linarith [potential_insert (insert u A) 0,potential_insert A u]
        have k := pow_le_pow_left₀ (by positivity : 0≤1+‖u‖) (add_le_add_left uj 1) 2
        have bound := mul_le_mul k bnd (retryPotential_nonneg B) (sq_nonneg (1+J))
        nlinarith only [t,bound,fac,mul_nonneg (sq_nonneg (1+J)) W]
    · change ¬(s((0,i),(u,j)) ∈ H ∨ _) at active
      apply hold; simp [tick,localTick,tab,active]

private theorem block_support (T : Table (Cell d) I L) (J : ℝ) (J0 : 0≤J)
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ J) (s : State)
    (A : Finset (Cell d)) (old : MarkSupport (A : Set (Cell d)) s.2.2) (rows : List Row) :
    ∃ U : Finset (Cell d), MarkSupport (U : Set (Cell d)) (run T s rows).2.2 ∧
      1+retryPotential U ≤ (3*(1+J)^2)^rows.length*(1+retryPotential A) := by
  induction rows generalizing A s with
  | nil => exact ⟨A,old,by simp⟩
  | cons r rs ih =>
    obtain ⟨U, mark, weight⟩ := support_advance T s r A old J J0 (step r s)
    obtain ⟨U', mark', weight'⟩ := ih (tick T r s) U mark
    refine ⟨U',mark',?_⟩
    rw [List.length_cons,pow_succ,mul_assoc]
    exact weight'.trans (mul_le_mul_of_nonneg_left weight (by positivity))

private theorem potential_union (A B : Finset (Cell d)) :
    retryPotential (A ∪ B) ≤ retryPotential A + retryPotential B := by
  have eq : retryPotential (A ∪ B) + retryPotential (A ∩ B) = retryPotential A + retryPotential B :=
    Finset.sum_union_inter
  linarith [retryPotential_nonneg (A ∩ B)]

/-- Both post-forcing markings admit a common support with a logarithmic budget inherited
from readiness at the retry start. The fixed factor depends only on step bound and block length. -/
theorem ready_block_support (T : Table (Cell d) I L) (J : ℝ) (J0 : 0≤J)
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ J)
    (i : I) (x : Cell d) (b cap : ℕ) (B K : ℝ) (p : List Row)
    (v : Fin (b^2) → Row) (t : ℕ) (live : t<recordedKill T i x cap b p v)
    (ready : jointUsable T i b B K p v t) (h : ℕ) (w : Fin h → Row) :
    let s := recordedState T i p p.length
    let D := {y | ‖y-s.1‖ ≤ (b:ℝ)/2}
    let q := (List.ofFn v).take t
    ∃ A : Finset (Cell d),
      MarkSupport (A : Set (Cell d)) (run T (run T (internalState D s) q) (List.ofFn w)).2.2 ∧
      MarkSupport (A : Set (Cell d)) (run T (run T (0,s.2.1,∅) q) (List.ofFn w)).2.2 ∧
      retryPotential A ≤ (3*(1+J)^2)^h*(2+(B+K+1)*Real.log (b^2:ℕ)) := by
  intro s D q
  obtain ⟨A,ha,va⟩ := ready_marked_support T i x b cap B p v live ready.1
  obtain ⟨B',hb,vb⟩ := ready_fresh_support T s.2.1 b K q ready.2
  obtain ⟨U,hu,wu⟩ := block_support T J J0 step _ A ha (List.ofFn w)
  obtain ⟨U',hu',wu'⟩ := block_support T J J0 step _ B' hb (List.ofFn w)
  refine ⟨U∪U',fun p q he => ⟨Finset.mem_union_left _ (hu p q he).1,Finset.mem_union_left _ (hu p q he).2⟩,
    fun p q he => ⟨Finset.mem_union_right _ (hu' p q he).1,Finset.mem_union_right _ (hu' p q he).2⟩,?_⟩
  rw [List.length_ofFn] at wu wu'
  have sum : (1+retryPotential A)+(1+retryPotential B') ≤ 2+(B+K+1)*Real.log (b^2:ℕ) := by linarith
  have both := mul_le_mul_of_nonneg_left sum (by positivity : 0≤(3*(1+J)^2)^h)
  linarith [potential_union U U']

#print axioms ready_block_support
#print axioms ready_marked_support
#print axioms ready_fresh_support
end ORRW.Theorem11.Coupling
