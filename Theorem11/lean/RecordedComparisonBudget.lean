import RecordedComparisonAtom
import ParentWindowVisitBound

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ParentWindowVisitBound
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

private noncomputable def visitRank {A : Type*} (hit : List A → Prop) (p : List A) (t : ℕ) :=
  ((Finset.range t).filter (fun k => hit (p.take k))).card

private theorem visitRank_time {A : Type*} (hit : List A → Prop) (p : List A) {t N : ℕ}
    (live : t<N) (present : hit (p.take t)) :
    visitTime hit N (visitRank hit p t) p = t := by
  let k := visitRank hit p t
  have h : k < countThrough hit p t := by
    simp [k,visitRank,countThrough,Finset.range_succ,Finset.filter_insert,present]
  apply le_antisymm (Nat.find_min' _ (Or.inr h))
  apply le_of_not_gt
  intro early
  change visitTime hit N k p < t at early
  have spec := Nat.find_spec (show ∃ u, u=N ∨ k<countThrough hit p u from ⟨N,Or.inl rfl⟩)
  change visitTime hit N k p=N ∨ k<countThrough hit p (visitTime hit N k p) at spec
  rcases spec with eq | excess
  · omega
  · have le : countThrough hit p (visitTime hit N k p) ≤ k :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono early))
    omega

def recordedHit (T : Table (Cell d) I L) (i : I) (x : Cell d) (b : ℕ) (p : List Row) :=
  ‖(run T (0,i,∅) p).1-x‖ ≤ (b:ℝ)/4

noncomputable def recordedStart (T : Table (Cell d) I L) (i : I) (x : Cell d) (b n k : ℕ)
    {N : ℕ} (w : Fin N → Row) := visitTime (recordedHit T i x b) (n+1) k (List.ofFn w)

def failureBy (T : Table (Cell d) I L) (i : I) (x : Cell d) (cap : ℕ → ℕ) (b n : ℕ)
    {N : ℕ} : Set (Fin N → Row) :=
  {w | ∃ t ≤ n, recordedFailure T i x cap b ((List.ofFn w).take t)}

theorem failureBy_cover (T : Table (Cell d) I L) (i : I) (x : Cell d) (cap : ℕ → ℕ)
    (b n N : ℕ) (hn : n≤N) :
    failureBy T i x cap b n ⊆ ⋃ k ∈ Finset.range (cap b),
      ({w | recordedStart T i x b n k w ≤ n} ∩
        recordedStartFail T i x b (cap b) (recordedStart T i x b n k (N := N))) := by
  rintro w ⟨t,ht,k,hw⟩
  let p := List.ofFn w
  have len : (p.take t).length = t := by simp [p,min_eq_left (ht.trans hn)]
  have cut : k≤t := hw.1.trans len.le
  let h := t-k
  have time : k+h=t := by dsimp [h]; omega
  have flag : recordedAt T i x (cap b) b k (p.take (k+h)) := time.symm ▸ hw
  have args := (recordedAt_iff T i x p (cap b) b k h (by simp [p,time]; omega)).1 flag
  let hit := recordedHit T i x b
  let a := visitRank hit p k
  have orig : recordedStart T i x b n a w = k :=
    visitRank_time hit p (by omega) args.2.1
  have rank_le : a ≤ radialVisitCount (fun u => ‖pos T i p u-x‖) b (k+h) := by
    apply Finset.card_le_card
    intro u hu
    obtain ⟨ur,inner⟩ := Finset.mem_filter.mp hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ur; omega),?_⟩
    change ‖pos T i p u-x‖ ≤ (b:ℝ)/4 at inner
    change ‖pos T i p u-x‖ ≤ (b:ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) b]
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt rank_le args.2.2.1),?_,⟩⟩
  constructor
  · change recordedStart T i x b n a w ≤ n
    omega
  · refine ⟨h,args.1,?_,?_⟩
    · omega
    · rwa [orig]

/-- Every live start has enough continuation-ready ticks in each full retry window.
The cap and exit clock are recomputed from exactly the rows used by that comparison. -/
def recordedWindows (T : Table (Cell d) I L) (i : I) (x : Cell d) (B : ℝ)
    (cap b n N : ℕ) (pad : n+1+b^2 ≤ N) : Set (Fin N → Row) :=
  {w | ∀ k < cap, let τ := recordedStart T i x b n k (N := N)
       let fit : τ w+b^2 ≤ N := Nat.le_trans (Nat.add_le_add_right (visitTime_le _ _ _ _) _) pad
       τ w ≤ n → proposalSuffix (τ w) (b^2) fit w ∈
         contWindows T i x b cap B ((List.ofFn w).take (τ w))}

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Remaining probability estimates at a live start. These are the per-attempt
Green/synchronization bound and the ordinary fresh child test bounds, including
the cover by finitely many reachable centres. -/
def RecordedLocalInputs (T : Table (Cell d) I L) (i : I) (ν : Measure Row) (x : Cell d)
    (B K C P c α : ℝ) (L₀ : ℕ) (lab : I → L) (cap b : ℕ) (p : List Row) : Prop :=
  let s := recordedState T i p p.length
  let ready := jointUsable T i b B K p
  let fail := recordedAttempt T s lab L₀ (m := b^2)
  let kill := recordedKill T i x cap b p (m := b^2)
  let μ := iid ν (b^2)
  (∀ k < ⌈((b^2:ℕ):ℝ)^(0.003:ℝ)⌉₊, ∀ w : Fin (b^2) → Row,
    let a := fun v => retryStartTick (ready v) (fail v) (kill v) k
    let H := stoppedProposalHistory a ⁻¹' {stoppedProposalHistory a w}
    a w < kill w → μ H ≠ 0 → c*Real.exp (-(α*Real.log (b^2:ℕ))) ≤
      (ProbabilityTheory.cond μ H).real (successfulAttempt T s lab L₀ a kill)) ∧
  ∃ U : Finset (Cell d), (U.card:ℝ) ≤ C*(((b^2:ℕ):ℝ)+1)^d ∧
    (∀ v : Fin (b^2) → Row, ∀ t ≤ b^2, pos T s.2.1 (List.ofFn v) t ∈ U) ∧
    (∀ u ∈ U, μ.real (freshCentreBad T s.2.1 K (b^2) u) ≤ (freshB (b^2):ℝ)^(-P))

private theorem suffix_at_eq {A : Type*} {N m s t : ℕ} (w : Fin N → A)
    (hs : s+m ≤ N) (ht : t+m ≤ N) (e : s=t) :
    proposalSuffix s m hs w = proposalSuffix t m ht w := by
  subst t
  rfl

set_option maxHeartbeats 500000 in
theorem recorded_comparison_budget (T : Table (Cell d) I L) (i : I) (ν : Measure Row)
    [IsProbabilityMeasure ν] (x : Cell d) (B K J C P c α : ℝ) (L₀ : ℕ) (lab : I → L)
    (hK : 0≤K) (hJ : 0≤J) (step : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ J)
    (hC : 0≤C) (hP : 2*(1000+(d:ℝ)) < P) (hc : 0<c) (hα : α ≤ 0.0005) :
    ∀ᶠ b : ℕ in atTop, ∀ (cap : ℕ → ℕ) (n N : ℕ) (pad : n+1+b^2≤N),
    (∀ k < cap b, ∀ w : Fin N → Row, let t := recordedStart T i x b n k w
      t≤n → RecordedLocalInputs T i ν x B K C P c α L₀ lab (cap b) b ((List.ofFn w).take t)) →
    (iid ν N).real (recordedWindows T i x B (cap b) b n N pad)ᶜ ≤ (b:ℝ)^(-400:ℝ) →
    (iid ν N).real (failureBy T i x cap b n) ≤ (b:ℝ)^(-400:ℝ)+(cap b:ℝ)*(b:ℝ)^(-200:ℝ) := by
  filter_upwards [recorded_atom_probability T i ν x B K J C P c α L₀ lab hK hJ step hC hP hc hα] with b atom
  intro cap n N pad inputs goodCost
  let τ := fun k => recordedStart T i x b n k (N := N)
  let hist := fun k => stoppedProposalHistory (τ k)
  let A := fun k (u : Set.range (hist k)) => hist k ⁻¹' {u.val}
  let F := fun k => {w | τ k w ≤ n} ∩ recordedStartFail T i x b (cap b) (τ k)
  let G := recordedWindows T i x B (cap b) b n N pad
  apply (measureReal_mono (μ := iid ν N) (failureBy_cover T i x cap b n N (by omega))).trans
  refine ORRW.RecordedScaleComparison.comparison_C_of_observed_starts (iid ν N) b (cap b) F G _ A
    (fun _ _ _ => (Set.to_countable _).measurableSet) ?_ (fun _ _ => (Set.to_countable _).measurableSet) ?_ goodCost ?_
  · intro k hk u v ne
    exact Set.disjoint_left.mpr fun w hu hv => ne (Subtype.ext ((show hist k w = u.val from hu).symm.trans hv))
  · intro k hk w _
    exact Set.mem_iUnion.mpr ⟨⟨hist k w,⟨w,rfl⟩⟩,rfl⟩
  · rintro k hk ⟨_,w₀,rfl⟩
    let S := hist k ⁻¹' {hist k w₀}
    change (iid ν N).real (S ∩ (F k ∩ G)) ≤ _ * (iid ν N).real S
    have time {w} (hw : w∈S) : τ k w=τ k w₀ := congrArg Prod.fst (show hist k w=hist k w₀ from hw)
    by_cases live : τ k w₀ ≤ n
    · have fit : τ k w₀+b^2 ≤ N := by omega
      obtain ⟨chance,U,card,sites,bad⟩ := inputs k hk w₀ live
      have bound := atom (cap b) N (τ k) (visitTime_stop _ _ _ _) w₀ fit chance U card sites bad
      apply le_trans _ bound
      apply measureReal_mono
      rintro w ⟨hw,⟨hwLive,hwFail⟩,hwGood⟩
      refine ⟨hw,hwFail,?_⟩
      have gw := hwGood k hk hwLive
      have tim := time hw
      have eq := congrArg Prod.snd (show hist k w=hist k w₀ from hw)
      change (List.ofFn w).take (τ k w) = (List.ofFn w₀).take (τ k w₀) at eq
      change proposalSuffix (τ k w) _ _ w ∈ contWindows _ _ _ _ _ _ ((List.ofFn w).take (τ k w)) at gw
      rw [eq] at gw
      have idRead := suffix_at_eq w (Nat.le_trans (Nat.add_le_add_right (visitTime_le _ _ _ _) _) pad :
        τ k w+b^2≤N) fit tim
      change proposalSuffix (τ k w₀) (b^2) fit w ∈
        contWindows T i x b (cap b) B ((List.ofFn w₀).take (τ k w₀))
      exact Set.mem_of_eq_of_mem idRead.symm gw
      exact measure_ne_top _ _
    · have empty : S ∩ (F k ∩ G) = ∅ := Set.eq_empty_iff_forall_not_mem.mpr fun w hw =>
        live ((time hw.1) ▸ hw.2.1.1)
      rw [empty,measureReal_empty]
      positivity

#print axioms failureBy_cover
#print axioms recorded_comparison_budget
end ORRW.Theorem11.Coupling
