import ChildControllerRestriction
import PeriodicGraphStoppedVisits
import ParentControllerStep
import RecordedScaleComparison

/-! Visit maxima in ordinary parent windows. Use a deterministic horizon plus h+1
unused continuation rows. Cap and terminal tests may depend on the path. They only
restrict the failure event and are never included among the conditioning data. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal Topology
namespace ORRW.ParentWindowVisitBound
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.Occupation
open ORRW.ParentWindowTiling

section Times
variable {A : Type*}

private theorem same_prefix {N s : ℕ} {w v : Fin N → A} (agree : ∀ j : Fin N, j.val < s → w j = v j) :
    (List.ofFn w).take s = (List.ofFn v).take s := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hiN : i < N ∧ i < s := by simpa [Nat.lt_min, and_comm] using hi
    simpa only [List.getElem_take, List.getElem_ofFn] using agree ⟨i,hiN.1⟩ hiN.2

/-- Number of eligible ticks through t, inclusive. The state at tick i uses exactly
the first i proposal rows. -/
noncomputable def countThrough (hit : List A → Prop) (p : List A) (t : ℕ) :=
  ((Finset.range (t+1)).filter fun i => hit (p.take i)).card

private theorem count_congr (hit : List A → Prop) {p q : List A} {s t : ℕ}
    (h : p.take s = q.take s) (ht : t ≤ s) : countThrough hit p t = countThrough hit q t := by
  unfold countThrough
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hi' : i ≤ s := by have := Finset.mem_range.mp hi; omega
  have e := congrArg (List.take i) h
  rw [List.take_take, List.take_take, min_eq_left hi'] at e
  rw [e]

/-- Zero-based k-th visit, defaulting to N if fewer than k+1 visits occur before N. -/
noncomputable def visitTime (hit : List A → Prop) (N k : ℕ) (p : List A) : ℕ :=
  Nat.find (show ∃ t, t = N ∨ k < countThrough hit p t from ⟨N, Or.inl rfl⟩)

theorem visitTime_le (hit : List A → Prop) (N k : ℕ) (p : List A) :
    visitTime hit N k p ≤ N := Nat.find_min' _ (Or.inl rfl)

theorem visitTime_stop (hit : List A → Prop) (N k n : ℕ) :
    ProposalStoppingRule (fun w : Fin n → A => visitTime hit N k (List.ofFn w)) := by
  intro w v ha
  let s := visitTime hit N k (List.ofFn w)
  have eqp := same_prefix ha
  have eqc : ∀ t ≤ s, countThrough hit (List.ofFn w) t = countThrough hit (List.ofFn v) t :=
    fun t ht => count_congr hit eqp ht
  have spec : s = N ∨ k < countThrough hit (List.ofFn w) s := Nat.find_spec (show ∃ t, t = N ∨ k < countThrough hit (List.ofFn w) t from ⟨N, Or.inl rfl⟩)
  have hle : visitTime hit N k (List.ofFn v) ≤ s := by
    apply Nat.find_min'
    rwa [← eqc s le_rfl]
  apply le_antisymm hle
  apply Nat.find_min'
  have h := Nat.find_spec (show ∃ t, t = N ∨ k < countThrough hit (List.ofFn v) t from ⟨N, Or.inl rfl⟩)
  change visitTime hit N k (List.ofFn v) = N ∨ _ at h
  rwa [eqc _ hle]

theorem visitTime_hits (hit : List A → Prop) (N k : ℕ) (p : List A)
    (ht : visitTime hit N k p < N) : hit (p.take (visitTime hit N k p)) := by
  let s := visitTime hit N k p
  have spec : k < countThrough hit p s := (Nat.find_spec (show ∃ t, t = N ∨ k < countThrough hit p t from ⟨N, Or.inl rfl⟩)).resolve_left (Nat.ne_of_lt ht)
  apply Classical.byContradiction
  intro no
  change ¬ hit (p.take s) at no
  cases hs : s with
  | zero =>
    rw [hs] at spec no
    have hn : ¬ hit [] := by simpa using no
    simp [countThrough, Finset.filter_singleton, hn] at spec
  | succ t =>
    have hprev : ¬ (t = N ∨ k < countThrough hit p t) :=
      Nat.find_min (show ∃ u, u = N ∨ k < countThrough hit p u from ⟨N, Or.inl rfl⟩)
        (show t < s by omega)
    apply hprev
    right
    rw [hs] at spec no
    unfold countThrough at spec ⊢
    rw [Finset.range_succ, Finset.filter_insert, if_neg no] at spec
    exact spec

end Times

section Windows
variable {G I L : Type*} [AddCommGroup G]
local notation "Row" => Rows I L
local notation "State" => G × I × Marks G I

/-- Ordinary windows can only start in B. Every word of length at most h started there
stays in the parent domain, so a controller called only upon exit cannot intervene. -/
theorem record_agrees (T : Table G I L) (Y : List Row → State) (D B : Set G) (h : ℕ)
    (step : ∀ p r, (tick T r (Y p)).1 ∈ D → Y (p ++ [r]) = tick T r (Y p))
    (inside : ∀ z : State, z.1 ∈ B → ∀ q : List Row, q.length ≤ h → (run T z q).1 ∈ D)
    (p : List Row) (hp : (Y p).1 ∈ B) (q : List Row) (hq : q.length ≤ h) :
    Y (p ++ q) = run T (Y p) q := by
  induction q using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton q r ih =>
    have hl : q.length + 1 ≤ h := by simpa using hq
    have eq := ih (by omega)
    have e : run T (Y p) (q ++ [r]) = tick T r (run T (Y p) q) := by simp [run, List.foldl_append]
    have hin := inside (Y p) hp (q ++ [r]) hq
    rw [e, ← eq] at hin ⊢
    rw [← List.append_assoc, step _ _ hin]

/-- The buffer condition can be checked deterministically using the jump bound. -/
theorem buffer_of_step_bound [PseudoMetricSpace G] (T : Table G I L) (D B : Set G)
    (h : ℕ) (J : ℝ) (hJ : 0 ≤ J) (step : ∀ r z, dist (tick T r z).1 z.1 ≤ J)
    (buffer : ∀ x ∈ B, Metric.closedBall x ((h : ℝ)*J) ⊆ D) :
    ∀ z : State, z.1 ∈ B → ∀ q : List Row, q.length ≤ h → (run T z q).1 ∈ D := by
  intro z hz q hq
  apply buffer _ hz
  exact (ORRW.ChildRestriction.run_dist T J step q z).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hJ)

private theorem suffix_prefix {A : Type*} {n s h j : ℕ} (fit : s+h ≤ n)
    (w : Fin n → A) (hj : j ≤ h) :
    (List.ofFn w).take (s+j) = (List.ofFn w).take s ++
      (List.ofFn (proposalSuffix s h fit w)).take j := by
  apply List.ext_getElem
  · simp [min_eq_left (show s+j ≤ n by omega), min_eq_left (show s ≤ n by omega), min_eq_left hj]
  · intro i hi hi'
    by_cases his : i < s
    · rw [List.getElem_append_left (by simpa [min_eq_left (show s ≤ n by omega)] using his)]
      simp
    · rw [List.getElem_append_right (by simp [min_eq_left (show s ≤ n by omega)]; omega)]
      simp only [List.getElem_take, List.getElem_ofFn, List.length_take, List.length_ofFn,
        min_eq_left (show s ≤ n by omega), proposalSuffix]
      congr 1
      apply Fin.ext
      change i = s + (i - s)
      omega

private theorem visits_le {X : Type*} (x y : ℕ → X) (u : X) (h : ℕ)
    (eq : ∀ i < h, x i = y i) : cellVisits x u h ≤ cellVisits y u (h+1) := by
  have pre : ∀ j ≤ h, cellVisits x u j = cellVisits y u j := by
    intro j; induction j with
    | zero => simp [cellVisits]
    | succ j ih =>
      intro hj
      rw [cellVisits, cellVisits, ih (by omega), eq j (by omega)]
  rw [pre h le_rfl, cellVisits]
  omega

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Test only windows whose last observed tick precedes the terminal tick. -/
noncomputable def windowFail (Y : List Row → State) (B : Set G) (N h k : ℕ)
    (cap : (Fin (N+(h+1)) → Row) → ℕ) : Set (Fin (N+(h+1)) → Row) :=
  {w | let s := visitTime (fun p => (Y p).1 ∈ B) N k (List.ofFn w)
       s < N ∧ s+h ≤ min N (cap w) ∧
         ∃ u, (h:ℝ)^(0.6:ℝ) <
           cellVisits (fun j => (Y ((List.ofFn w).take (s+j))).1) u h}

theorem window_bound (T : Table G I L) (Y : List Row → State) (D B : Set G) (N h : ℕ)
    (step : ∀ p r, (tick T r (Y p)).1 ∈ D → Y (p ++ [r]) = tick T r (Y p))
    (inside : ∀ z : State, z.1 ∈ B → ∀ q : List Row, q.length ≤ h → (run T z q).1 ∈ D)
    (ν : Measure Row) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 ≤ ε)
    (site : ∀ z : State, (iid ν (h+1)).real {w | ∃ u, (h:ℝ)^(0.6:ℝ) <
      cellVisits (markedProposalCell T z w) u (h+1)} ≤ ε)
    (k : ℕ) (cap : (Fin (N+(h+1)) → Row) → ℕ) :
    (iid ν (N+(h+1))).real (windowFail Y B N h k cap) ≤ ε := by
  classical
  let n := N+(h+1)
  let μ := iid ν n
  let hit := fun p => (Y p).1 ∈ B
  let τ := fun w : Fin n → Row => visitTime hit N k (List.ofFn w)
  let hist := stoppedProposalHistory τ
  let W := windowFail Y B N h k cap
  have stop : ProposalStoppingRule τ := visitTime_stop hit N k n
  let A := fun i : Set.range hist => hist ⁻¹' {i.val}
  have hm : ∀ i, MeasurableSet (A i) := fun _ => (Set.to_countable _).measurableSet
  have dis : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun w hi hj => hij (Subtype.ext ((show hist w = i.val from hi).symm.trans hj))
  have cover : W ∩ Set.univ ⊆ ⋃ i, A i := fun w _ => Set.mem_iUnion.mpr ⟨⟨hist w, ⟨w,rfl⟩⟩,rfl⟩
  have res := ORRW.RecordedScaleComparison.start_failure_of_atoms μ A hm dis W Set.univ
    (Set.to_countable _).measurableSet cover ε hε
  simp only [Set.inter_univ] at res
  apply res
  rintro ⟨_,w₀,rfl⟩
  let S := hist ⁻¹' {hist w₀}
  change μ.real (S ∩ W) ≤ ε * μ.real S
  by_cases pos : μ S = 0
  · simp [measureReal_def, pos, measure_inter_null_of_null_left _ pos]
  let P := ProbabilityTheory.cond μ S
  let s := τ w₀
  have fit : s + (h+1) ≤ n := Nat.add_le_add_right (visitTime_le hit N k _) _
  let read := proposalSuffix (A := Row) s (h+1) fit
  let z := Y ((List.ofFn w₀).take s)
  let bad := {v : Fin (h+1) → Row | ∃ u, (h:ℝ)^(0.6:ℝ) < cellVisits (markedProposalCell T z v) u (h+1)}
  have pres : MeasurePreserving read P (iid ν (h+1)) := stoppedSuffixLaw ν τ stop w₀ fit pos
  have incl : W ≤ᵐ[P] read ⁻¹' bad := by
    filter_upwards [ae_cond_mem (μ := μ) (Set.to_countable S).measurableSet] with w hw
    intro hW
    obtain ⟨hlt, _, u, hu⟩ := hW
    have e : hist w = hist w₀ := hw
    have time : τ w = s := congrArg Prod.fst e
    have pre : (List.ofFn w).take s = (List.ofFn w₀).take s := by
      simpa only [hist, stoppedProposalHistory, time] using congrArg Prod.snd e
    have hz := visitTime_hits hit N k (List.ofFn w) hlt
    change hit ((List.ofFn w).take (τ w)) at hz
    rw [time] at hz
    change _ ∈ read ⁻¹' bad
    let x := fun j => (Y ((List.ofFn w).take (τ w+j))).1
    let y := markedProposalCell T z (read w)
    have path : ∀ j < h, x j = y j := by
      intro j hj
      change (Y ((List.ofFn w).take (τ w+j))).1 = (run T z ((List.ofFn (read w)).take j)).1
      rw [time, suffix_prefix fit w (by omega : j ≤ h+1)]
      have agree := record_agrees T Y D B h step inside ((List.ofFn w).take s) hz
        ((List.ofFn (read w)).take j) (by simp; omega)
      rw [agree, pre]
    refine ⟨u, lt_of_lt_of_le hu ?_⟩
    exact_mod_cast visits_le x y u h path
  have hb : P.real W ≤ ε := by
    have hh := measure_mono_ae incl
    have eb := Measure.map_apply (μ := P) pres.measurable (Set.to_countable bad).measurableSet
    rw [← eb, pres.map_eq] at hh
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hh).trans (site z)
  have ident := cond_mul_eq_inter (Set.to_countable S).measurableSet W μ
  rw [measureReal_def, ← ident, ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_right hb ENNReal.toReal_nonneg

/-- The parent conclusion uniformly over finite histories and legal controller responses.
The geometry, trigger estimate and deterministic covering of failure are explicit inputs. -/
def ParentBudget (T : Table G I L) (ν : Measure Row) (C0 P R : ℝ) : Prop :=
  ∀ (N : ℕ) (Y : List Row → State) (D B : Set G)
    (cap : (Fin (N+(hScale R+1)) → Row) → ℕ),
    (∀ p r, (tick T r (Y p)).1 ∈ D → Y (p ++ [r]) = tick T r (Y p)) →
    (∀ z : State, z.1 ∈ B → ∀ q : List Row, q.length ≤ hScale R → (run T z q).1 ∈ D) →
    ∀ Trig Fail : Set (Fin (N+(hScale R+1)) → Row),
    (iid ν _).real Trig ≤ 3 * R ^ (-(P+5)) →
    Fail ⊆ Trig ∪ ⋃ k ∈ Finset.range ⌈C0 * R^2 * Real.log R⌉₊, windowFail Y B N (hScale R) k cap →
    (iid ν _).real Fail ≤ R ^ (-P)

theorem parent_budget (T : Table G I L) (ν : Measure Row) [IsProbabilityMeasure ν]
    {C0 P R : ℝ} (hC0 : 0 ≤ C0) (hP : 0 ≤ P) (hR : max 2 (C0+2) ≤ R)
    (site : ∀ z : State, (iid ν (hScale R+1)).real {w | ∃ u, (hScale R:ℝ)^(0.6:ℝ) <
      cellVisits (markedProposalCell T z w) u (hScale R+1)} ≤ (hScale R:ℝ)^(-(25*(P+9)))) :
    ParentBudget T ν C0 P R := by
  intro N Y D B cap step inside Trig Fail hTrig hFail
  exact ORRW.ParentControllerStep.parent_step (iid ν _) hC0 hP hR Trig _ Fail hTrig
    (fun k _ => window_bound T Y D B N (hScale R) step inside ν
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) site k cap) hFail

end Windows

open ORRW.Theorem11 ORRW.Theorem11.JumpClock ORRW.Theorem11.JumpClock.PeriodicGraph

/-- The uniform ordinary marked-window law at the parent window length. -/
theorem periodic_window_site {d : ℕ} (hd : 3 ≤ d) {I : Type*} [Fintype I] [Nonempty I]
    (g : SimpleGraph ((Fin d → ℤ) × I)) [g.LocallyFinite]
    (hc : g.Connected) (htrans : TranslationInvariant g) (A : ℝ) :
    letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    let Λ := ofSimpleGraph g hc
    letI : NeZero (2 * Λ.Δ) := ⟨Λ.two_Δ_ne_zero⟩
    ∀ᶠ R : ℝ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1/2 ≤ a.toReal →
      ∀ z : (Fin d → ℤ) × I × Marks (Fin d → ℤ) I,
      (iid (tickLaw I (Fin (2 * Λ.Δ)) a ha) (hScale R+1)).real {w | ∃ u,
        (hScale R:ℝ)^(0.6:ℝ) < cellVisits (markedProposalCell Λ.table z w) u (hScale R+1)}
          ≤ (hScale R:ℝ)^(-A) := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let Λ := ofSimpleGraph g hc
  letI : NeZero (2 * Λ.Δ) := ⟨Λ.two_Δ_ne_zero⟩
  have large : Tendsto hScale atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.04))
  have visits := stoppedCellVisits hd g hc htrans A
  filter_upwards [large.eventually visits] with R bound
  intro a ha half z
  let h := hScale R
  let τ := fun _ : Fin (h+1) → Rows I (Fin (2*Λ.Δ)) => (0 : ℕ)
  let w₀ : Fin (h+1) → Rows I (Fin (2*Λ.Δ)) := fun _ _ => (0,false)
  have stop : ProposalStoppingRule τ := fun _ _ _ => rfl
  have allHist : stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀} = Set.univ := by
    ext w
    simp [stoppedProposalHistory, τ]
  have one := bound a ha half z (h+1) τ stop w₀ (by simp [τ, h])
  simp only [allHist, measure_univ, one_ne_zero, ne_eq, not_false_eq_true, cond_univ,
    forall_const, τ, Nat.zero_add] at one
  exact one

/-- Large-scale parent bound on a connected, translation-invariant periodic graph.
The cutoff in R is independent of the initial marks, horizon, controller and reinforcement
throughout the interval [1/2,1]. -/
theorem periodic_parent_budget {d : ℕ} (hd : 3 ≤ d) {I : Type*} [Fintype I] [Nonempty I]
    (g : SimpleGraph ((Fin d → ℤ) × I)) [g.LocallyFinite]
    (hc : g.Connected) (htrans : TranslationInvariant g) (C0 P : ℝ) (hC0 : 0 ≤ C0) (hP : 0 ≤ P) :
    letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    let Λ := ofSimpleGraph g hc
    letI : NeZero (2 * Λ.Δ) := ⟨Λ.two_Δ_ne_zero⟩
    ∀ᶠ R : ℝ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1/2 ≤ a.toReal →
      ParentBudget Λ.table (tickLaw I (Fin (2 * Λ.Δ)) a ha) C0 P R := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let Λ := ofSimpleGraph g hc
  letI : NeZero (2 * Λ.Δ) := ⟨Λ.two_Δ_ne_zero⟩
  filter_upwards [periodic_window_site hd g hc htrans (25*(P+9)),
    eventually_ge_atTop (max 2 (C0+2))] with R site hR
  intro a ha half
  exact parent_budget Λ.table _ hC0 hP hR (site a ha half)

#print axioms visitTime_stop
#print axioms window_bound
#print axioms periodic_parent_budget
end ORRW.ParentWindowVisitBound
