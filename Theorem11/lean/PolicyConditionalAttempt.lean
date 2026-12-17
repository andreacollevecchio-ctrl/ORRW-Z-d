import PolicyRetryMarkSupport
import GlobalSpliceRetry
import PolicyExcursionCap

/-! A single synchronized attempt from a marked policy cut, conditional on its later retry history. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization ORRW.PolicyRecord ORRW.ChildRestriction
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation

open private ORRW.Theorem11.Coupling.block_support ORRW.Theorem11.Coupling.potential_union
  from RecordedReadySupport
open private ORRW.Theorem11.Coupling.splice_support from GlobalSpliceRetry

variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

/-- A cap on previous visits pays for all distinct retained cells in the test ball,
with one place allowed for the pending departure. -/
theorem policy_domain_card (C : Conc (Cell d)) (x : CRec (Cell d) I)
    (D : Set (Cell d)) (sub : D ⊆ Metric.ball C.S.u C.S.R) (live : ¬ cpConc C x.2) :
    ((policyCells x).filter (· ∈ D)).card ≤ C.M := by
  let visits := x.2.filter (fun z => decide (z.1 ∈ Metric.ball C.S.u C.S.R))
  have hlen : visits.length < C.M := not_le.mp live
  have incl : (policyCells x).filter (· ∈ D) ⊆ insert x.1.1 (visits.map Prod.fst).toFinset := by
    intro y hy
    obtain ⟨h,Dy⟩ := Finset.mem_filter.mp hy
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.mem_insert_self _ _
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨z,List.mem_filter.mpr ⟨hz,decide_eq_true (sub Dy)⟩,rfl⟩))
  have h := (Finset.card_le_card incl).trans (Finset.card_insert_le _ _)
  have hlist := (visits.map Prod.fst).toFinset_card_le
  rw [List.length_map] at hlist
  omega

private theorem policy_run_of_landings (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p q : List Row)
    (stay : ∀ k ≤ q.length, (run T (policyAt P p).1 (q.take k)).1 ∈ Metric.closedBall c (4*(R:ℝ))) :
    (policyAt P (p++q)).1 = run T (policyAt P p).1 q := by
  induction q using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton q row ih =>
    have prev := ih (by
      intro k hk
      simpa only [List.take_append_of_le_length hk] using stay k (by simp; omega))
    have land := stay (q++[row]).length le_rfl
    rw [List.take_length,run_snoc,← prev] at land
    rw [← List.append_assoc,run_snoc,← prev]
    exact policyAt_step (freshSetup T _) _ _ P _ _ land

/-- The forcing and agreement probability for an arbitrary integer word length.
Readiness is the concrete controller test on its retained record at the observed retry;
the fresh comparison uses its own ready trace. The previous Green horizon is m-1. -/
theorem policy_attempt_of_relaxed {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i)) (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (J : ℝ) (hnJ : 0 ≤ J) (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ J)
    (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (p : List Row) (h m : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (start kill : (Fin m → Row) → ℕ) (stop : ProposalStoppingRule start)
    (hs : ∀ v, start v ≤ m) (hk : ∀ v, kill v ≤ m) (w : Fin m → Row)
    (live : start w < kill w) (D : Set (Cell d))
    (child : D ⊆ Metric.closedBall c (4*(R:ℝ))) (domain : D ⊆ Metric.ball C.S.u C.S.R)
    (b K Cg α : ℝ) (hb : 0 < b) (small : b < C.rho*C.S.R) (hCg : 0 ≤ Cg)
    (Gr : GreenBound T a ha Cg (m-1)) :
    let s := (policyAt P p).1
    let q := (List.ofFn w).take (start w)
    let x := policyAt P (p++q)
    let V := (3*(1+J)^2)^h *
      (2 + C.K*Real.log C.S.R + (C.M:ℝ)/b^2 + (K+1)*Real.log m)
    let law := words (tickLaw I L a ha) m
    let atom := stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}
    let force := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    (∀ v t, t < kill v → (run T s ((List.ofFn v).take t)).1 ∈ D) →
    Relaxed C (x.2 ++ [x.1]) x.2.length → (¬ cpConc C x.2) →
    spliceReady T s.2.1 m K q → 2*(1-a.toReal)*Cg*V ≤ α*Real.log m → law atom ≠ 0 →
    0 < force ∧ force * Real.exp (-(α*Real.log m)) ≤
      (ProbabilityTheory.cond law atom).real (successfulAttempt T s G.label h start kill) := by
  intro s q x V law atom force stay ready precap fresh budget mass
  have confined (k : ℕ) (h : k ≤ q.length) : (run T s (q.take k)).1 ∈ D := by
    have kt : k ≤ start w := h.trans (by simp [q])
    simpa only [q,List.take_take,min_eq_left kt] using stay w k (kt.trans_lt live)
  have eq := policy_run_of_landings T i R N c C P p q (fun k h => child (confined k h))
  have restricted : run T (internalState D s) q = internalState D x.1 := by
    rw [internal_run T D s q confined]; exact congrArg (internalState D) eq.symm
  obtain ⟨S,marks,potential⟩ := policy_internal_support T i R N c C P (p++q) D child
  have localWeight := relaxed_policy_potential C x D hb small ready
  have card : ((((policyCells x).filter (· ∈ D)).card : ℕ) : ℝ) ≤ (C.M:ℝ) := by
    exact_mod_cast policy_domain_card C x D domain precap
  have weight : retryPotential S ≤ C.K*Real.log C.S.R + (C.M:ℝ)/b^2 :=
    potential.le.trans (localWeight.trans (add_le_add_left (div_le_div_of_nonneg_right card (sq_nonneg b)) _))
  obtain ⟨Fset,fmarks,fw⟩ := ORRW.Theorem11.Coupling.splice_support T s.2.1 m K q fresh
  have both (z : Fin h → Row) :
      ∃ U : Finset (Cell d), MarkSupport (↑U) (run T (run T (internalState D s) q) (List.ofFn z)).2.2 ∧
        MarkSupport (↑U) (run T (run T (0,s.2.1,∅) q) (List.ofFn z)).2.2 ∧ retryPotential U ≤ V := by
    rw [restricted]
    obtain ⟨U,u,wu⟩ := ORRW.Theorem11.Coupling.block_support T J hnJ step (internalState D x.1) S marks (List.ofFn z)
    obtain ⟨U',u',wu'⟩ := ORRW.Theorem11.Coupling.block_support T J hnJ step _ Fset fmarks (List.ofFn z)
    refine ⟨U ∪ U', fun v y hv => ⟨Finset.mem_union_left _ (u v y hv).1,Finset.mem_union_left _ (u v y hv).2⟩,
      fun v y hv => ⟨Finset.mem_union_right _ (u' v y hv).1,Finset.mem_union_right _ (u' v y hv).2⟩,?_⟩
    rw [List.length_ofFn] at wu wu'
    have tot := mul_le_mul_of_nonneg_left (add_le_add weight fw) (by positivity : 0 ≤ (3*(1+J)^2)^h)
    dsimp only [V]
    linarith only [wu,wu',tot,ORRW.Theorem11.Coupling.potential_union U U']
  choose U H using both
  have low := attempt_clause_of_previous_green G noLoop a ha weak holdHalf (internalState D s)
    h m (m+(h+m)) le_rfl height start kill stop hs hk w U Cg V α hCg Gr (fun z _ => H z) budget mass
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond law atom) := cond_isProbabilityMeasure mass
  exact ⟨low.1,low.2.trans (measureReal_mono (μ := ProbabilityTheory.cond law atom)
    (internal_success_subset T D s G.label h start kill stay))⟩

end ORRW.Theorem11.Coupling
