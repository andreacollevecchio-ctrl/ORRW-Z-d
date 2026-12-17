/-
  Outer-entrance comparison on proposal histories.

  Outer-region pieces of the marked-fresh attempt estimate.

  * `policyCells_card_le`, `policyCells_filter_card_le`: the retained cells of a record are at most its
    length plus the pending cell.
  * `policy_attempt_of_relaxed_card`: `policy_attempt_of_relaxed` with the parent-ball hypotheses
    (`D ⊆ ball C.S.u C.S.R` and `¬ cpConc C x.2`, used only to bound the number of retained cells of `D`)
    replaced by an explicit bound `Mc` on that number.  The proof is the checked one; the only line that
    changes is the cell-count step.  `D ⊆ closedBall c (4R)` (the child) is unchanged, and
    `policy_internal_support` already ties all marks with both endpoints in the child to the record.
  * `retained_card_of_not_violated`, `far_potential_of_not_violated`: on the live prefix of the occupation
    test the retained ticks number at most `Clog R² log R`, and for every pole `z` with
    `‖z‖ ≤ (t - ξ/2) R` the retained cells at distance at least `D r` from `z` have potential
    `Σ (1+|y-z|)^-2 ≤ 2 Clog log R`, at every horizon `n`.
-/
import PolicyConditionalAttempt
import PolicyLogOccupation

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

theorem policyCells_card_le (x : CRec (Cell d) I) : (policyCells x).card ≤ x.2.length + 1 := by
  unfold policyCells
  have h1 := Finset.card_insert_le x.1.1 (x.2.map Prod.fst).toFinset
  have h2 := List.toFinset_card_le (x.2.map Prod.fst)
  rw [List.length_map] at h2
  omega

theorem policyCells_filter_card_le (x : CRec (Cell d) I) (D : Set (Cell d)) :
    ((policyCells x).filter (· ∈ D)).card ≤ x.2.length + 1 :=
  (Finset.card_filter_le _ _).trans (policyCells_card_le x)

private theorem policy_run_of_landings_outer (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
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
theorem policy_attempt_of_relaxed_card {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i)) (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (J : ℝ) (hnJ : 0 ≤ J) (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ J)
    (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (p : List Row) (h m : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (start kill : (Fin m → Row) → ℕ) (stop : ProposalStoppingRule start)
    (hs : ∀ v, start v ≤ m) (hk : ∀ v, kill v ≤ m) (w : Fin m → Row)
    (live : start w < kill w) (D : Set (Cell d))
    (child : D ⊆ Metric.closedBall c (4*(R:ℝ))) (Mc : ℝ)
    (b K Cg α : ℝ) (hb : 0 < b) (small : b < C.rho*C.S.R) (hCg : 0 ≤ Cg)
    (Gr : GreenBound T a ha Cg (m-1)) :
    let s := (policyAt P p).1
    let q := (List.ofFn w).take (start w)
    let x := policyAt P (p++q)
    let V := (3*(1+J)^2)^h *
      (2 + C.K*Real.log C.S.R + Mc/b^2 + (K+1)*Real.log m)
    let law := words (tickLaw I L a ha) m
    let atom := stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}
    let force := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    (∀ v t, t < kill v → (run T s ((List.ofFn v).take t)).1 ∈ D) →
    Relaxed C (x.2 ++ [x.1]) x.2.length →
    ((((policyCells x).filter (· ∈ D)).card : ℕ) : ℝ) ≤ Mc →
    spliceReady T s.2.1 m K q → 2*(1-a.toReal)*Cg*V ≤ α*Real.log m → law atom ≠ 0 →
    0 < force ∧ force * Real.exp (-(α*Real.log m)) ≤
      (ProbabilityTheory.cond law atom).real (successfulAttempt T s G.label h start kill) := by
  intro s q x V law atom force stay ready precap fresh budget mass
  have confined (k : ℕ) (h : k ≤ q.length) : (run T s (q.take k)).1 ∈ D := by
    have kt : k ≤ start w := h.trans (by simp [q])
    simpa only [q,List.take_take,min_eq_left kt] using stay w k (kt.trans_lt live)
  have eq := policy_run_of_landings_outer T i R N c C P p q (fun k h => child (confined k h))
  have restricted : run T (internalState D s) q = internalState D x.1 := by
    rw [internal_run T D s q confined]; exact congrArg (internalState D) eq.symm
  obtain ⟨S,marks,potential⟩ := policy_internal_support T i R N c C P (p++q) D child
  have localWeight := relaxed_policy_potential C x D hb small ready
  have weight : retryPotential S ≤ C.K*Real.log C.S.R + Mc/b^2 :=
    potential.le.trans (localWeight.trans (add_le_add_left (div_le_div_of_nonneg_right precap (sq_nonneg b)) _))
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


/-- On the live prefix the retained ticks number at most `Clog R² log R`. -/
theorem retained_card_of_not_violated {d : ℕ} (s : OccScale)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (Y : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hlive : ¬ occViolated s centres Y n) :
    (((retainedTicks Y n (Metric.closedBall 0 (s.t * s.R) ∩
        outsideHoles centres (s.L * (s.r : ℝ)))).card : ℕ) : ℝ) ≤
      s.Clog * (s.R : ℝ) ^ 2 * Real.log s.R := by
  unfold occViolated at hlive
  push_neg at hlive
  exact hlive.2

/-- **Coarse retained-mark potential on the live prefix.**  For every pole `z` in the tested ball and every
horizon `n` before the first violation, the distinct retained cells at distance at least `D r` from `z`
have potential `Σ (1 + |y - z|)^-2` at most `2 Clog log R`.  Cells within `D r` of `z`, cells outside
`closedBall 0 (t R)` and cells within `L r` of a centre are not covered. -/
theorem far_potential_of_not_violated {d : ℕ} (s : OccScale)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (Y : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hlive : ¬ occViolated s centres Y n) (hb : 0 < s.D * (s.r : ℝ))
    (z : EuclideanSpace ℝ (Fin d)) (hz : ‖z‖ ≤ (s.t - s.ξ / 2) * s.R) :
    pot (((retainedTicks Y n (Metric.closedBall 0 (s.t * s.R) ∩
        outsideHoles centres (s.L * (s.r : ℝ)))).image Y).filter
        (fun y => s.D * (s.r : ℝ) ≤ dist y z)) z ≤ 2 * (s.Clog * Real.log s.R) := by
  unfold occViolated at hlive
  push_neg at hlive
  have hw := hlive.1 z hz
  generalize retainedTicks Y n (Metric.closedBall 0 (s.t * s.R) ∩
    outsideHoles centres (s.L * (s.r : ℝ))) = ticks at hw ⊢
  generalize s.D * (s.r : ℝ) = b at hb hw ⊢
  have kern : ∀ y : EuclideanSpace ℝ (Fin d), 0 ≤ occupationKernel b y z := by
    intro y
    unfold occupationKernel
    positivity
  calc pot ((ticks.image Y).filter (fun y => b ≤ dist y z)) z
      ≤ ∑ y ∈ (ticks.image Y).filter (fun y => b ≤ dist y z), 2 * occupationKernel b y z := by
        unfold pot
        refine Finset.sum_le_sum (fun y hy => ?_)
        have hby : b ≤ dist y z := (Finset.mem_filter.mp hy).2
        have hu : 0 ≤ dist y z := dist_nonneg
        have pos1 : 0 < (1 + dist y z) ^ 2 := by positivity
        have pos2 : 0 < b ^ 2 + dist y z ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hb 2) (sq_nonneg _)
        have sq : b ^ 2 ≤ dist y z ^ 2 := pow_le_pow_left₀ hb.le hby 2
        unfold occupationKernel
        rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ pos1 pos2]
        nlinarith [sq, hu]
    _ = 2 * ∑ y ∈ (ticks.image Y).filter (fun y => b ≤ dist y z), occupationKernel b y z := by
        rw [Finset.mul_sum]
    _ ≤ 2 * ∑ y ∈ ticks.image Y, occupationKernel b y z :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun y _ _ => kern y)) (by norm_num)
    _ ≤ 2 * ∑ j ∈ ticks, occupationKernel b (Y j) z :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_image_le_of_nonneg (fun y _ => kern y)) (by norm_num)
    _ = 2 * weightedOccupation Y ticks b z := rfl
    _ ≤ 2 * (s.Clog * Real.log s.R) := mul_le_mul_of_nonneg_left hw (by norm_num)

end ORRW.Theorem11.Coupling
