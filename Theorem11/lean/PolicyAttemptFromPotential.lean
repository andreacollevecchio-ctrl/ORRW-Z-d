/-
  Task 69.  UNCHECKED: not compiled with Lean 4.19.0 (no built mathlib in this workspace).

  The one-attempt marked-fresh agreement bound from a bound on the *restricted potential at the current
  cell*, with confinement to the 4R child ball only.

  The checked chain `policy_retry_one_attempt` -> `policy_observed_retry_trial` ->
  `policy_offset_on_observed_windows` is tied to the parent ball: it assumes the retained cells lie in
  `ball c R`, the parent-scale test `Relaxed C` and `¬ cpConc C`, and bounds the far part by the parent
  visit cap divided by `(R/200)²`.  Outer starts (`‖y‖` between `1.01 R` and `(t+ξ) R`) are covered by no
  parent test.  Here the potential bound is a hypothesis, so a relaxed tick of *any* child test (scale `r`
  or `s`, tracked centre arbitrary) can be used.

  * `policy_attempt_of_potential`:  `policy_attempt_of_relaxed_card` with the three hypotheses
    `Relaxed C`, the cell-count bound and `b < ρ R` replaced by
        `potentialAt ((policyCells x).filter (· ∈ D)) x.1.1 ≤ Vp`.
    The proof is that of `policy_attempt_of_relaxed_card`; only `weight` changes.
  * `policy_attempt_of_relaxed_at`:  the same for an arbitrary controller test `C'` (not the policy's own
    `C`), with `Relaxed C'` and a count bound `Mc`.
  * `policy_retry_one_attempt_outer`: the cutoff/forcing version of `policy_retry_one_attempt` with
    `Vp = Bp log m`; one cutoff `a₁` for every live observed retry.
-/
import PolicyRetryAtGreenScale
import PolicyOuterAttempt

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization ORRW.PolicyRecord ORRW.ChildRestriction
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

open private ORRW.Theorem11.Coupling.block_support ORRW.Theorem11.Coupling.potential_union
  from RecordedReadySupport
open private ORRW.Theorem11.Coupling.splice_support from GlobalSpliceRetry

variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

private theorem policy_run_of_landings_pot (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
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

/-- **Attempt bound from the restricted potential.**  Same conclusion as `policy_attempt_of_relaxed_card`;
the hypothesis on the retained marking is `potentialAt U x.1.1 ≤ Vp` for the distinct retained cells `U`
of the confinement set `D ⊆ closedBall c (4R)`. -/
theorem policy_attempt_of_potential {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i)) (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (J : ℝ) (hnJ : 0 ≤ J) (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ J)
    (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (p : List Row) (h m : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (start kill : (Fin m → Row) → ℕ) (stop : ProposalStoppingRule start)
    (hs : ∀ v, start v ≤ m) (hk : ∀ v, kill v ≤ m) (w : Fin m → Row)
    (live : start w < kill w) (D : Set (Cell d))
    (child : D ⊆ Metric.closedBall c (4*(R:ℝ))) (Vp K Cg α : ℝ) (hCg : 0 ≤ Cg)
    (Gr : GreenBound T a ha Cg (m-1)) :
    let s := (policyAt P p).1
    let q := (List.ofFn w).take (start w)
    let x := policyAt P (p++q)
    let V := (3*(1+J)^2)^h * (2 + Vp + (K+1)*Real.log m)
    let law := words (tickLaw I L a ha) m
    let atom := stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}
    let force := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    (∀ v t, t < kill v → (run T s ((List.ofFn v).take t)).1 ∈ D) →
    potentialAt ((policyCells x).filter (· ∈ D)) x.1.1 ≤ Vp →
    spliceReady T s.2.1 m K q → 2*(1-a.toReal)*Cg*V ≤ α*Real.log m → law atom ≠ 0 →
    0 < force ∧ force * Real.exp (-(α*Real.log m)) ≤
      (ProbabilityTheory.cond law atom).real (successfulAttempt T s G.label h start kill) := by
  intro s q x V law atom force stay hpot fresh budget mass
  have confined (k : ℕ) (h : k ≤ q.length) : (run T s (q.take k)).1 ∈ D := by
    have kt : k ≤ start w := h.trans (by simp [q])
    simpa only [q,List.take_take,min_eq_left kt] using stay w k (kt.trans_lt live)
  have eq := policy_run_of_landings_pot T i R N c C P p q (fun k h => child (confined k h))
  have restricted : run T (internalState D s) q = internalState D x.1 := by
    rw [internal_run T D s q confined]; exact congrArg (internalState D) eq.symm
  obtain ⟨S,marks,potential⟩ := policy_internal_support T i R N c C P (p++q) D child
  have weight : retryPotential S ≤ Vp := potential.le.trans hpot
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

/-- **Attempt bound at a relaxed tick of an arbitrary controller test `C'`.**  `C'` need not be the test
of the policy: it is the child test at a tracked centre, whose `Relaxed C'` tick controls the potential of
the cells within `ρ' R'` of the current cell, and the cells farther away cost at most `Mc / b²`. -/
theorem policy_attempt_of_relaxed_at {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i)) (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (J : ℝ) (hnJ : 0 ≤ J) (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ J)
    (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (C' : Conc (Cell d))
    (p : List Row) (h m : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (start kill : (Fin m → Row) → ℕ) (stop : ProposalStoppingRule start)
    (hs : ∀ v, start v ≤ m) (hk : ∀ v, kill v ≤ m) (w : Fin m → Row)
    (live : start w < kill w) (D : Set (Cell d))
    (child : D ⊆ Metric.closedBall c (4*(R:ℝ))) (Mc b Vp K Cg α : ℝ) (hb : 0 < b)
    (small : b < C'.rho * C'.S.R) (hVp : C'.K * Real.log C'.S.R + Mc / b ^ 2 ≤ Vp) (hCg : 0 ≤ Cg)
    (Gr : GreenBound T a ha Cg (m-1)) :
    let s := (policyAt P p).1
    let q := (List.ofFn w).take (start w)
    let x := policyAt P (p++q)
    let V := (3*(1+J)^2)^h * (2 + Vp + (K+1)*Real.log m)
    let law := words (tickLaw I L a ha) m
    let atom := stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}
    let force := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    (∀ v t, t < kill v → (run T s ((List.ofFn v).take t)).1 ∈ D) →
    Relaxed C' (x.2 ++ [x.1]) x.2.length →
    ((((policyCells x).filter (· ∈ D)).card : ℕ) : ℝ) ≤ Mc →
    spliceReady T s.2.1 m K q → 2*(1-a.toReal)*Cg*V ≤ α*Real.log m → law atom ≠ 0 →
    0 < force ∧ force * Real.exp (-(α*Real.log m)) ≤
      (ProbabilityTheory.cond law atom).real (successfulAttempt T s G.label h start kill) := by
  intro s q x V law atom force stay ready precap fresh budget mass
  have locp := relaxed_policy_potential C' x D hb small ready
  have hpot : potentialAt ((policyCells x).filter (· ∈ D)) x.1.1 ≤ Vp :=
    locp.trans ((add_le_add_left (div_le_div_of_nonneg_right precap (sq_nonneg b)) _).trans hVp)
  exact policy_attempt_of_potential G noLoop a ha weak holdHalf J hnJ step i R N c C P p h m height
    start kill stop hs hk w live D child Vp K Cg α hCg Gr stay hpot fresh budget mass

variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- **One cutoff for every live observed retry from a potential bound `Bp log m`.**  The bound
`potentialAt U x.1.1 ≤ Bp log m` for the distinct retained cells `U` of the confinement set `D` is the
retry premise of the manuscript; the confinement is to the child ball `closedBall c (4R)`, not to
`ball c R`.  `a₁` depends only on `J, h, Bp, K, Cg, α`. -/
theorem policy_retry_one_attempt_outer {F : Type*} {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (J : ℝ) (hnJ : 0 ≤ J) (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ J)
    (h : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (Bp K Cg α : ℝ) (hBp : 0 ≤ Bp) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) (hα : 0 < α) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ (i : I) (R N m : ℕ) (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
      (p : List (Rows I L)) (start kill : (Fin m → Rows I L) → ℕ) (w : Fin m → Rows I L)
      (D : Set (Cell d)),
    let s := (policyAt P p).1
    let q := (List.ofFn w).take (start w)
    let x := policyAt P (p++q)
    let law := words (tickLaw I L a ha) m
    let atom := stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}
    let force := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    4 ≤ m → GreenBound T a ha Cg (m-1) → ProposalStoppingRule start → (∀ v, start v ≤ m) →
    (∀ v, kill v ≤ m) → start w < kill w → D ⊆ Metric.closedBall c (4*(R:ℝ)) →
    (∀ v t, t < kill v → (run T s ((List.ofFn v).take t)).1 ∈ D) →
    potentialAt ((policyCells x).filter (· ∈ D)) x.1.1 ≤ Bp * Real.log m →
    spliceReady T s.2.1 m K q → law atom ≠ 0 →
    0 < force ∧ force * Real.exp (-(α*Real.log m)) ≤
      (ProbabilityTheory.cond law atom).real (successfulAttempt T s G.label h start kill) := by
  let Z := (3*(1+J)^2)^h
  let B := 2+Bp+(K+1)
  have Z0 : 0 ≤ Z := by dsimp [Z]; positivity
  have B0 : 0 ≤ B := by dsimp [B]; linarith
  obtain ⟨a₁,half,lt,cut⟩ := policy_retry_cutoff (2*Cg*Z*B) α (by positivity) hα
  refine ⟨a₁,half,lt,?_⟩
  intro a ha ha₁ i R N m c C P p start kill w D s q x law atom force hm Gr stop hs hk live child stay
    hpot fresh mass
  have weak : (2:ℝ≥0∞)⁻¹ ≤ a := by
    apply (ENNReal.toReal_le_toReal (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top ha)).mp
    simpa using half.trans ha₁
  have aone : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have pref : 0 ≤ 2*(1-a.toReal)*Cg*Z := by have := sub_nonneg.mpr aone; positivity
  have l2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at l2
  have l4 : 1 ≤ Real.log (4:ℝ) := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith
  have lm : 1 ≤ Real.log (m:ℝ) := l4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
  have powBound : 2 + Bp*Real.log m + (K+1)*Real.log m ≤ B*Real.log m := by
    dsimp only [B]
    nlinarith [lm]
  have product := mul_le_mul_of_nonneg_left powBound pref
  have rhs := mul_le_mul_of_nonneg_right (cut a.toReal ha₁)
    (Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega)))
  apply policy_attempt_of_potential G noLoop a ha weak holdHalf J hnJ step i R N c C P p h m height
    start kill stop hs hk w live D child (Bp * Real.log m) K Cg α hCg Gr stay hpot fresh ?_ mass
  change 2*(1-a.toReal)*Cg*(Z*(2+Bp*Real.log m+(K+1)*Real.log m)) ≤ _
  calc
    _ ≤ (2*(1-a.toReal)*Cg*Z)*(B*Real.log m) := by simpa only [mul_assoc] using product
    _ = (1-a.toReal)*(2*Cg*Z*B)*Real.log m := by ring
    _ ≤ _ := rhs

end ORRW.Theorem11.Coupling
