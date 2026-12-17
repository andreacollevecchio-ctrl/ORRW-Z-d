import PolicyRetryOnObservedWindows
import GlobalSpliceStages
import LocalPolicyReadyWindows
import PolicyExcursionTrials

/-!
# Task 65. Bad windows of the marked-policy retry estimate: reduction

Every `Bad` window is a window without a tick at which `policyJointReady` holds.  This file proves:

* `policyJointReady_iff`            : `policyJointReady = policyMarkedReady ∧ spliceReady` (same tick, same
                                      window, same rows `w`).
* `excess_subset_offset_union_bad`  : excessive discrepancy through the killing tick is contained in the
                                      good-window event of `policy_offset_on_observed_windows` ∪ `Bad`.
* `policyBad_subset_sparse`         : `Bad ⊆ {marked density < 13/20 on some window}
                                      ∪ {fresh density < 7/10 on some window}`; the intersection of the two
                                      sets of ready ticks is nonempty by `common_ready_exists`.
* `spliceWordGood_of_readyAt`       : the fresh half is the `m^(-1000)` event of
                                      `readyAt_windows_of_local_policies` (earlier scale `freshB m`).
* `policy_discrepancy_of_marked_dense` (**export**): the `m^(-100)` bound for excessive discrepancy
                                      through the killing tick on a positive-mass atom, from
                                      `policy_offset_on_observed_windows` (`m^(-450)`), the fresh bound
                                      `hfresh` and the *one* explicit marked-density estimate `hmarked`.
* `budget_arith`                    : `m^(-450) + m^(-101) + m^(-1000) ≤ m^(-100)` for `m ≥ 3`.

`hmarked` is not proved here.  The conditional obstruction in `PolicyBadWindowObstruction.lean` describes a configuration
that would force failure. Realization by a live positive-mass history remains open.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization ORRW.PolicyRecord ORRW.ChildRestriction
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

open ORRW.ParentWindowVisitBound

universe u v
variable {d : ℕ} {I : Type u} {L : Type v} {F : Type*}
local notation "Row" => Rows I L

/-- The marked half of `policyJointReady`: the marked record at tick `t` is relaxed and its past is
uncapped. -/
def policyMarkedReady (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row)
    {m : ℕ} (w : Fin m → Row) (t : ℕ) : Prop :=
  let x := policyAt P (p ++ (List.ofFn w).take t)
  Relaxed C (x.2 ++ [x.1]) x.2.length ∧ ¬ cpConc C x.2

theorem policyJointReady_iff (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (w : Fin m → Row) (t : ℕ) :
    policyJointReady T i R N c C P p K w t ↔
      policyMarkedReady T i R N c C P p w t ∧
        spliceReady T (policyAt P p).1.2.1 m K ((List.ofFn w).take t) := by
  unfold policyJointReady policyMarkedReady
  exact and_assoc.symm

/-- The marked density hypothesis: every complete `freshH m`-window before the killing tick has at least
`13/20` of its ticks marked-ready. -/
def policyMarkedDense (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) (w : Fin m → Row) : Prop :=
  ∀ j, j + freshH m ≤ kill w →
    (13 : ℝ) / 20 * freshH m ≤ rc (policyMarkedReady T i R N c C P p w) j (freshH m)

/-- The fresh density: at least `7/10` of the ticks of every complete window of the fresh word have
small full-trace potential (`spliceReady`), from the type held by the policy state after `p`. -/
def policyFreshDense (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (w : Fin m → Row) : Prop :=
  spliceWordGood T (policyAt P p).1.2.1 m K (List.ofFn w)

/-- The bad windows: some complete window before the killing tick has no jointly ready tick. -/
def policyBadWindowEvent (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) : Set (Fin m → Row) :=
  {w | ∃ j, j + freshH m ≤ kill w ∧
    ∀ t, j ≤ t → t < j + freshH m → ¬ policyJointReady T i R N c C P p K w t}

theorem excess_subset_offset_union_bad (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) :
    {w | ∃ t ≤ kill w, (m : ℝ) ^ (0.05 : ℝ) <
        ‖recordedOffset T (policyAt P p).1 (List.ofFn w) t‖} ⊆
      policyWindowOffsetEvent T i R N c C P p K kill ∪
        policyBadWindowEvent T i R N c C P p K kill := by
  intro w hw
  by_cases hbad : w ∈ policyBadWindowEvent T i R N c C P p K kill
  · exact Or.inr hbad
  · left
    refine ⟨?_, hw⟩
    intro j hj
    by_contra hno
    apply hbad
    refine ⟨j, hj, ?_⟩
    intro t h1 h2 hr
    exact hno ⟨t, h1, h2, hr⟩

/-- **Simultaneous readiness.**  A bad window has either a window of low marked density or a window of
low fresh density: both counts are over the *same* ticks `[j, j + freshH m)` of the same word `w`, and
`0.65 + 0.70 > 1`. -/
theorem policyBad_subset_sparse (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) (hkill : ∀ w, kill w ≤ m) (hpos : 0 < freshH m) :
    policyBadWindowEvent T i R N c C P p K kill ⊆
      {w | ¬ policyMarkedDense T i R N c C P p kill w} ∪
        {w | ¬ policyFreshDense T i R N c C P p K w} := by
  rintro w ⟨j, hj, hnone⟩
  by_contra hno
  have hM : policyMarkedDense T i R N c C P p kill w := by
    by_contra h
    exact hno (Or.inl h)
  have hF : policyFreshDense T i R N c C P p K w := by
    by_contra h
    exact hno (Or.inr h)
  have fit : j + freshH m ≤ (List.ofFn w).length := by
    rw [List.length_ofFn]
    exact hj.trans (hkill w)
  obtain ⟨t, h1, h2, hA, hB⟩ := common_ready_exists (policyMarkedReady T i R N c C P p w)
    (fun t => spliceReady T (policyAt P p).1.2.1 m K ((List.ofFn w).take t)) j (freshH m) hpos
    (hM j hj) (hF j fit)
  exact hnone t h1 h2 ((policyJointReady_iff T i R N c C P p K w t).mpr ⟨hA, hB⟩)

open private spliceReady_take from GlobalSpliceStages

/-- The fresh-word readiness predicate in position coordinates. -/
theorem spliceReady_take' (T : Table (Cell d) I L) (i : I) (m : ℕ) (K : ℝ)
    (p : List Row) (t : ℕ) (fit : t ≤ p.length) :
    spliceReady T i m K (p.take t) ↔ ReadyAt (pos T i p) K m t :=
  spliceReady_take T i m K p t fit

/-- The output of `readyAt_windows_of_local_policies` (`7/10` density of `ReadyAt` for the fresh word,
failure probability `m^(-1000)`, at the earlier scale `freshB m`) is the `spliceWordGood` event. -/
theorem spliceWordGood_of_readyAt (T : Table (Cell d) I L) (i : I) (m : ℕ) (K : ℝ)
    (w : Fin m → Row)
    (h : ∀ b, b + freshH m ≤ m → (7 : ℝ) / 10 * freshH m ≤
      rc (ReadyAt (pos T i (List.ofFn w)) K m) b (freshH m)) :
    spliceWordGood T i m K (List.ofFn w) := by
  intro b fit
  rw [List.length_ofFn] at fit
  refine (h b fit).trans ?_
  exact_mod_cast rc_mono_pred _ _ b (freshH m) (fun t _ ht yes =>
    (spliceReady_take' T i m K (List.ofFn w) t (by rw [List.length_ofFn]; omega)).mpr yes)

/-- Relaxedness of the leaf record transfers to the partial record `l ++ [z]` it extends. -/
theorem relaxed_append_of_prefix {G I' : Type*} [NormedAddCommGroup G] (C : Conc G)
    {rec l : List (St G I')} {z : St G I'} (hpre : l ++ [z] <+: rec)
    (hrel : Relaxed C rec l.length) : Relaxed C (l ++ [z]) l.length := by
  have e : l ++ [z] = rec.take (l.length + 1) := by
    simpa using List.prefix_iff_eq_take.mp hpre
  rw [e]
  exact (relaxed_take C rec (Nat.lt_succ_self l.length)).mpr hrel

/-- Marked readiness from relaxedness on a record extending the marked record at tick `t`, and
uncappedness of that marked record. -/
theorem policyMarkedReady_of_record (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row)
    {m : ℕ} (w : Fin m → Row) (t : ℕ) (rec : List (St (Cell d) I))
    (hpre : (policyAt P (p ++ (List.ofFn w).take t)).2 ++ [(policyAt P (p ++ (List.ofFn w).take t)).1]
      <+: rec)
    (hrel : Relaxed C rec (policyAt P (p ++ (List.ofFn w).take t)).2.length)
    (hunc : ¬ cpConc C (policyAt P (p ++ (List.ofFn w).take t)).2) :
    policyMarkedReady T i R N c C P p w t := by
  unfold policyMarkedReady
  exact ⟨relaxed_append_of_prefix C hpre hrel, hunc⟩

/-- Before the last departure of the policy the marked record is uncapped (the live condition). -/
theorem not_cpConc_of_lt_depth (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (w' : Fin (N + 1) → Row) (k : ℕ)
    (hk : k < policyDepth P w') :
    ¬ cpConc C (policyAt P ((List.ofFn w').take k)).2 := by
  have h := policy_not_capped P w' k hk
  exact h

theorem budget_arith (m : ℕ) (h3 : 3 ≤ m) :
    (m : ℝ) ^ (-450 : ℝ) + (m : ℝ) ^ (-101 : ℝ) + (m : ℝ) ^ (-1000 : ℝ) ≤ (m : ℝ) ^ (-100 : ℝ) := by
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast h3
  have one : (1 : ℝ) ≤ m := by linarith
  have mp : (0 : ℝ) < m := by linarith
  have a1 : (m : ℝ) ^ (-450 : ℝ) ≤ (m : ℝ) ^ (-101 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have a2 : (m : ℝ) ^ (-1000 : ℝ) ≤ (m : ℝ) ^ (-101 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have e : (m : ℝ) ^ (-100 : ℝ) = (m : ℝ) ^ (-101 : ℝ) * m := by
    rw [show (-100 : ℝ) = -101 + 1 by norm_num, Real.rpow_add mp, Real.rpow_one]
  have hx : 0 ≤ (m : ℝ) ^ (-101 : ℝ) := Real.rpow_nonneg mp.le _
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left m3 hx]

section Export
variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

omit [Fintype I] [Fintype L] [Nonempty L] [MeasurableSingletonClass L] in
theorem policyBad_real_le (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) (hkill : ∀ w, kill w ≤ m) (hpos : 0 < freshH m)
    (μ : Measure (Fin m → Row)) [IsFiniteMeasure μ] :
    μ.real (policyBadWindowEvent T i R N c C P p K kill) ≤
      μ.real {w | ¬ policyMarkedDense T i R N c C P p kill w} +
        μ.real {w | ¬ policyFreshDense T i R N c C P p K w} :=
  (measureReal_mono (policyBad_subset_sparse T i R N c C P p K kill hkill hpos)).trans
    (measureReal_union_le _ _)


/-- The earlier-scale site and local-policy tests bound the exact fresh failure
event of every outer policy and prefix, with threshold Kc+1. -/
theorem policyFreshDense_of_local_policies (T : Table (Cell d) I L) (hd : 1 ≤ d)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice (changeCoordinates W T) e)
    (Cv Kc Cex k1 : ℝ) (hCv : 0<Cv) (hKc : 0≤Kc+1) (hCex : 0≤Cex) (hk1 : 0≤k1) :
    ∃ Jt : ℝ, 0≤Jt ∧ (∀ r z, dist (tick (changeCoordinates W T) r z).1 z.1 ≤ Jt) ∧
    let S := changeCoordinates W T
    ∀ᶠ m : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a≤1) (count : ℕ) (centres : Set (Cell d)),
      let R := freshB m
      let ν := tickLaw I L a ha
      let C := fun x => policyWindowTests R x Cv Kc count centres
      (∀ z : St (Cell d) I, (iid ν (hScale R + 1)).real
        {w | ∃ u, (hScale R : ℝ) ^ (0.6 : ℝ) <
            cellVisits (markedProposalCell T z w) u (hScale R + 1)} ≤
          (hScale R : ℝ) ^ (-(25 * (Pstar d + 9)))) →
      (∀ n, 100*R^2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
        ∀ policy : CoverPolicy S i R (M+R^2) x (C x),
        ∃ Trig, (iid ν (M+R^2+1+(hScale R+1))).real Trig ≤ 3*(R:ℝ)^(-(Pstar d+5)) ∧
          PolicyInputsW S i R (M+R^2) x (C x) Cex k1 Jt policy Trig) →
      ∀ (i : I) (R₀ N : ℕ) (c : Cell d) (C₀ : Conc (Cell d))
        (P : CoverPolicy S i R₀ N c C₀) (p : List Row),
        (iid ν m).real {w | ¬ policyFreshDense S i R₀ N c C₀ P p (Kc+1) w} ≤ (m:ℝ)^(-1000:ℝ) := by
  obtain ⟨J,hJ,step,all⟩ := readyAt_windows_of_local_policies T hd W inv e lat Cv Kc Cex k1 hCv hKc hCex hk1
  refine ⟨J,hJ,step,?_⟩
  intro S
  filter_upwards [all] with m hm
  intro a ha count centres R ν C site inputs i R₀ N c C₀ P p
  apply le_trans _ (hm a ha count centres site inputs (policyAt P p).1.2.1)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw ready
  exact hw (spliceWordGood_of_readyAt S _ m _ w ready)

/-- **Export.**  Excessive discrepancy of the marked policy record from the fresh walk up to the killing
tick (first exit from `D` or the terminal clock) has conditional mass at most `m^(-100)` on every
positive-mass observed atom, provided

* `hmarked`: the marked-density event fails with conditional (= unconditional, the unread rows are iid)
  probability at most `ε`,
* `hfresh`: the fresh-density event fails with probability at most `m^(-1000)` (the output of
  `readyAt_windows_of_local_policies` through `spliceWordGood_of_readyAt`),
* `hbudget`: `m^(-450) + ε + m^(-1000) ≤ m^(-100)` (for `ε = m^(-101)` this is `budget_arith`).

The remaining hypotheses are exactly those of `policy_offset_on_observed_windows`, which supplies the
`m^(-450)` for good windows jointly with excessive discrepancy. -/
theorem policy_discrepancy_of_marked_dense (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (Cv Kc K Cg : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ᶠ m : ℕ in atTop, 0 < freshH m ∧
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal → GreenBound T a ha Cg (m-1) →
    ∀ (i : I) (R N M : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C) (τ : (Fin M → Row) → ℕ), ProposalStoppingRule τ →
    ∀ (w₀ : Fin M → Row) (fit : τ w₀ + m ≤ M),
    let p := (List.ofFn w₀).take (τ w₀)
    let s := (policyAt P p).1
    let ν := tickLaw I L a ha
    let A := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
    ∀ (D : Set (Cell d)) (terminal : (Fin m → Row) → ℕ),
    2 ≤ R → rScale d (R:ℝ)^2 ≤ m → D ⊆ Metric.ball c R →
    ProposalStoppingRule terminal → (∀ w, terminal w ≤ m) → iid ν M A ≠ 0 →
    ∀ ε : ℝ,
    (iid ν m).real {w | ¬ policyMarkedDense T i R N c C P p (policyRegionKill T s D terminal) w} ≤ ε →
    (iid ν m).real {w | ¬ policyFreshDense T i R N c C P p K w} ≤ (m:ℝ)^(-1000:ℝ) →
    (m:ℝ)^(-450:ℝ) + ε + (m:ℝ)^(-1000:ℝ) ≤ (m:ℝ)^(-100:ℝ) →
    (cond (iid ν M) A).real (proposalSuffix (τ w₀) m fit ⁻¹'
      {w | ∃ t ≤ policyRegionKill T s D terminal w,
        (m:ℝ)^(0.05:ℝ) < ‖recordedOffset T s (List.ofFn w) t‖}) ≤ (m:ℝ)^(-100:ℝ) := by
  obtain ⟨a₁, half, lt, main⟩ := policy_offset_on_observed_windows hd G noLoop holdHalf step
    Cv Kc K Cg hCv hKc hK hCg
  refine ⟨a₁, half, lt, ?_⟩
  filter_upwards [main, eventually_ge_atTop 1] with m hm m1
  have hpos : 0 < freshH m := by
    unfold freshH
    apply Nat.ceil_pos.mpr
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  refine ⟨hpos, ?_⟩
  intro a ha hn Gr i R N M c count lat C P τ stop w₀ fit p s ν A D terminal hR fine sub ts tb pos
    ε hmarked hfresh hbudget
  have good := hm a ha hn Gr i R N M c count lat P τ stop w₀ fit D terminal hR fine sub ts tb pos
  have key : ∀ E : Set (Fin m → Row),
      (cond (iid ν M) A).real (proposalSuffix (τ w₀) m fit ⁻¹' E) = (iid ν m).real E := by
    intro E
    have u := fresh_event_conditional ν τ stop w₀ fit pos E (Set.toFinite E).measurableSet
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal u
  let kill := policyRegionKill T s D terminal
  have kb : ∀ w, kill w ≤ m := fun w => (firstRecordTick_spec _ _).1.trans (tb w)
  have sub1 := excess_subset_offset_union_bad T i R N c C P p K kill
  have sub2 : {w : Fin m → Row | ∃ t ≤ kill w, (m:ℝ)^(0.05:ℝ) < ‖recordedOffset T s (List.ofFn w) t‖} ⊆
      policyWindowOffsetEvent T i R N c C P p K kill ∪
        policyBadWindowEvent T i R N c C P p K kill := sub1
  have good' : (iid ν m).real (policyWindowOffsetEvent T i R N c C P p K kill) ≤ (m:ℝ)^(-450:ℝ) := by
    rw [← key]
    exact good
  have bad := policyBad_real_le T i R N c C P p K kill kb hpos (iid ν m)
  rw [key]
  calc (iid ν m).real {w | ∃ t ≤ kill w, (m:ℝ)^(0.05:ℝ) < ‖recordedOffset T s (List.ofFn w) t‖}
      ≤ (iid ν m).real (policyWindowOffsetEvent T i R N c C P p K kill ∪
        policyBadWindowEvent T i R N c C P p K kill) := measureReal_mono sub2
    _ ≤ (iid ν m).real (policyWindowOffsetEvent T i R N c C P p K kill) +
        (iid ν m).real (policyBadWindowEvent T i R N c C P p K kill) := measureReal_union_le _ _
    _ ≤ (m:ℝ)^(-450:ℝ) + (ε + (m:ℝ)^(-1000:ℝ)) := add_le_add good' (bad.trans (add_le_add hmarked hfresh))
    _ ≤ (m:ℝ)^(-100:ℝ) := by linarith

end Export

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms policyJointReady_iff
#print axioms excess_subset_offset_union_bad
#print axioms policyBad_subset_sparse
#print axioms policyBad_real_le
#print axioms spliceWordGood_of_readyAt
#print axioms budget_arith
#print axioms relaxed_append_of_prefix
#print axioms policyMarkedReady_of_record
#print axioms not_cpConc_of_lt_depth
#print axioms policy_discrepancy_of_marked_dense
end ORRW.Theorem11.Coupling
