/-
  Task 59.  The logarithmic occupation estimate for the stopped policy record.

  Manuscript: `ORRW.tex`, Lemma `log` (label `log`) and its use in the controller section
  ("Fix the constants of Lemma `log` ... `T = ν ∧ T₀` ... the union bound gives both estimates through
  `T₀` simultaneously for all fixed data outside probability `R^{-P_*-5}`").

  What is proved here (all deterministic or a finite union bound):
  * `logSum_eq_weightedOccupation`: the sum in `WindowInputs.logEst` is `weightedOccupation` over
    `retainedTicks`, the objects of `lemma35` (same filter, same endpoint `T`, same kernel).
  * `piecesOfPath`: the `pieces` input of `lemma35` for an arbitrary path, from `exists_runningPieces`.
  * `policyPath`, `policyHist`, `policyHorizon`: the continued centred record of the padded word, with
    `policyPath_hist` (the record up to `j ≤ s` is read off the history of length `s`).  The record is
    the one of `recordMatchW_of_record`; its extension beyond `policyDepth` is the ordinary continuation
    `policyAt policy ((List.ofFn w).take t)`. The application to `J` takes agreement through
    `J.T` explicitly. `RecordMatchW.hY` alone gives agreement only through `policyDepth`.
  * `firstStop`/`violationStop`: the manuscript's `T = ν ∧ T₀` and `viol_firstStop`: a violation
    through `T₀` is a violation through `T`.
  * `catalogueBadOccupation`: the finite-catalogue union over the lists `H` of centres, the explicit event on
    the padded word space, with `catalogueBad_prob` (union bound, exponent `P + 5 + e` per list).
  * `logEst_of_not_catalogueBad`, `windowInputs_logEst_of_not_bad`: outside `catalogueBadOccupation`, the
    exact `logEst` inequality for every record equal to the policy path through `J.T ≤ policyHorizon`
    and every `J.H` in the catalogue.
  * `LogOccupationInputs`/`occupationConclusion_of_inputs`/`catalogueBad_prob_of_inputs`: the exact
    remaining probabilistic input (the stopped comparison, the excursion and block trials, and the
    parent-cap/telescoping budgets) and the way `lemma35` turns it into the probability bound.
-/
import PolicyLocalCover
import OccupationBlockRecord

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
open ORRW.ParentWindowLocal (WindowInputs)

/-! ## 1. The sum of `logEst` is a weighted occupation of retained ticks -/

section Deterministic

variable {d : ℕ}

/-- **The sum of `WindowInputs.logEst` is the weighted occupation of `lemma35`.**  The filter
`‖Y i‖ ≤ θ R ∧ ∀ u ∈ H, L r < dist (Y i) u` over `range (T + 1)` is `retainedTicks` of the region
`closedBall 0 (θ R) ∩ outsideHoles H (L r)`, the endpoint `T` is included on both sides, repeated
visits and holds are counted once per tick on both sides, and `D² r² = (D r)²`. -/
theorem logSum_eq_weightedOccupation (Y : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (H : Finset (EuclideanSpace ℝ (Fin d))) (θ R L D : ℝ) (r : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ (Finset.range (T + 1)).filter
        (fun i => ‖Y i‖ ≤ θ * R ∧ ∀ u ∈ H, L * (r : ℝ) < dist (Y i) u),
      1 / (D ^ 2 * (r : ℝ) ^ 2 + dist (Y i) z ^ 2)) =
    weightedOccupation Y
      (retainedTicks Y T (Metric.closedBall 0 (θ * R) ∩ outsideHoles H (L * (r : ℝ))))
      (D * (r : ℝ)) z := by
  unfold weightedOccupation
  apply Finset.sum_congr
  · ext j
    simp only [retainedTicks, Finset.mem_filter, Set.mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right, outsideHoles, Set.mem_setOf_eq]
  · intro j _
    simp only [occupationKernel, mul_pow]

/-- **`pieces` of `lemma35` for an arbitrary path.**  The running intervals of the blocks of
`exists_runningPieces` (single excursion from tick `0` to `T`, `U₅ = ⋃ B(u, 5r)`,
`U_L = ⋃ B(u, L r)`) cover the retained ticks: a retained tick lies outside `U_L`. -/
theorem exists_pieces_of_path (Y : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t R L D a : ℝ) (r : ℕ)
    (ha : 0 ≤ a) (hab : 1 ≤ a * (D * (r : ℝ)) ^ 2) (p : EuclideanSpace ℝ (Fin d)) :
    Nonempty (RunningPieces Y
      (retainedTicks Y T (Metric.closedBall 0 (t * R) ∩ outsideHoles centres (L * (r : ℝ))))
      p (D * (r : ℝ)) a) := by
  have hticks : ∀ j ∈ retainedTicks Y T
      (Metric.closedBall 0 (t * R) ∩ outsideHoles centres (L * (r : ℝ))),
      0 ≤ j ∧ j ≤ T ∧ Y j ∉ {x | ∃ u ∈ centres, dist x u ≤ L * (r : ℝ)} := by
    intro j hj
    simp only [retainedTicks, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjT, _, hout⟩ := hj
    have hout' : ∀ u ∈ centres, L * (r : ℝ) < dist (Y j) u := hout
    refine ⟨Nat.zero_le _, by omega, ?_⟩
    rintro ⟨u, hu, hle⟩
    exact absurd (hout' u hu) (not_lt.2 hle)
  obtain ⟨_, _, rp, _⟩ := exists_runningPieces
    (Cfg.mk Y {x | ∃ u ∈ centres, dist x u ≤ 5 * (r : ℝ)}
      {x | ∃ u ∈ centres, dist x u ≤ L * (r : ℝ)} p (D * (r : ℝ)) a T)
    ha hab (Nat.zero_le _)
    (retainedTicks Y T (Metric.closedBall 0 (t * R) ∩ outsideHoles centres (L * (r : ℝ))))
    hticks
  exact ⟨rp⟩

/-- The running pieces of `exists_pieces_of_path`. -/
noncomputable def piecesOfPath (Y : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t R L D a : ℝ) (r : ℕ)
    (ha : 0 ≤ a) (hab : 1 ≤ a * (D * (r : ℝ)) ^ 2) (p : EuclideanSpace ℝ (Fin d)) :
    RunningPieces Y
      (retainedTicks Y T (Metric.closedBall 0 (t * R) ∩ outsideHoles centres (L * (r : ℝ))))
      p (D * (r : ℝ)) a :=
  Classical.choice (exists_pieces_of_path Y T centres t R L D a r ha hab p)

end Deterministic

/-! ## 2. The stopping time `ν ∧ T₀`, the violation event and the catalogue -/

section Catalogue

variable {d : ℕ} {Ω : Type*}

/-- The numerical data of the estimate: the annulus `t`, the margin `ξ`, the hole factor `L`, the
smoothing factor `D`, the constant `Clog`, and the integer scales `r`, `R`. -/
structure OccScale where
  t : ℝ
  ξ : ℝ
  L : ℝ
  D : ℝ
  Clog : ℝ
  r : ℕ
  R : ℕ

/-- **The constant of `lemma35`.**  It depends only on the block length `a` and the block cutoff `Kb`;
the controller constant `K` is chosen after it (`3 (1 + D²/ρ²) Clog + 3 < K`). -/
noncomputable def lemmaClog (a Kb : ℝ) : ℝ := 15 * (1 + (Kb + 1) * (16 * a / 9))

theorem lemmaClog_nonneg (a Kb : ℝ) (ha : 0 ≤ a) (hKb : 0 ≤ Kb) : 0 ≤ lemmaClog a Kb := by
  unfold lemmaClog
  positivity

/-- **Violation of the potential or count bound through horizon `n`** (the two quantities of
Lemma `log`, tested on the record through the tick `n`, tick `n` included). -/
def occViolated (s : OccScale) (centres : Finset (EuclideanSpace ℝ (Fin d)))
    (Y : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : Prop :=
  (∃ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ (s.t - s.ξ / 2) * s.R ∧
      s.Clog * Real.log s.R < weightedOccupation Y
        (retainedTicks Y n (Metric.closedBall 0 (s.t * s.R) ∩
          outsideHoles centres (s.L * (s.r : ℝ)))) (s.D * (s.r : ℝ)) z) ∨
    s.Clog * (s.R : ℝ) ^ 2 * Real.log s.R <
      ((retainedTicks Y n (Metric.closedBall 0 (s.t * s.R) ∩
        outsideHoles centres (s.L * (s.r : ℝ)))).card : ℝ)

/-- The event on `Ω` that the violation occurs through the horizon `T w`. -/
def occBadSet (s : OccScale) (centres : Finset (EuclideanSpace ℝ (Fin d)))
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) : Set Ω :=
  {w | occViolated s centres (Y w) (T w)}

/-- `ν ∧ T₀`: the least horizon `n` at which `viol n` holds, or `T₀` if there is none up to `T₀`
(the set `{n | viol n} ∪ {T₀}` is nonempty). -/
noncomputable def firstStop (viol : ℕ → Prop) (T₀ : ℕ) : ℕ :=
  sInf ({n | viol n} ∪ {T₀} : Set ℕ)

theorem firstStop_mem (viol : ℕ → Prop) (T₀ : ℕ) :
    firstStop viol T₀ ∈ ({n | viol n} ∪ {T₀} : Set ℕ) :=
  Nat.sInf_mem ⟨T₀, Set.mem_union_right _ (Set.mem_singleton T₀)⟩

theorem firstStop_le (viol : ℕ → Prop) (T₀ : ℕ) : firstStop viol T₀ ≤ T₀ :=
  Nat.sInf_le (Set.mem_union_right _ (Set.mem_singleton T₀))

/-- **A violation through `T₀` is a violation through `ν ∧ T₀`.**  (Manuscript: "On `{ν ≤ T₀}` one of
the conclusions fails there"; on `{ν > T₀}` the stopping time is `T₀` itself.) -/
theorem viol_firstStop {viol : ℕ → Prop} {T₀ : ℕ} (h : viol T₀) :
    viol (firstStop viol T₀) := by
  rcases firstStop_mem viol T₀ with hv | hT
  · exact hv
  · rw [Set.mem_singleton_iff.mp hT]
    exact h

/-- The stopping horizon `ν_H ∧ T₀` for the list `H` of centres. -/
noncomputable def violationStop (s : OccScale) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (T₀ : Ω → ℕ) (centres : Finset (EuclideanSpace ℝ (Fin d))) (w : Ω) : ℕ :=
  firstStop (fun n => occViolated s centres (Y w) n) (T₀ w)

theorem violationStop_le (s : OccScale) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T₀ : Ω → ℕ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (w : Ω) :
    violationStop s Y T₀ centres w ≤ T₀ w :=
  firstStop_le _ _

/-- **Outside the stopped bad event there is no violation through `T₀`.** -/
theorem not_violated_of_not_bad {s : OccScale} {centres : Finset (EuclideanSpace ℝ (Fin d))}
    {Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)} {T₀ : Ω → ℕ} {w : Ω}
    (h : w ∉ occBadSet s centres Y (violationStop s Y T₀ centres)) :
    ¬ occViolated s centres (Y w) (T₀ w) :=
  fun hv => h (viol_firstStop (viol := fun n => occViolated s centres (Y w) n) hv)

/-- **The finite-catalogue event.**  The lists `H` of centres range over a deterministic finite
catalogue `Cat` fixed before the word; for each list the stopped violation event is used with
`H` fixed.  No `H w` is substituted into a fixed-centres event. -/
def catalogueBadOccupation (Cat : Finset (Finset (EuclideanSpace ℝ (Fin d)))) (s : OccScale)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T₀ : Ω → ℕ) : Set Ω :=
  ⋃ H ∈ Cat, occBadSet s H Y (violationStop s Y T₀ H)

/-- **Deterministic implication: no violation through `T₀` gives the `logEst` sum through any
`Tj ≤ T₀` for any record `Yj` that agrees with `Y` through `Tj`.** -/
theorem logEst_of_not_violated (s : OccScale) (H : Finset (EuclideanSpace ℝ (Fin d)))
    (Y : ℕ → EuclideanSpace ℝ (Fin d)) (T₀ : ℕ) (hv : ¬ occViolated s H Y T₀)
    (Yj : ℕ → EuclideanSpace ℝ (Fin d)) (Tj : ℕ) (hT : Tj ≤ T₀) (hY : ∀ t ≤ Tj, Yj t = Y t)
    (z : EuclideanSpace ℝ (Fin d)) (hz : ‖z‖ ≤ (s.t - s.ξ / 2) * s.R) :
    (∑ i ∈ (Finset.range (Tj + 1)).filter
        (fun i => ‖Yj i‖ ≤ s.t * s.R ∧ ∀ u ∈ H, s.L * (s.r : ℝ) < dist (Yj i) u),
      1 / (s.D ^ 2 * (s.r : ℝ) ^ 2 + dist (Yj i) z ^ 2)) ≤ s.Clog * Real.log s.R := by
  have hle : ∀ i ∈ Finset.range (Tj + 1), i ≤ Tj := fun i hi =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hsum : (∑ i ∈ (Finset.range (Tj + 1)).filter
        (fun i => ‖Yj i‖ ≤ s.t * s.R ∧ ∀ u ∈ H, s.L * (s.r : ℝ) < dist (Yj i) u),
      1 / (s.D ^ 2 * (s.r : ℝ) ^ 2 + dist (Yj i) z ^ 2)) =
      ∑ i ∈ (Finset.range (Tj + 1)).filter
        (fun i => ‖Y i‖ ≤ s.t * s.R ∧ ∀ u ∈ H, s.L * (s.r : ℝ) < dist (Y i) u),
      1 / (s.D ^ 2 * (s.r : ℝ) ^ 2 + dist (Y i) z ^ 2) := by
    refine Finset.sum_congr (Finset.filter_congr (fun i hi => ?_)) (fun i hi => ?_)
    · rw [hY i (hle i hi)]
    · have hi' := hle i (Finset.mem_filter.1 hi).1
      rw [hY i hi']
  have hmono : (∑ i ∈ (Finset.range (Tj + 1)).filter
        (fun i => ‖Y i‖ ≤ s.t * s.R ∧ ∀ u ∈ H, s.L * (s.r : ℝ) < dist (Y i) u),
      1 / (s.D ^ 2 * (s.r : ℝ) ^ 2 + dist (Y i) z ^ 2)) ≤
      ∑ i ∈ (Finset.range (T₀ + 1)).filter
        (fun i => ‖Y i‖ ≤ s.t * s.R ∧ ∀ u ∈ H, s.L * (s.r : ℝ) < dist (Y i) u),
      1 / (s.D ^ 2 * (s.r : ℝ) ^ 2 + dist (Y i) z ^ 2) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩
  have hweighted : weightedOccupation Y
      (retainedTicks Y T₀ (Metric.closedBall 0 (s.t * s.R) ∩
        outsideHoles H (s.L * (s.r : ℝ)))) (s.D * (s.r : ℝ)) z ≤ s.Clog * Real.log s.R := by
    by_contra hlt
    refine hv ?_
    unfold occViolated
    exact Or.inl ⟨z, hz, not_le.1 hlt⟩
  rw [hsum]
  exact hmono.trans
    ((logSum_eq_weightedOccupation Y T₀ H s.t s.R s.L s.D s.r z).le.trans hweighted)

/-- **Outside `catalogueBadOccupation` the `logEst` inequality holds for the actual record.**  For `w` outside
the catalogue event, every list `H ∈ Cat`, every record `Yj` equal to the policy path `Y w` through
`Tj ≤ T₀ w`, the full sum of `WindowInputs.logEst` (endpoint `Tj` included) is at most
`Clog * log R` at every pole `z` of the inner ball. -/
theorem logEst_of_not_catalogueBad (Cat : Finset (Finset (EuclideanSpace ℝ (Fin d))))
    (s : OccScale) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T₀ : Ω → ℕ) {w : Ω}
    (hw : w ∉ catalogueBadOccupation Cat s Y T₀) {H : Finset (EuclideanSpace ℝ (Fin d))} (hH : H ∈ Cat)
    (Yj : ℕ → EuclideanSpace ℝ (Fin d)) (Tj : ℕ) (hT : Tj ≤ T₀ w)
    (hY : ∀ t ≤ Tj, Yj t = Y w t) (z : EuclideanSpace ℝ (Fin d))
    (hz : ‖z‖ ≤ (s.t - s.ξ / 2) * s.R) :
    (∑ i ∈ (Finset.range (Tj + 1)).filter
        (fun i => ‖Yj i‖ ≤ s.t * s.R ∧ ∀ u ∈ H, s.L * (s.r : ℝ) < dist (Yj i) u),
      1 / (s.D ^ 2 * (s.r : ℝ) ^ 2 + dist (Yj i) z ^ 2)) ≤ s.Clog * Real.log s.R :=
  logEst_of_not_violated s H (Y w) (T₀ w)
    (not_violated_of_not_bad (s := s) (centres := H) (Y := Y) (T₀ := T₀) (w := w)
      (fun hb => hw (Set.mem_iUnion₂.2 ⟨H, hH, hb⟩))) Yj Tj hT hY z hz

/-- **The same, for the field `WindowInputs.logEst`.**  If `J` has the scale data of `s`, its list `H`
in the catalogue, and its record `J.Y` equals the policy path through `J.T ≤ T₀ w`, then outside
`catalogueBadOccupation` the field `J.logEst` holds. -/
theorem windowInputs_logEst_of_not_bad (Cat : Finset (Finset (EuclideanSpace ℝ (Fin d))))
    (s : OccScale) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T₀ : Ω → ℕ) {w : Ω}
    (hw : w ∉ catalogueBadOccupation Cat s Y T₀) (J : WindowInputs d)
    (hθ : J.θ = s.t) (hξ : J.ξ = s.ξ) (hL : J.L = s.L) (hD : J.D = s.D)
    (hC : J.Clog = s.Clog) (hr : J.r = s.r) (hR : J.R = (s.R : ℝ)) (hH : J.H ∈ Cat)
    (hT : J.T ≤ T₀ w) (hY : ∀ t ≤ J.T, J.Y t = Y w t) :
    ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ (J.θ - J.ξ / 2) * J.R →
      ∑ i ∈ (Finset.range (J.T + 1)).filter
          (fun i => ‖J.Y i‖ ≤ J.θ * J.R ∧ ∀ u ∈ J.H, J.L * J.r < dist (J.Y i) u),
        1 / (J.D ^ 2 * (J.r : ℝ) ^ 2 + dist (J.Y i) z ^ 2) ≤ J.Clog * Real.log J.R := by
  intro z hz
  have key := logEst_of_not_catalogueBad Cat s Y T₀ hw hH J.Y J.T hT hY z
    (by rw [hθ, hξ, hR] at hz; exact hz)
  rw [hθ, hL, hD, hC, hr, hR]
  exact key

/-- **The union bound over the catalogue.**  If each fixed list `H ∈ Cat` has stopped violation
probability at most `R^{-(Pc+5+e)}` and the catalogue has at most `R^e` lists, the catalogue event has
probability at most `R^{-Pc-5}`, the exponent required by `controllerTriggers_with_occupation`. -/
theorem catalogueBad_prob [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Cat : Finset (Finset (EuclideanSpace ℝ (Fin d)))) (s : OccScale)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T₀ : Ω → ℕ) (Pc e : ℝ) (hR : 0 < (s.R : ℝ))
    (hcard : (Cat.card : ℝ) ≤ (s.R : ℝ) ^ e)
    (hper : ∀ H ∈ Cat,
      μ.real (occBadSet s H Y (violationStop s Y T₀ H)) ≤ (s.R : ℝ) ^ (-(Pc + 5 + e))) :
    μ.real (catalogueBadOccupation Cat s Y T₀) ≤ (s.R : ℝ) ^ (-Pc - 5) := by
  calc μ.real (catalogueBadOccupation Cat s Y T₀)
      ≤ ∑ H ∈ Cat, μ.real (occBadSet s H Y (violationStop s Y T₀ H)) :=
        measureReal_biUnion_finset_le Cat (fun H => occBadSet s H Y (violationStop s Y T₀ H))
    _ ≤ ∑ _H ∈ Cat, (s.R : ℝ) ^ (-(Pc + 5 + e)) := Finset.sum_le_sum hper
    _ = (Cat.card : ℝ) * (s.R : ℝ) ^ (-(Pc + 5 + e)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (s.R : ℝ) ^ e * (s.R : ℝ) ^ (-(Pc + 5 + e)) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hR.le _)
    _ = (s.R : ℝ) ^ (-Pc - 5) := by
        rw [← Real.rpow_add hR]
        congr 1
        ring

end Catalogue

/-! ## 3. The continued record of the padded word -/

section PolicyWord

variable {d : ℕ} {I L : Type*}

/-- **The centred path of the actual record**, for every tick `t`: the position of
`policyAt policy ((List.ofFn w).take t)`, centred at `c`.  For `t ≤ policyDepth` it is the stopped record;
for `t > policyDepth` it is the ordinary continuation of the policy (`policyAt` continues with
`C.depart` beyond the last departure of the decision tree).  It is the `J.Y` of
`recordMatchW_of_record`, whose hypothesis `hY` is required for every `t`. -/
noncomputable def policyPath (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
    (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (policyAt policy ((List.ofFn w).take t)).1.1 - c

/-- The history of length `s`: the first `s` rows. -/
noncomputable def policyHist {N : ℕ} (R : ℕ) (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) (s : ℕ) :
    List (Rows I L) :=
  (List.ofFn w).take s

/-- **The stopping horizon `T₀`.**  The tick after the last departure of the policy:
`RecordMatchW.hT` asks `depth < J.T`, so the horizon is `depth + 1`; the tick `depth + 1` is the
ordinary tick after the stopped record and is a function of the first `depth + 1` rows. -/
noncomputable def policyHorizon (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
    (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) : ℕ :=
  policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w) + 1

theorem depth_lt_policyHorizon (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
    (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) :
    policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w) <
      policyHorizon T i R N c C policy w :=
  Nat.lt_succ_self _

theorem policyHorizon_le (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
    (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) :
    policyHorizon T i R N c C policy w ≤ N + 2 := by
  have h := policyDepth_le policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)
  unfold policyHorizon
  omega

/-- The record of `RecordMatchW.hY`: `policyPath` is `(Yp (q.take t)).1 - c` with
`Yp = fun p => (policyAt policy p).1` and `q = List.ofFn w`, for every `t`. -/
theorem policyPath_eq_Yp (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
    (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) (t : ℕ) :
    policyPath T i R N c C policy w t =
      ((fun p => (policyAt policy p).1) ((List.ofFn w).take t)).1 - c :=
  rfl

/-- **The record up to tick `j` is determined by the history of length `s ≥ j`.** -/
theorem policyPath_hist (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
    (s : ℕ) (w v : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)
    (h : policyHist R w s = policyHist R v s) (j : ℕ) (hj : j ≤ s) :
    policyPath T i R N c C policy w j = policyPath T i R N c C policy v j := by
  have e : ∀ u : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L,
      (List.ofFn u).take j = ((List.ofFn u).take s).take j := by
    intro u
    rw [List.take_take, min_eq_left hj]
  have h' : (List.ofFn w).take j = (List.ofFn v).take j := by
    rw [e w, e v]
    exact congrArg (List.take j) h
  simp only [policyPath, h']

end PolicyWord

/-! ## 4. The exact remaining probabilistic input, and its use through `lemma35` -/

section Lemma35

variable {d : ℕ} {Ω Hist Ξ : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace Ξ]

/-- The scalar hypotheses of `lemma35` (all of them are inequalities between the fixed constants; the
list is the one of the statement of `lemma35`, plus `a0` and `1 ≤ a (D r)²`, the latter being
`a₀ D² ≥ 2` and `r ≥ 1` of the manuscript's block length). -/
structure LemmaScalars (r R : ℕ) (t ξ L D a A C₀ α β κ lam Ke Kb poleExponent : ℝ)
    (poles : Finset (EuclideanSpace ℝ (Fin d))) : Prop where
  Rtwo : 2 ≤ R
  logOne : 1 ≤ Real.log R
  scale : 1 ≤ D * r ∧ D * r ≤ R
  inner : 0 ≤ t - ξ / 2
  outer : t ≤ 2
  tp : 0 ≤ t
  a0 : 0 ≤ a
  hab : 1 ≤ a * (D * (r : ℝ)) ^ 2
  C0 : 0 ≤ C₀
  β0 : 0 ≤ β
  kp : 0 < κ
  lp : 0 < lam
  ls : 2 * lam ≤ 1
  margin : 8 * lam ≤ κ
  ep : 0 ≤ Ke
  bp : 0 ≤ Kb
  ce : lam * (C₀ + 2) + (A + 1) ≤ (lam * κ / 2) * Ke
  cb : lam * (α + β * (Ke + 2)) + (A + poleExponent + 1) ≤ (lam * κ / 2) * Kb
  card : (poles.card : ℝ) ≤ (R : ℝ) ^ poleExponent
  net : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ (t - ξ / 2) * R → ∃ p ∈ poles, dist z p ≤ D * r

/-- **The first missing probabilistic input, exactly.**  For one fixed list `centres` of holes, the
horizon `T` (here `violationStop … centres`, i.e. `ν ∧ T₀`) and the path `Y` (here `policyPath`), the
objects that `lemma35` consumes and that no checked export supplies for the policy record:
* `cmp`: the stopped Brownian comparison of the record from every history-stopping start in
  `B_{(t+ξ)R} ∖ U₅` for `r² ≤ m ≤ 4R²`, through `T` (Lemma `bm` with the retry/relaxed-tick
  hypotheses at every start before `ν ∧ T₀`);
* `exc`, `blocks p`: the excursion and block score trials with their local tests (`localTest`);
* `N`, `visits`, `paid`, `parentCap`: the parent-cap budget charging excursions;
* `reset`, `geometry`: the telescoping budget of the log radii along the running pieces
  `piecesOfPath` (which is supplied here). -/
structure LogOccupationInputs {r R : ℕ} {t ξ L D a A C₀ α β κ lam Ke Kb poleExponent : ℝ}
    {poles : Finset (EuclideanSpace ℝ (Fin d))}
    (S : LemmaScalars r R t ξ L D a A C₀ α β κ lam Ke Kb poleExponent poles)
    (μ : Measure Ω) (hist : ℕ → Ω → Hist) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (B : OccupationBrownian d Ξ) (centres : Finset (EuclideanSpace ℝ (Fin d))) where
  cmp : StoppedOccupationComparison μ hist Y T
    (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B
  exc : OccupationTrials μ hist Y T
    (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B κ
  blocks : EuclideanSpace ℝ (Fin d) → OccupationTrials μ hist Y T
    (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B κ
  N : Ω → ℕ
  visits : ℕ → Ω → ℝ
  paid : ∀ n w, n < N w →
    (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
      (∑ j ∈ Finset.range n, visits j w) + 2 * (R : ℝ) ^ 2
  parentCap : ∀ n w, n < N w →
    (∑ j ∈ Finset.range n, visits j w) ≤ (R : ℝ) ^ 2 * (C₀ * Real.log R)
  reset : EuclideanSpace ℝ (Fin d) → Ω → ℕ → Prop
  geometry : ∀ p ∈ poles, ∀ n w,
    n < (piecesOfPath (Y w) (T w) centres t R L D a r S.a0 S.hab p).count →
      let φ := fun j => Real.log (Real.sqrt ((D * r) ^ 2 +
        dist ((piecesOfPath (Y w) (T w) centres t R L D a r S.a0 S.hab p).centre j) p ^ 2))
      φ n - φ 0 ≤ α * Real.log R ∧
      (∀ j < n, (blocks p).score j w ≤ φ (j + 1) - φ j + if reset p w j then β else 0) ∧
      ((Finset.range n).filter (reset p w)).card ≤ N w + 1

/-- **`lemma35` applied to the stopped record**: from the inputs, the weighted-occupation and count
event through `T` has probability at most `R^{-A}`. -/
theorem occupationConclusion_of_inputs (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hist : ℕ → Ω → Hist) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (B : OccupationBrownian d Ξ) (r R : ℕ) (t ξ L D a A C₀ α β κ lam Ke Kb poleExponent : ℝ)
    (centres poles : Finset (EuclideanSpace ℝ (Fin d)))
    (S : LemmaScalars r R t ξ L D a A C₀ α β κ lam Ke Kb poleExponent poles)
    (I : LogOccupationInputs S μ hist Y T B centres) :
    OccupationConclusion μ hist Y
      (occBadSet ⟨t, ξ, L, D, lemmaClog a Kb, r, R⟩ centres Y T) ((R : ℝ) ^ (-A)) :=
  lemma35 μ hist Y T B r R t ξ L D a A C₀ α β κ lam Ke Kb poleExponent centres poles
    S.Rtwo S.logOne S.scale S.inner S.outer S.tp S.a0 S.C0 S.β0 S.kp S.lp S.ls S.margin S.ep S.bp
    S.ce S.cb S.card S.net I.cmp I.exc I.blocks I.N
    (fun p w => piecesOfPath (Y w) (T w) centres t R L D a r S.a0 S.hab p)
    I.visits I.paid I.parentCap I.reset I.geometry

/-- **The catalogue bound from the per-list inputs.**  With `A = Pc + 5 + e` and a catalogue of at most
`R^e` lists, `μ.real (catalogueBadOccupation Cat …) ≤ R^{-Pc-5}`, once each list `H ∈ Cat` comes with
`LogOccupationInputs` for the horizon `violationStop … H`. -/
theorem catalogueBad_prob_of_inputs (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hist : ℕ → Ω → Hist) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T₀ : Ω → ℕ)
    (B : OccupationBrownian d Ξ) (r R : ℕ) (t ξ L D a A C₀ α β κ lam Ke Kb poleExponent : ℝ)
    (poles : Finset (EuclideanSpace ℝ (Fin d)))
    (S : LemmaScalars r R t ξ L D a A C₀ α β κ lam Ke Kb poleExponent poles)
    (Cat : Finset (Finset (EuclideanSpace ℝ (Fin d)))) (Pc e : ℝ) (hA : A = Pc + 5 + e)
    (hcard : (Cat.card : ℝ) ≤ (R : ℝ) ^ e)
    (inputs : ∀ H ∈ Cat,
      LogOccupationInputs S μ hist Y (violationStop ⟨t, ξ, L, D, lemmaClog a Kb, r, R⟩ Y T₀ H) B H) :
    μ.real (catalogueBadOccupation Cat ⟨t, ξ, L, D, lemmaClog a Kb, r, R⟩ Y T₀) ≤ (R : ℝ) ^ (-Pc - 5) := by
  have hRpos : 0 < (R : ℝ) := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast S.Rtwo
    linarith
  refine catalogueBad_prob μ Cat ⟨t, ξ, L, D, lemmaClog a Kb, r, R⟩ Y T₀ Pc e hRpos hcard ?_
  intro H hH
  have h := (occupationConclusion_of_inputs μ hist Y (violationStop ⟨t, ξ, L, D, lemmaClog a Kb, r, R⟩
    Y T₀ H) B r R t ξ L D a A C₀ α β κ lam Ke Kb poleExponent H poles S (inputs H hH)).weighted
  rw [hA] at h
  exact h

end Lemma35

end ORRW.Theorem11.Coupling
