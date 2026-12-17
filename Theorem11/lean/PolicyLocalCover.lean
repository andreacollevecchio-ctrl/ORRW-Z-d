/-
  Task 57. Window-local control at re-entry.

  Re-entry repair for the policy cover.  `RecordMatch` (PolicyFailureCover) takes `J : ParentInputs d`, whose
  field `hJ` bounds every pair of consecutive retained positions, and `recordMatch_step_bound` (PolicyRecordFields)
  shows that `RecordMatch` therefore forces
      dist (Y_{t+1}, Y_t) * h_r ≤ R / 100
  on the retained record.  An exterior excursion of the full walk is erased from the retained record, so
  this fails across a re-entry.

  Both window proofs need only the *window-local* displacement
      `dist (Y j) (Y t) ≤ J * h_r`    for  `t ≤ j < t + h_r`,
  at the fine-window starts `t` that they test: `t ∈ [s, s + h_R - h_r]` inside the ordinary window
  `[s, s + h_R]`, and the fast start `s` itself.  Every such start lies in `closedBall c (1.01 R)` (a fast start is
  in `ball c R`).

  * `policy_window_disp`, `record_window_local`: for the actual policy record, a start in `closedBall c (1.01 R)`
    followed by `j - t < h_r` ticks stays within `Jt * h_r`.  Proof: `record_agrees` (the policy follows the
    ordinary ticks while they stay in `closedBall c (4 R)`, `policyAt_step`), the buffer `1.01 R + R/100 ≤ 4 R`
    from `run_dist`, and the table's tick displacement bound `Jt`.  No stopping depth, terminal tick or
    re-entry enters: the window never leaves `closedBall c (4 R)`.
  * `hr_disp_eventually`: the large-scale inequality `Jt * h_{r_R} ≤ R / 100`, eventually in `R`; its threshold
    depends only on `d` and `Jt`.
  * `RecordMatchW`, `PolicyInputsW`: `RecordMatch`, `PolicyInputs` for `WindowInputs` (no `hJ`).  The only new
    field is `hJt : Jt ≤ J.J`, linking the numeric constant `J.J` to the table bound.
  * `ordinary_coreW`, `fast_coreW`, `failure_subset_coverW`, `policyCover_of_inputsW`,
    `childData_of_policyInputsW`: the checked statements with `PolicyInputsW` (and the table bound `Jt`)
    replacing `PolicyInputs`.
  The checked declarations are not changed; `RecordMatch.toW` turns an old `RecordMatch` into a new one.
-/
import PolicyChildData
import ParentWindowLocal

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
open ORRW.ParentFastRelaxation (ParentInputs RelaxedAt)
open ORRW.ParentWindowLocal (WindowInputs)

/-! ## 1. Window-local displacement of the retained record -/

section Displacement

variable {d : ℕ} {I L : Type*}

/-- Along a window in which the policy follows the ordinary ticks, the retained record moves by at
most the table displacement per tick. -/
theorem policy_window_disp (T : Table (Cell d) I L) (Jt : ℝ) (hJt : 0 ≤ Jt)
    (hstep : ∀ r z, dist (tick T r z).1 z.1 ≤ Jt)
    (Yp : List (Rows I L) → ORRW.ChildRestriction.St (Cell d) I) (D B : Set (Cell d)) (h : ℕ)
    (step : ∀ p r, (tick T r (Yp p)).1 ∈ D → Yp (p ++ [r]) = tick T r (Yp p))
    (inside : ∀ z : ORRW.ChildRestriction.St (Cell d) I, z.1 ∈ B →
      ∀ q : List (Rows I L), q.length ≤ h → (run T z q).1 ∈ D)
    (q : List (Rows I L)) (t : ℕ) (hs : (Yp (q.take t)).1 ∈ B) (j : ℕ) (hj : j ≤ h) :
    dist (Yp (q.take (t + j))).1 (Yp (q.take t)).1 ≤ (j : ℝ) * Jt := by
  have hlen : ((q.drop t).take j).length ≤ h := (List.length_take_le _ _).trans hj
  have hag := record_agrees T Yp D B h step inside (q.take t) hs ((q.drop t).take j) hlen
  have hrun := ORRW.ChildRestriction.run_dist T Jt hstep ((q.drop t).take j) (Yp (q.take t))
  have hl : (((q.drop t).take j).length : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast List.length_take_le _ _
  rw [List.take_add, hag]
  exact hrun.trans (mul_le_mul_of_nonneg_right hl hJt)

/-- **The window-local displacement for the actual retained record.**  A start in
`closedBall c (1.01 R)` is followed by `h_r` ticks of the plain walk: the displacement is at most `Jt h_r`,
provided `Jt h_r ≤ R/100` and the policy follows ticks that stay in `closedBall c (4 R)`. -/
theorem record_window_local (T : Table (Cell d) I L) (Jt : ℝ) (hJt : 0 ≤ Jt)
    (hstep : ∀ r z, dist (tick T r z).1 z.1 ≤ Jt)
    (Yp : List (Rows I L) → ORRW.ChildRestriction.St (Cell d) I) (c : Cell d) (R : ℝ)
    (hR : 0 ≤ R) (hr : ℕ) (hJhr : Jt * (hr : ℝ) ≤ R / 100)
    (step4 : ∀ p r, (tick T r (Yp p)).1 ∈ Metric.closedBall c (4 * R) →
      Yp (p ++ [r]) = tick T r (Yp p))
    (q : List (Rows I L)) (t j : ℕ)
    (hst : (Yp (q.take t)).1 ∈ Metric.closedBall c (1.01 * R)) (htj : t ≤ j) (hjt : j < t + hr) :
    dist (Yp (q.take j)).1 (Yp (q.take t)).1 ≤ Jt * (hr : ℝ) := by
  have inside4 : ∀ z : ORRW.ChildRestriction.St (Cell d) I, z.1 ∈ Metric.closedBall c (1.01 * R) →
      ∀ q : List (Rows I L), q.length ≤ hr → (run T z q).1 ∈ Metric.closedBall c (4 * R) := by
    intro z hz q' hq'
    have h1 := ORRW.ChildRestriction.run_dist T Jt hstep q' z
    have h2 : (q'.length : ℝ) * Jt ≤ (hr : ℝ) * Jt :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hq') hJt
    have h2' : (hr : ℝ) * Jt = Jt * (hr : ℝ) := mul_comm _ _
    rw [Metric.mem_closedBall] at hz ⊢
    have h3 := dist_triangle (run T z q').1 z.1 c
    linarith [hJhr, h1, h2, h2', h3, hz, hR]
  have hdisp := policy_window_disp T Jt hJt hstep Yp (Metric.closedBall c (4 * R))
    (Metric.closedBall c (1.01 * R)) hr step4 inside4 q t hst (j - t) (by omega)
  rw [Nat.add_sub_of_le htj] at hdisp
  have hjl : ((j - t : ℕ) : ℝ) ≤ (hr : ℝ) := by exact_mod_cast (by omega : j - t ≤ hr)
  calc dist (Yp (q.take j)).1 (Yp (q.take t)).1 ≤ ((j - t : ℕ) : ℝ) * Jt := hdisp
    _ ≤ (hr : ℝ) * Jt := mul_le_mul_of_nonneg_right hjl hJt
    _ = Jt * (hr : ℝ) := mul_comm _ _

/-- **The large-scale inequality, with its quantifier order.**  The threshold depends only on `d` and on the
table displacement bound `Jt`; it does not depend on the table's marks, the centre, the horizon or the policy. -/
theorem hr_disp_eventually (hd : 1 ≤ d) (Jt : ℝ) :
    ∀ᶠ R : ℝ in atTop, Jt * (hScale (rScale d R : ℝ) : ℝ) ≤ R / 100 := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.9)).eventually
    (eventually_ge_atTop (400 * |Jt|))
  filter_upwards [grow, eventually_ge_atTop (1 : ℝ)] with R hg hR
  have hg' : 400 * |Jt| ≤ R ^ (0.9 : ℝ) := hg
  have hR0 : 0 < R := by linarith
  have h1 := hScale_r_le hd hR
  have he := eta_le hd
  have ha : R ^ (eta d * 0.04) * R ^ (0.9 : ℝ) ≤ R := by
    rw [← Real.rpow_add hR0]
    calc R ^ (eta d * 0.04 + 0.9) ≤ R ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hR (by linarith [he])
      _ = R := Real.rpow_one R
  have hpos : 0 ≤ R ^ (eta d * 0.04) := Real.rpow_nonneg hR0.le _
  calc Jt * (hScale (rScale d R : ℝ) : ℝ) ≤ |Jt| * (hScale (rScale d R : ℝ) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self Jt) (Nat.cast_nonneg _)
    _ ≤ |Jt| * (4 * R ^ (eta d * 0.04)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (4 * |Jt|) * R ^ (eta d * 0.04) := by ring
    _ ≤ (R ^ (0.9 : ℝ) / 100) * R ^ (eta d * 0.04) :=
        mul_le_mul_of_nonneg_right (by linarith [hg']) hpos
    _ = (R ^ (eta d * 0.04) * R ^ (0.9 : ℝ)) / 100 := by ring
    _ ≤ R / 100 := by linarith [ha]

end Displacement

/-! ## 2. Relaxation and the match, without `hJ` -/

section Relaxation

/-- **`RelaxedAt ⟹ Relaxed`.**  The parent test `RelaxedAt` (closed ball of radius `ρ R`, trace
`J.trace`, constant `J.K`) implies the controller test `Relaxed` (open ball of radius `C.rho * C.S.R`,
cells of the record, constant `C.K`) at a tick `j` of the record, once the centre is translated by `c`,
the trace contains the translated record, `C.rho * C.S.R ≤ J.ρ * J.R`, `J.R = C.S.R` and `J.K ≤ C.K`. -/
theorem relaxed_of_relaxedAtW {d : ℕ} {I : Type*} (Cc : Conc (Cell d))
    (rec : List (ORRW.ChildRestriction.St (Cell d) I)) (c : Cell d) (J : WindowInputs d) (j : ℕ)
    (z : ORRW.ChildRestriction.St (Cell d) I) (hz : rec[j]? = some z) (hY : J.Y j = z.1 - c)
    (htr : (cellsThrough rec j).image (fun y => y - c) ⊆ J.trace j)
    (hrad : Cc.rho * Cc.S.R ≤ J.ρ * J.R) (hRR : J.R = Cc.S.R) (hKK : J.K ≤ Cc.K)
    (h : ORRW.ParentFastRelaxation.RelaxedAt J.trace J.Y J.ρ J.R J.K j) :
    ORRW.ControllerWindowPredicates.Relaxed Cc rec j := by
  unfold ORRW.ControllerWindowPredicates.Relaxed
  refine ⟨z, hz, ?_⟩
  have hKl : J.K * Real.log J.R ≤ Cc.K * Real.log Cc.S.R := by
    rw [← hRR]
    exact mul_le_mul_of_nonneg_right hKK (by linarith [J.hlogR])
  unfold ORRW.ParentFastRelaxation.RelaxedAt ORRW.ParentFastRelaxation.Vpot at h
  rw [hY] at h
  unfold pot
  refine le_trans ?_ (le_trans h hKl)
  exact sum_shift_le
    ((cellsThrough rec j).filter (fun y => y ∈ Metric.ball z.1 (Cc.rho * Cc.S.R)))
    (J.trace j) c z.1 (J.ρ * J.R) (by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      exact ⟨htr (Finset.mem_image_of_mem (fun y => y - c) hy1),
        (le_of_lt (Metric.mem_ball.mp hy2)).trans hrad⟩)

end Relaxation

section Match

/-- **What a `WindowInputs` must say about the stopped record.**  The fields of `RecordMatch`, with
`WindowInputs` for `ParentInputs`, and `hJt : Jt ≤ J.J` linking the scale constant `J.J` of the parent inputs
to the table displacement bound `Jt`.  Nothing here bounds the distance between consecutive retained positions. -/
structure RecordMatchW {W I : Type*} {d : ℕ}
    (Yp : List W → ORRW.ChildRestriction.St (Cell d) I) (q : List W) (depth R : ℕ) (c : Cell d)
    (Cc : Conc (Cell d)) (Cex k1 Jt : ℝ) (J : WindowInputs d) : Prop where
  hR : J.R = (R : ℝ)
  hhr : J.hr = hScale (rScale d J.R : ℝ)
  hp : J.p = relaxedFraction (rScale d J.R : ℝ)
  hT : depth < J.T
  hY : ∀ t, t ≤ depth → J.Y t = (Yp (q.take t)).1 - c
  htrace : ∀ j, j < depth →
    (cellsThrough (stoppedRec Yp depth q) j).image (fun y => y - c) ⊆ J.trace j
  hρ : Cc.rho * Cc.S.R ≤ J.ρ * J.R
  hK : J.K ≤ Cc.K
  hEx : (((((Finset.range (depth + 1)).image J.Y).filter
        (fun y => ∃ x ∈ J.S, dist y x < (J.r : ℝ) ^ d)).card : ℕ) : ℝ) ≤
      Cex * k1 * (((rScale d J.R : ℕ) : ℝ) ^ d + 1) ^ d
  hlat : (↑(J.S.image (fun x => x + c)) : Set (Cell d)) ⊆ Cc.S.lat
  hcard : J.S.card ≤ Cc.S.k₁
  hρr : (J.r : ℝ) ^ d ≤ Cc.S.ρ
  hJt : Jt ≤ J.J

/-- An old `RecordMatch` gives a new one for the same data, with `hJ` forgotten. -/
theorem RecordMatch.toW {W I : Type*} {d : ℕ}
    {Yp : List W → ORRW.ChildRestriction.St (Cell d) I} {q : List W} {depth R : ℕ} {c : Cell d}
    {Cc : Conc (Cell d)} {Cex k1 Jt : ℝ} {J : ParentInputs d}
    (m : RecordMatch Yp q depth R c Cc Cex k1 J) (hJt : Jt ≤ J.J) :
    RecordMatchW Yp q depth R c Cc Cex k1 Jt (ORRW.ParentWindowLocal.WindowInputs.ofParent J) :=
  ⟨m.hR, m.hhr, m.hp, m.hT, m.hY, m.htrace, m.hρ, m.hK, m.hEx, m.hlat, m.hcard, m.hρr, hJt⟩

end Match

section RecordFields

variable {d : ℕ} {W I : Type*}

/-- **The trace field from the record.**  If `J.Y` is the centred position process and `J.trace j` is the
set of `J.Y t`, `t ≤ j` (only `⊇` is needed; `J.htrace` is the other inclusion), then the translated cells of the record are in the trace. -/
theorem htrace_of_recordW (Yp : List W → ORRW.ChildRestriction.St (Cell d) I) (q : List W)
    (depth : ℕ) (c : Cell d) (J : WindowInputs d)
    (hY : ∀ t, J.Y t = (Yp (q.take t)).1 - c)
    (htr : ∀ j, (Finset.range (j + 1)).image J.Y ⊆ J.trace j) :
    ∀ j, j < depth →
      (cellsThrough (stoppedRec Yp depth q) j).image (fun y => y - c) ⊆ J.trace j := by
  intro j hj y' hy'
  obtain ⟨y, hyc, hyy⟩ := Finset.mem_image.mp hy'
  obtain ⟨t, htj, hty⟩ := cellsThrough_stoppedRec hj hyc
  refine htr j ?_
  rw [← hyy, Finset.mem_image]
  refine ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_le htj), ?_⟩
  rw [hY t, hty]

/-- **`RecordMatchW` from the record.**  The identification fields (`hT`, `hY`, `htrace`) follow from
`J.Y t = (Yp (q.take t)).1 - c`, `{J.Y t | t ≤ j} ⊆ J.trace j` and `depth < J.T`.  Nothing about the
distance between consecutive retained positions is required. -/
theorem recordMatchW_of_record (Yp : List W → ORRW.ChildRestriction.St (Cell d) I) (q : List W)
    (depth R : ℕ) (c : Cell d) (Cc : Conc (Cell d)) (Cex k1 Jt : ℝ) (J : WindowInputs d)
    (hY : ∀ t, J.Y t = (Yp (q.take t)).1 - c)
    (htr : ∀ j, (Finset.range (j + 1)).image J.Y ⊆ J.trace j)
    (hT : depth < J.T)
    (hR : J.R = (R : ℝ)) (hhr : J.hr = hScale (rScale d J.R : ℝ))
    (hp : J.p = relaxedFraction (rScale d J.R : ℝ))
    (hρ : Cc.rho * Cc.S.R ≤ J.ρ * J.R) (hK : J.K ≤ Cc.K)
    (hEx : (((((Finset.range (depth + 1)).image J.Y).filter
        (fun y => ∃ x ∈ J.S, dist y x < (J.r : ℝ) ^ d)).card : ℕ) : ℝ) ≤
      Cex * k1 * (((rScale d J.R : ℕ) : ℝ) ^ d + 1) ^ d)
    (hlat : (↑(J.S.image (fun x => x + c)) : Set (Cell d)) ⊆ Cc.S.lat)
    (hcard : J.S.card ≤ Cc.S.k₁) (hρr : (J.r : ℝ) ^ d ≤ Cc.S.ρ) (hJt : Jt ≤ J.J) :
    RecordMatchW Yp q depth R c Cc Cex k1 Jt J :=
  ⟨hR, hhr, hp, hT, fun t _ => hY t, htrace_of_recordW Yp q depth c J hY htr, hρ, hK, hEx, hlat,
    hcard, hρr, hJt⟩

end RecordFields


/-! ## 3. The ordinary branch -/

section Ordinary

/-- **Ordinary windows.**  If the stopped record has a completed failing ordinary window and does not
reach the cap, then for the index `k` equal to the number of earlier visits to `B(c, R)`, `k < ⌈C_v R² log R⌉₊`
and the window `[s, s+h)` with the `k`-th visit time `s` has a cell visited more than `h^{0.6}` times. -/
theorem ordinary_coreW {d : ℕ} {W I : Type*} (hd : 1 ≤ d) (Cex k1 : ℝ) (hC : 0 ≤ Cex)
    (hk : 0 ≤ k1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ (Yp : List W → ORRW.ChildRestriction.St (Cell d) I) (q : List W)
      (depth R N' : ℕ) (c : Cell d) (Cc : Conc (Cell d)) (Cv Jt : ℝ) (J : WindowInputs d),
      R₀ ≤ (R : ℝ) → depth ≤ N' → Cc.S.u = c → Cc.S.R = (R : ℝ) → Cc.S.h = hScale (R : ℝ) →
      Cc.M = ⌈Cv * (R : ℝ) ^ 2 * Real.log (R : ℝ)⌉₊ → Cc.S.p ≤ relaxedFraction (R : ℝ) →
      RecordMatchW Yp q depth R c Cc Cex k1 Jt J →
      (∀ s, s < depth → (Yp (q.take s)).1 ∈ Metric.ball c (R : ℝ) → ∀ j, j ≤ hScale (R : ℝ) →
        (Yp (q.take (s + j))).1 ∈ Metric.ball c (1.01 * (R : ℝ))) →
      (∀ t j, t + J.hr ≤ depth → (Yp (q.take t)).1 ∈ Metric.closedBall c (1.01 * (R : ℝ)) →
        t ≤ j → j < t + J.hr →
        dist (Yp (q.take j)).1 (Yp (q.take t)).1 ≤ J.J * (J.hr : ℝ)) →
      ¬ cpConc Cc (stoppedRec Yp depth q) → ordFail Cc (stoppedRec Yp depth q) →
      ∃ k, k < ⌈Cv * (R : ℝ) ^ 2 * Real.log (R : ℝ)⌉₊ ∧
        visitTime (fun p => (Yp p).1 ∈ Metric.ball c (R : ℝ)) N' k q < N' ∧
        visitTime (fun p => (Yp p).1 ∈ Metric.ball c (R : ℝ)) N' k q + hScale (R : ℝ) ≤
          min N' depth ∧
        ∃ u, (hScale (R : ℝ) : ℝ) ^ (0.6 : ℝ) <
          cellVisits (fun j => (Yp (q.take (visitTime
            (fun p => (Yp p).1 ∈ Metric.ball c (R : ℝ)) N' k q + j))).1) u (hScale (R : ℝ)) := by
  obtain ⟨R₀, hR₀, hOW⟩ := ORRW.ParentWindowLocal.ordinary_windowW hd Cex k1 hC hk
  refine ⟨R₀, hR₀, ?_⟩
  intro Yp q depth R N' c Cc Cv Jt J hR0 hdN hu hRC hh hM hpR hm hwin hrecloc hnc hord
  obtain ⟨s, hsh, hstart, hfail⟩ := hord
  obtain ⟨z, hz, hzb⟩ := hstart
  obtain ⟨hs, hzY⟩ := lt_of_stoppedRec_getElem? Yp depth q hz
  have hsball : (Yp (q.take s)).1 ∈ Metric.ball c (R : ℝ) := by
    rw [hzY]
    simpa [hu, hRC] using hzb
  have hsN : s < N' := lt_of_lt_of_le hs hdN
  have hsh' : s + hScale (R : ℝ) ≤ depth := by
    rw [hh, stoppedRec_length] at hsh
    exact hsh
  have hH : hScale J.R = hScale (R : ℝ) := by rw [hm.hR]
  have hsh2 : s + hScale J.R ≤ depth := by rw [hH]; exact hsh'
  -- the index of the visit
  have hvt : visitTime (fun p => (Yp p).1 ∈ Metric.ball c (R : ℝ)) N'
      (((Finset.range s).filter fun i => (Yp (q.take i)).1 ∈ Metric.ball c (R : ℝ)).card) q = s :=
    visitTime_eq_of_visit _ N' s q hsN hsball
  -- the index is below the cap
  have hkM : ((Finset.range s).filter fun i => (Yp (q.take i)).1 ∈ Metric.ball c (R : ℝ)).card <
      Cc.M := by
    unfold cpConc at hnc
    have hlt : ((Finset.range depth).filter
        fun i => (Yp (q.take i)).1 ∈ Metric.ball Cc.S.u Cc.S.R).card < Cc.M := by
      rw [← length_filter_map_range (fun j => Yp (q.take j))
        (fun z => z.1 ∈ Metric.ball Cc.S.u Cc.S.R) depth]
      exact not_le.mp hnc
    have hsub : insert s ((Finset.range s).filter
          fun i => (Yp (q.take i)).1 ∈ Metric.ball c (R : ℝ)) ⊆
        (Finset.range depth).filter fun i => (Yp (q.take i)).1 ∈ Metric.ball Cc.S.u Cc.S.R := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range]
      rcases Finset.mem_insert.mp hi with h1 | h1
      · refine ⟨by rw [h1]; exact hs, ?_⟩
        rw [h1, hu, hRC]
        exact hsball
      · obtain ⟨h2, h3⟩ := Finset.mem_filter.mp h1
        exact ⟨lt_trans (Finset.mem_range.mp h2) hs, by rw [hu, hRC]; exact h3⟩
    have hnot : s ∉ (Finset.range s).filter
        (fun i => (Yp (q.take i)).1 ∈ Metric.ball c (R : ℝ)) := by simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_not_mem hnot] at hcard
    omega
  refine ⟨((Finset.range s).filter fun i => (Yp (q.take i)).1 ∈ Metric.ball c (R : ℝ)).card,
    by rw [← hM]; exact hkM, ?_⟩
  rw [hvt]
  refine ⟨hsN, le_min (hsh'.trans hdN) hsh', ?_⟩
  by_contra hno
  push_neg at hno
  -- the data of `ordinary_window`
  have hEx : ∀ t, s ≤ t → t ≤ s + hScale J.R → (∃ x ∈ J.S, dist (J.Y t) x < (J.r : ℝ) ^ d) →
      J.Y t ∈ ((Finset.range (depth + 1)).image J.Y).filter
        (fun y => ∃ x ∈ J.S, dist y x < (J.r : ℝ) ^ d) := by
    intro t _ hts hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hts.trans hsh2)), rfl⟩, hq⟩
  have hV : ∀ c' : Cell d, (((Finset.Ico s (s + hScale J.R)).filter
      (fun j => J.Y j = c')).card : ℝ) ≤ (hScale J.R : ℝ) ^ (0.6 : ℝ) := by
    intro c'
    rw [hH]
    have e : cellVisits (fun j => (Yp (q.take (s + j))).1) (c' + c) (hScale (R : ℝ)) =
        ((Finset.Ico s (s + hScale (R : ℝ))).filter
          (fun j => (Yp (q.take j)).1 = c' + c)).card :=
      by
        convert cellVisits_window (fun t => (Yp (q.take t)).1) (c' + c) s (hScale (R : ℝ)) using 1
        congr 1
        ext
        simp
    have hsub : (Finset.Ico s (s + hScale (R : ℝ))).filter (fun j => J.Y j = c') ⊆
        (Finset.Ico s (s + hScale (R : ℝ))).filter (fun j => (Yp (q.take j)).1 = c' + c) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have hjd : j ≤ depth := le_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp hj.1).2 hsh')
      have h3 := hj.2
      rw [hm.hY j hjd] at h3
      exact sub_eq_iff_eq_add.mp h3
    have hcard : (((Finset.Ico s (s + hScale (R : ℝ))).filter (fun j => J.Y j = c')).card : ℝ) ≤
        (cellVisits (fun j => (Yp (q.take (s + j))).1) (c' + c) (hScale (R : ℝ)) : ℝ) := by
      rw [e]
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hno (c' + c))
  have hB : ∀ t, s ≤ t → t ≤ s + hScale J.R → ‖J.Y t‖ ≤ 1.01 * J.R := by
    intro t hst hts
    have hjh : t - s ≤ hScale (R : ℝ) := by rw [hH] at hts; omega
    have hin := hwin s hs hsball (t - s) hjh
    rw [Nat.add_sub_of_le hst] at hin
    rw [hm.hY t (hts.trans hsh2), ← dist_eq_norm, hm.hR]
    exact le_of_lt (Metric.mem_ball.mp hin)
  have hloc : ∀ t j, s ≤ t → t + J.hr ≤ s + hScale J.R → t ≤ j → j < t + J.hr →
      dist (J.Y j) (J.Y t) ≤ J.J * (J.hr : ℝ) := by
    intro t j hst hts htj hjt
    have hjd : j ≤ depth := by omega
    have htd : t ≤ depth := by omega
    have h1 := hB t hst (by omega)
    rw [hm.hY t htd, ← dist_eq_norm, hm.hR] at h1
    have h2 := hrecloc t j (by omega) (Metric.mem_closedBall.mpr h1) htj hjt
    rw [hm.hY j hjd, hm.hY t htd, dist_sub_right]
    exact h2
  have key := hOW J (by rw [hm.hR]; exact hR0) hm.hhr hm.hp
    (((Finset.range (depth + 1)).image J.Y).filter
      (fun y => ∃ x ∈ J.S, dist y x < (J.r : ℝ) ^ d)) s hEx hm.hEx hV
    (lt_of_le_of_lt hsh2 hm.hT) hB hloc
  -- the relaxed ticks of the parent test are relaxed ticks of the controller test
  have hrel : ∀ i ∈ Finset.Ico s (s + hScale J.R), ORRW.ParentFastRelaxation.RelaxedAt J.trace J.Y J.ρ J.R J.K i →
      ORRW.ControllerWindowPredicates.Relaxed Cc (stoppedRec Yp depth q) i := by
    intro i hi h1
    have hid : i < depth := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hsh2
    exact relaxed_of_relaxedAtW Cc (stoppedRec Yp depth q) c J i (Yp (q.take i))
      (stoppedRec_getElem?_of_lt Yp depth q hid) (hm.hY i hid.le) (hm.htrace i hid) hm.hρ
      (hm.hR.trans hRC.symm) hm.hK h1
  have hcnt : ((((Finset.Ico s (s + hScale J.R)).filter
        (ORRW.ParentFastRelaxation.RelaxedAt J.trace J.Y J.ρ J.R J.K)).card : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.Ico s (s + hScale J.R),
        (if ORRW.ControllerWindowPredicates.Relaxed Cc (stoppedRec Yp depth q) i then (1 : ℝ) else 0) := by
    refine le_trans (le_of_eq (Finset.sum_boole _ _).symm) (Finset.sum_le_sum ?_)
    intro i hi
    by_cases h1 : ORRW.ParentFastRelaxation.RelaxedAt J.trace J.Y J.ρ J.R J.K i
    · simp [h1, hrel i hi h1]
    · by_cases h2 : ORRW.ControllerWindowPredicates.Relaxed Cc (stoppedRec Yp depth q) i <;>
        simp [h1, h2]
  have hh' : Cc.S.h = hScale J.R := by rw [hh, hH]
  unfold FailsAt at hfail
  rw [hh'] at hfail
  have hpJ : Cc.S.p ≤ relaxedFraction J.R := by rw [hm.hR]; exact hpR
  have hmul : Cc.S.p * (hScale J.R : ℝ) ≤ relaxedFraction J.R * (hScale J.R : ℝ) :=
    mul_le_mul_of_nonneg_right hpJ (Nat.cast_nonneg _)
  linarith [key, hcnt, hfail, hmul]

end Ordinary

/-! ## 4. The fast branch -/

section Fast

/-- **Fast windows.**  The translate `L = S + c` of the flag net of `J` is an admissible list of at most
`k₁` lattice centres whose balls of radius `C.S.ρ` cover the starts of all completed failing fast windows
of the stopped record.  Hence `fastFail` is false. -/
theorem fast_coreW {d : ℕ} {W I : Type*} (hd : 1 ≤ d)
    (Yp : List W → ORRW.ChildRestriction.St (Cell d) I) (q : List W) (depth R : ℕ) (c : Cell d)
    (Cc : Conc (Cell d)) (Cex k1 Jt : ℝ) (J : WindowInputs d)
    (hu : Cc.S.u = c) (hRC : Cc.S.R = (R : ℝ)) (hh' : Cc.S.h' = hScale (rScale d (R : ℝ) : ℝ))
    (hpR : Cc.S.p ≤ relaxedFraction (R : ℝ)) (hRexp : Real.exp (4 / eta d) ≤ (R : ℝ))
    (hm : RecordMatchW Yp q depth R c Cc Cex k1 Jt J)
    (hrecloc : ∀ t j, t + J.hr ≤ depth → (Yp (q.take t)).1 ∈ Metric.closedBall c (1.01 * (R : ℝ)) →
      t ≤ j → j < t + J.hr →
      dist (Yp (q.take j)).1 (Yp (q.take t)).1 ≤ J.J * (J.hr : ℝ)) :
    ¬ fastFail Cc (stoppedRec Yp depth q) := by
  have hhr : Cc.S.h' = J.hr := by rw [hm.hhr, hm.hR]; exact hh'
  have hlog : (1 : ℝ) ≤ Real.log (R : ℝ) := by
    have h1 := J.hlogR
    rwa [hm.hR] at h1
  have hpJ : Cc.S.p ≤ J.p := by
    have hb := (manuscript_fraction_bounds hd hRexp).2.2
    have hnn : 0 ≤ 1 / Real.log (R : ℝ) := div_nonneg zero_le_one (by linarith [hlog])
    rw [hm.hp, hm.hR]
    linarith [hpR, hb, hnn]
  unfold fastFail
  refine not_not.mpr ⟨J.S.image (fun x => x + c), hm.hlat,
    (Finset.card_image_le).trans hm.hcard, ?_⟩
  rintro s ⟨hsh, ⟨z, hz, hzb⟩, hfail⟩
  obtain ⟨hs, hzY⟩ := lt_of_stoppedRec_getElem? Yp depth q hz
  have hsh' : s + J.hr ≤ depth := by
    rw [stoppedRec_length, hhr] at hsh
    exact hsh
  have hY1 : J.Y s = z.1 - c := by rw [hm.hY s hs.le, hzY]
  have hdz : dist z.1 c < (R : ℝ) := by
    have h1 := Metric.mem_ball.mp hzb
    rwa [hu, hRC] at h1
  have hex : ∃ x ∈ J.S, dist (J.Y s) x < (J.r : ℝ) ^ d := by
    by_contra hno
    push_neg at hno
    have hnorm : ‖J.Y s‖ ≤ 1.01 * J.R := by
      rw [hY1, ← dist_eq_norm, hm.hR]
      linarith [hdz, (dist_nonneg : 0 ≤ dist z.1 c)]
    have hloc : ∀ j, s ≤ j → j < s + J.hr → dist (J.Y j) (J.Y s) ≤ J.J * (J.hr : ℝ) := by
      intro j hsj hjs
      have hjd : j ≤ depth := by omega
      have hst : (Yp (q.take s)).1 ∈ Metric.closedBall c (1.01 * (R : ℝ)) := by
        rw [hzY, Metric.mem_closedBall]
        linarith [hdz, (dist_nonneg : 0 ≤ dist z.1 c)]
      have h2 := hrecloc s j hsh' hst hsj hjs
      rw [hm.hY j hjd, hm.hY s hs.le, dist_sub_right]
      exact h2
    have hrelax := ORRW.ParentWindowLocal.window_parent_relaxedW J hnorm
      (lt_of_le_of_lt hsh' hm.hT) hno hloc
    have hcnt : ((((Finset.Ico s (s + J.hr)).filter
          (ORRW.ParentFastRelaxation.RelaxedAt J.trace J.Y J.ρ J.R J.K)).card : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.Ico s (s + J.hr),
          (if ORRW.ControllerWindowPredicates.Relaxed Cc (stoppedRec Yp depth q) i then (1 : ℝ) else 0) := by
      refine le_trans (le_of_eq (Finset.sum_boole _ _).symm) (Finset.sum_le_sum ?_)
      intro i hi
      have hid : i < depth := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hsh'
      by_cases h1 : ORRW.ParentFastRelaxation.RelaxedAt J.trace J.Y J.ρ J.R J.K i
      · have h2 : ORRW.ControllerWindowPredicates.Relaxed Cc (stoppedRec Yp depth q) i :=
          relaxed_of_relaxedAtW Cc (stoppedRec Yp depth q) c J i (Yp (q.take i))
            (stoppedRec_getElem?_of_lt Yp depth q hid) (hm.hY i hid.le) (hm.htrace i hid) hm.hρ
            (hm.hR.trans hRC.symm) hm.hK h1
        simp [h1, h2]
      · by_cases h2 : ORRW.ControllerWindowPredicates.Relaxed Cc (stoppedRec Yp depth q) i <;>
          simp [h1, h2]
    unfold FailsAt at hfail
    rw [hhr] at hfail
    have hmul : Cc.S.p * (J.hr : ℝ) ≤ J.p * (J.hr : ℝ) :=
      mul_le_mul_of_nonneg_right hpJ (Nat.cast_nonneg _)
    linarith [hrelax, hcnt, hfail, hmul]
  obtain ⟨x, hxS, hxd⟩ := hex
  unfold Covered
  refine ⟨z, hz, x + c, Finset.mem_image.mpr ⟨x, hxS, rfl⟩, ?_⟩
  rw [Metric.mem_ball]
  calc dist z.1 (x + c) = dist (z.1 - c) x := by
        rw [← dist_sub_right z.1 (x + c) c, add_sub_cancel_right]
    _ = dist (J.Y s) x := by rw [hY1]
    _ < (J.r : ℝ) ^ d := hxd
    _ ≤ Cc.S.ρ := hm.hρr

end Fast

/-! ## 5. The exact inclusion consumed by `PolicyCover` -/

section Cover

variable {d : ℕ} {I L : Type*}

/-- **The analytic input, without `hJ`.**  As `PolicyInputs`, with `WindowInputs` and the table bound `Jt`. -/
def PolicyInputsW (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (Cex k1 Jt : ℝ) (policy : CoverPolicy T i R N c C)
    (Trig : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) : Prop :=
  ∀ w, w ∉ Trig → childPolicyFails policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w) →
    ∃ J : WindowInputs d, RecordMatchW (fun p => (policyAt policy p).1) (List.ofFn w)
      (policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)) R c C Cex k1 Jt J

/-- **The failure event is covered by the trigger event and the failing windows of the actual record.**
For the exact policy `policy`, the padding `padRestrict (N+1) (hScale R + 1)`, the stopping depth `policyDepth`
and the arguments of `windowFail` consumed by `PolicyCover`, outside `Trig` a failing word lies in some
`windowFail k`, `k < ⌈C_v R² log R⌉₊`.  The fast branch is excluded by `fast_core`. -/
theorem failure_subset_coverW (hd : 1 ≤ d) (Cex k1 : ℝ) (hC : 0 ≤ Cex) (hk : 0 ≤ k1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
      (C : Conc (Cell d)) (Cv Jt : ℝ) (policy : CoverPolicy T i R N c C)
      (Trig : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)),
      R₀ ≤ (R : ℝ) → 0 ≤ Jt → (∀ r z, dist (tick T r z).1 z.1 ≤ Jt) →
      (∀ z : ORRW.ChildRestriction.St (Cell d) I, z.1 ∈ Metric.ball c (R : ℝ) →
        ∀ q : List (Rows I L), q.length ≤ hScale (R : ℝ) →
          (run T z q).1 ∈ Metric.ball c (1.01 * (R : ℝ))) →
      C.S.u = c → C.S.R = (R : ℝ) → C.S.h = hScale (R : ℝ) →
      C.S.h' = hScale (rScale d (R : ℝ) : ℝ) →
      C.M = ⌈Cv * (R : ℝ) ^ 2 * Real.log (R : ℝ)⌉₊ → C.S.p ≤ relaxedFraction (R : ℝ) →
      Real.exp (4 / eta d) ≤ (R : ℝ) →
      PolicyInputsW T i R N c C Cex k1 Jt policy Trig →
      {w | childPolicyFails policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)} ⊆
        Trig ∪ ⋃ k ∈ Finset.range ⌈Cv * (R : ℝ) ^ 2 * Real.log (R : ℝ)⌉₊,
          windowFail (fun p => (policyAt policy p).1) (Metric.ball c (R : ℝ)) (N + 1)
            (hScale (R : ℝ)) k
            (fun w => policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)) := by
  obtain ⟨R₀, hR₀, hordc⟩ := ordinary_coreW (W := Rows I L) (I := I) hd Cex k1 hC hk
  refine ⟨R₀, hR₀, ?_⟩
  intro T i R N c C Cv Jt policy Trig hR0 hJt hstep inside hu hRC hh hh' hM hpR hRexp hinputs w hw
  by_cases hT : w ∈ Trig
  · exact Or.inl hT
  · refine Or.inr ?_
    have hw' : childPolicyFails policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w) := hw
    obtain ⟨J, hm⟩ := hinputs w hT hw'
    have hdepth : policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w) ≤ N + 1 :=
      policyDepth_le policy _
    -- the failure test on the stopped record of the padded word
    have h1 := (childPolicyFails_iff_record (freshSetup T (Metric.closedBall c (4 * (R : ℝ))))
      (recTest (cpConc C)) (fun xs => flConc C xs ∧ ¬ cpConc C xs) policy
      (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)).mp hw'
    have e : (([] : List (ORRW.ChildRestriction.St (Cell d) I)) ++
        (List.range (policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w))).map
          (fun j => (policyAt policy (((List.ofFn (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)).take
            (policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w))).take j)).1)) =
        stoppedRec (fun p => (policyAt policy p).1)
          (policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)) (List.ofFn w) := by
      rw [List.nil_append, ofFn_padRestrict]
      exact stoppedRec_take (fun p => (policyAt policy p).1) (List.ofFn w) (N + 1) _ hdepth
    have hrec := (congrArg (fun xs => flConc C xs ∧ ¬ cpConc C xs) e).mp h1
    -- the one step legality and the buffer
    have step4 : ∀ (p : List (Rows I L)) (r : Rows I L),
        (tick T r ((fun p => (policyAt policy p).1) p)).1 ∈ Metric.closedBall c (4 * (R : ℝ)) →
          (fun p => (policyAt policy p).1) (p ++ [r]) =
            tick T r ((fun p => (policyAt policy p).1) p) := by
      intro p r hD
      apply policyAt_step (freshSetup T (Metric.closedBall c (4 * (R : ℝ)))) _ _ policy p r
      exact hD
    have step : ∀ (p : List (Rows I L)) (r : Rows I L),
        (tick T r ((fun p => (policyAt policy p).1) p)).1 ∈ Metric.ball c (1.01 * (R : ℝ)) →
          (fun p => (policyAt policy p).1) (p ++ [r]) =
            tick T r ((fun p => (policyAt policy p).1) p) := by
      intro p r hD
      exact step4 p r ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall
          (by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ (R : ℝ))]))) hD)
    -- the window-local displacement of the retained record
    have hJhr' : Jt * (J.hr : ℝ) ≤ (R : ℝ) / 100 := by
      have h1 : Jt * (J.hr : ℝ) ≤ J.J * (J.hr : ℝ) :=
        mul_le_mul_of_nonneg_right hm.hJt (Nat.cast_nonneg _)
      have h2 := J.hJhr
      rw [hm.hR] at h2
      linarith [h1, h2]
    have hrecloc : ∀ t j, t + J.hr ≤
        policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w) →
        (policyAt policy ((List.ofFn w).take t)).1.1 ∈ Metric.closedBall c (1.01 * (R : ℝ)) →
        t ≤ j → j < t + J.hr →
        dist (policyAt policy ((List.ofFn w).take j)).1.1
          (policyAt policy ((List.ofFn w).take t)).1.1 ≤ J.J * (J.hr : ℝ) := by
      intro t j _ hst htj hjt
      have h1 := record_window_local T Jt hJt hstep (fun p => (policyAt policy p).1) c (R : ℝ)
        (Nat.cast_nonneg R) J.hr hJhr' step4 (List.ofFn w) t j hst htj hjt
      exact h1.trans (mul_le_mul_of_nonneg_right hm.hJt (Nat.cast_nonneg _))
    rcases hrec.1 with hord | hfast
    · obtain ⟨k, hk', h2, h3, u, hu'⟩ := hordc (fun p => (policyAt policy p).1) (List.ofFn w)
        (policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)) R (N + 1) c C Cv Jt J hR0
        hdepth hu hRC hh hM hpR hm
        (fun s _ hs j hj => policy_window_inside T (fun p => (policyAt policy p).1)
          (Metric.ball c (1.01 * (R : ℝ))) (Metric.ball c (R : ℝ)) (hScale (R : ℝ)) step inside
          (List.ofFn w) s hs j hj)
        hrecloc hrec.2 hord
      refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk', ?_⟩
      simp only [windowFail, Set.mem_setOf_eq]
      exact ⟨h2, h3, u, hu'⟩
    · exact absurd hfast (fast_coreW hd (fun p => (policyAt policy p).1) (List.ofFn w)
        (policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)) R c C Cex k1 Jt J hu hRC
        hh' hpR hRexp hm hrecloc)

end Cover

/-! ## 6. `PolicyCover` and the child data -/

section Consumer

variable {d : ℕ} {I L : Type*} [MeasurableSpace L]

/-- **`PolicyCover` from the trigger event and `PolicyInputsW`.** -/
theorem policyCover_of_inputsW (hd : 1 ≤ d) (Cex k1 : ℝ) (hC : 0 ≤ Cex) (hk : 0 ≤ k1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (i : I) (R N : ℕ)
      (c : Cell d) (C : Conc (Cell d)) (Cv Pc Jt : ℝ),
      R₀ ≤ (R : ℝ) → 0 ≤ Jt → (∀ r z, dist (tick T r z).1 z.1 ≤ Jt) →
      (∀ z : ORRW.ChildRestriction.St (Cell d) I, z.1 ∈ Metric.ball c (R : ℝ) →
        ∀ q : List (Rows I L), q.length ≤ hScale (R : ℝ) →
          (run T z q).1 ∈ Metric.ball c (1.01 * (R : ℝ))) →
      C.S.u = c → C.S.R = (R : ℝ) → C.S.h = hScale (R : ℝ) →
      C.S.h' = hScale (rScale d (R : ℝ) : ℝ) →
      C.M = ⌈Cv * (R : ℝ) ^ 2 * Real.log (R : ℝ)⌉₊ → C.S.p ≤ relaxedFraction (R : ℝ) →
      Real.exp (4 / eta d) ≤ (R : ℝ) →
      (∀ policy : CoverPolicy T i R N c C,
        ∃ Trig : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L),
          (iid ν (N + 1 + (hScale (R : ℝ) + 1))).real Trig ≤ 3 * (R : ℝ) ^ (-(Pc + 5)) ∧
          PolicyInputsW T i R N c C Cex k1 Jt policy Trig) →
      PolicyCover T ν i R N c C Cv Pc := by
  obtain ⟨R₀, hR₀, hsub⟩ := failure_subset_coverW (I := I) (L := L) hd Cex k1 hC hk
  refine ⟨R₀, hR₀, ?_⟩
  intro T ν i R N c C Cv Pc Jt hR0 hJt hstep inside hu hRC hh hh' hM hpR hRexp hyp policy
  obtain ⟨Trig, hTrig, hinp⟩ := hyp policy
  exact ⟨Trig, hTrig,
    hsub T i R N c C Cv Jt policy Trig hR0 hJt hstep inside hu hRC hh hh' hM hpR hRexp hinp⟩

end Consumer

section ChildData

variable {d : ℕ} {I L : Type*}
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [Nonempty L]

/-- **`childData_of_policyInputs` without globally bounded retained jumps.**  The premises are those of
`childData_of_policyInputs`, with `PolicyInputsW` (no `hJ`) and the displacement bound `Jt` of the table. -/
theorem childData_of_policyInputsW (T : Table (Cell d) I L) (hd : 1 ≤ d)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (Cv Pc Cex k1 : ℝ) (hCv : 0 ≤ Cv) (hPc : 0 ≤ Pc) (hCex : 0 ≤ Cex) (hk1 : 0 ≤ k1)
    (Jt : ℝ) (hJt : 0 ≤ Jt)
    (hstep : ∀ r z, dist (tick (changeCoordinates W T) r z).1 z.1 ≤ Jt) :
    let S := changeCoordinates W T
    ∀ᶠ R : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1) (Kc : ℝ) (count : ℕ) (lat : Set (Cell d)),
      let ν := tickLaw I L a ha
      let C := fun c => policyWindowTests R c Cv Kc count lat
      (∀ z : St (Cell d) I, (iid ν (hScale R + 1)).real
        {w | ∃ u, (hScale R : ℝ) ^ (0.6 : ℝ) <
          cellVisits (markedProposalCell T z w) u (hScale R + 1)} ≤
          (hScale R : ℝ) ^ (-(25 * (Pc + 9)))) →
      (∀ n, 100 * R ^ 2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n + 1 ≤ M →
        ∀ policy : CoverPolicy S i R (M + R ^ 2) x (C x),
        ∃ Trig, (iid ν (M + R ^ 2 + 1 + (hScale R + 1))).real Trig ≤
          3 * (R : ℝ) ^ (-(Pc + 5)) ∧
          PolicyInputsW S i R (M + R ^ 2) x (C x) Cex k1 Jt policy Trig) →
      ChildData S a ha Cv Pc Kc R := by
  intro S
  obtain ⟨R₀, hbase, makeCover⟩ := policyCover_of_inputsW (I := I) (L := L) hd Cex k1 hCex hk1
  have buf := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (ORRW.ObservedRowController.ordinary_window_buffer S)
  have size := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (max R₀ (Real.exp (4 / eta d)))
  filter_upwards [childData_changeCoordinates_of_cover T W inv Cv Pc hCv hPc, buf, size]
    with R child inside large
  intro a ha Kc count lat ν C site data
  have hR₀ := (le_max_left _ _).trans large
  have hexp := (le_max_right _ _).trans large
  have hlog : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by linarith [hbase, hR₀])
  have hp : (3 / 4 : ℝ) ≤ relaxedFraction R := by
    unfold relaxedFraction
    linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) hlog]
  apply child a ha Kc C (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => le_rfl) (fun _ => hp) (fun _ => rfl) site
  intro n hn i x M hM
  exact makeCover S ν i R (M + R ^ 2) x (C x) Cv Pc Jt hR₀ hJt hstep (inside x)
    rfl rfl rfl rfl rfl le_rfl hexp (data n hn i x M hM)

omit [MeasurableSpace L] [MeasurableSingletonClass L] [Nonempty L] in
/-- The table bound `Jt` exists for the transformed table. -/
theorem exists_stepBound (T : Table (Cell d) I L) (W : Matrix (Fin d) (Fin d) ℝ) :
    ∃ Jt : ℝ, 0 ≤ Jt ∧ ∀ r z, dist (tick (changeCoordinates W T) r z).1 z.1 ≤ Jt :=
  ORRW.ObservedRowController.finite_step_bound (changeCoordinates W T)

end ChildData

#print axioms policy_window_disp
#print axioms record_window_local
#print axioms hr_disp_eventually
#print axioms relaxed_of_relaxedAtW
#print axioms RecordMatch.toW
#print axioms htrace_of_recordW
#print axioms recordMatchW_of_record
#print axioms ordinary_coreW
#print axioms fast_coreW
#print axioms failure_subset_coverW
#print axioms policyCover_of_inputsW
#print axioms childData_of_policyInputsW
#print axioms exists_stepBound

end ORRW.Theorem11.Coupling
