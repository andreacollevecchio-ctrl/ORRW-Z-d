/-
  Task 56. Controller failure on the observed policy record.

  The deterministic inclusion `Fail ⊆ Trig ∪ ⋃_{k<⌈C_v R² log R⌉} windowFail k` for the observed
  record of a `ChildPolicy`.  Both branches of `flConc` are treated on the stopped record

      `stoppedRec Yp depth q = [Yp (q.take 0), …, Yp (q.take (depth-1))]`,

  with `Yp p = (policyAt policy p).1`, `q = List.ofFn w` the padded word and `depth = policyDepth`.

  * `stoppedRec_take`           : the record produced by `childPolicyFails_iff_record` on the padded word.
  * `ordinary_core`             : a completed failing ordinary window (`ordFail`, `¬ cpConc`) yields
                                  an index `k < ⌈C_v R² log R⌉₊` for which the actual `windowFail k` holds.
  * `fast_core`                 : the list `L = S + c` of at most `k₁` lattice centres covers the starts of all
                                  completed failing fast windows, so `fastFail` is false.
  * `failure_subset_cover`      : the inclusion for the exact policy, padding, stopping depth, cap and
                                  `windowFail` arguments consumed by `PolicyCover`.
  * `policyCover_of_inputs`     : `PolicyCover` from the trigger event and `PolicyInputs`.

  `PolicyInputs` (the `RecordMatch` of a `ParentInputs`) is the only analytic input.  It does not assert the
  inclusion and does not assert that any window passes: it supplies the fine-scale data of the record outside
  the trigger event (`fineTest`, `logEst`, `hcells`, `hmax`, …, as fields of `ParentInputs`), the identification
  of `ParentInputs.Y`, `ParentInputs.trace` with the record, and the parameter relations listed in
  `RecordMatch`.
-/
import PolicyCoverCoordinates

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
open ORRW.ParentFastRelaxation (ParentInputs RelaxedAt)

/-! ## 1. The stopped record -/

section StoppedRecord

variable {W X : Type*}

/-- The record of the ticks `0, …, depth - 1` of the position process `Yp` along the word `q`. -/
def stoppedRec (Yp : List W → X) (depth : ℕ) (q : List W) : List X :=
  (List.range depth).map (fun j => Yp (q.take j))

theorem stoppedRec_length (Yp : List W → X) (depth : ℕ) (q : List W) :
    (stoppedRec Yp depth q).length = depth := by
  simp [stoppedRec]

theorem stoppedRec_getElem?_of_lt (Yp : List W → X) (depth : ℕ) (q : List W) {j : ℕ}
    (hj : j < depth) : (stoppedRec Yp depth q)[j]? = some (Yp (q.take j)) := by
  simp [stoppedRec, List.getElem?_range, hj]

theorem lt_of_stoppedRec_getElem? (Yp : List W → X) (depth : ℕ) (q : List W) {j : ℕ} {z : X}
    (h : (stoppedRec Yp depth q)[j]? = some z) : j < depth ∧ Yp (q.take j) = z := by
  by_cases hj : j < depth
  · rw [stoppedRec_getElem?_of_lt Yp depth q hj] at h
    exact ⟨hj, Option.some.inj h⟩
  · exfalso
    have hnone : (stoppedRec Yp depth q)[j]? = none :=
      List.getElem?_eq_none (by rw [stoppedRec_length]; omega)
    rw [hnone] at h
    simp at h

/-- The record of the policy on the padded word: the stopped prefix of the longer word. -/
theorem stoppedRec_take (Yp : List W → X) (q : List W) (n depth : ℕ) (hd : depth ≤ n) :
    (List.range depth).map (fun j => Yp (((q.take n).take depth).take j)) =
      stoppedRec Yp depth q := by
  unfold stoppedRec
  apply List.map_congr_left
  intro j hj
  have hj' : j < depth := List.mem_range.mp hj
  have e : ((q.take n).take depth).take j = q.take j := by
    rw [List.take_take, List.take_take]
    congr 1
    omega
  rw [e]

/-- `List.filter` over a mapped `List.range` counts as the `Finset.filter` over `Finset.range`. -/
theorem length_filter_map_range (g : ℕ → X) (P : X → Prop) [DecidablePred P] (n : ℕ) :
    (((List.range n).map g).filter (fun z => decide (P z))).length =
      ((Finset.range n).filter (fun i => P (g i))).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : n ∉ (Finset.range n).filter (fun i => P (g i)) := by simp
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih,
      Finset.range_succ, Finset.filter_insert]
    by_cases hP : P (g n)
    · rw [if_pos hP, Finset.card_insert_of_not_mem hn]
      simp [hP]
    · rw [if_neg hP]
      simp [hP]

end StoppedRecord

/-! ## 2. Closed trace versus open local ball -/

section Relaxation

/-- Translation of a potential sum: a family `A` whose translate lies in the trace within `ρ` of
`x - c` has potential at most that of the trace. -/
theorem sum_shift_le {d : ℕ} (A T : Finset (Cell d)) (c x : Cell d) (ρ : ℝ)
    (hA : ∀ y ∈ A, y - c ∈ T ∧ dist y x ≤ ρ) :
    ∑ y ∈ A, ((1 + dist y x) ^ 2)⁻¹ ≤
      ∑ y ∈ T.filter (fun y => dist y (x - c) ≤ ρ), ((1 + dist y (x - c)) ^ 2)⁻¹ := by
  have hsub : A.image (fun y => y - c) ⊆ T.filter (fun y => dist y (x - c) ≤ ρ) := by
    intro y' hy'
    obtain ⟨y, hyA, hyy⟩ := Finset.mem_image.mp hy'
    have hyy' : y' = y - c := hyy.symm
    rw [hyy', Finset.mem_filter]
    refine ⟨(hA y hyA).1, ?_⟩
    rw [dist_sub_right]
    exact (hA y hyA).2
  have hinj : ∀ a ∈ A, ∀ b ∈ A, a - c = b - c → a = b :=
    fun a _ b _ hab => sub_left_inj.mp hab
  calc ∑ y ∈ A, ((1 + dist y x) ^ 2)⁻¹
      = ∑ y' ∈ A.image (fun y => y - c), ((1 + dist y' (x - c)) ^ 2)⁻¹ := by
        rw [Finset.sum_image hinj]
        apply Finset.sum_congr rfl
        intro y _
        rw [dist_sub_right]
    _ ≤ ∑ y ∈ T.filter (fun y => dist y (x - c) ≤ ρ), ((1 + dist y (x - c)) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- **`RelaxedAt ⟹ Relaxed`.**  The parent test `RelaxedAt` (closed ball of radius `ρ R`, trace
`J.trace`, constant `J.K`) implies the controller test `Relaxed` (open ball of radius `C.rho * C.S.R`,
cells of the record, constant `C.K`) at a tick `j` of the record, once the centre is translated by `c`,
the trace contains the translated record, `C.rho * C.S.R ≤ J.ρ * J.R`, `J.R = C.S.R` and `J.K ≤ C.K`. -/
theorem relaxed_of_relaxedAt {d : ℕ} {I : Type*} (Cc : Conc (Cell d))
    (rec : List (ORRW.ChildRestriction.St (Cell d) I)) (c : Cell d) (J : ParentInputs d) (j : ℕ)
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

/-! ## 3. The match between a `ParentInputs` and the stopped record -/

section Match

/-- **What a `ParentInputs` must say about the stopped record.**  The fine-scale analytic content
(`fineTest`, `logEst`, `hcells`, `hmax`, `hH`, …) is in the structure `J` itself; the fields below only
identify `J` with the record of the policy on `q` and relate the test parameters of `Cc` to `J`.
Nothing here asserts that a window passes or that the cover holds. -/
structure RecordMatch {W I : Type*} {d : ℕ}
    (Yp : List W → ORRW.ChildRestriction.St (Cell d) I) (q : List W) (depth R : ℕ) (c : Cell d)
    (Cc : Conc (Cell d)) (Cex k1 : ℝ) (J : ParentInputs d) : Prop where
  /-- the parent scale and the scales of the fine test -/
  hR : J.R = (R : ℝ)
  hhr : J.hr = hScale (rScale d J.R : ℝ)
  hp : J.p = relaxedFraction (rScale d J.R : ℝ)
  /-- the terminal tick is after the last tick of the record -/
  hT : depth < J.T
  /-- `J.Y` is the position process of the record, centred at `c`, up to the final state -/
  hY : ∀ t, t ≤ depth → J.Y t = (Yp (q.take t)).1 - c
  /-- `J.trace` contains the translated set of cells recorded through each tick of the record -/
  htrace : ∀ j, j < depth →
    (cellsThrough (stoppedRec Yp depth q) j).image (fun y => y - c) ⊆ J.trace j
  /-- relaxation radius and constant -/
  hρ : Cc.rho * Cc.S.R ≤ J.ρ * J.R
  hK : J.K ≤ Cc.K
  /-- lattice counting for the exceptional set of the ordinary windows -/
  hEx : (((((Finset.range (depth + 1)).image J.Y).filter
        (fun y => ∃ x ∈ J.S, dist y x < (J.r : ℝ) ^ d)).card : ℕ) : ℝ) ≤
      Cex * k1 * (((rScale d J.R : ℕ) : ℝ) ^ d + 1) ^ d
  /-- the translated flag net is an admissible list of lattice centres -/
  hlat : (↑(J.S.image (fun x => x + c)) : Set (Cell d)) ⊆ Cc.S.lat
  hcard : J.S.card ≤ Cc.S.k₁
  hρr : (J.r : ℝ) ^ d ≤ Cc.S.ρ

end Match

/-! ## 4. The ordinary branch -/

section Ordinary

/-- **Ordinary windows.**  If the stopped record has a completed failing ordinary window and does not
reach the cap, then for the index `k` equal to the number of earlier visits to `B(c, R)`, `k < ⌈C_v R² log R⌉₊`
and the window `[s, s+h)` with the `k`-th visit time `s` has a cell visited more than `h^{0.6}` times. -/
theorem ordinary_core {d : ℕ} {W I : Type*} (hd : 1 ≤ d) (Cex k1 : ℝ) (hC : 0 ≤ Cex)
    (hk : 0 ≤ k1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ (Yp : List W → ORRW.ChildRestriction.St (Cell d) I) (q : List W)
      (depth R N' : ℕ) (c : Cell d) (Cc : Conc (Cell d)) (Cv : ℝ) (J : ParentInputs d),
      R₀ ≤ (R : ℝ) → depth ≤ N' → Cc.S.u = c → Cc.S.R = (R : ℝ) → Cc.S.h = hScale (R : ℝ) →
      Cc.M = ⌈Cv * (R : ℝ) ^ 2 * Real.log (R : ℝ)⌉₊ → Cc.S.p ≤ relaxedFraction (R : ℝ) →
      RecordMatch Yp q depth R c Cc Cex k1 J →
      (∀ s, s < depth → (Yp (q.take s)).1 ∈ Metric.ball c (R : ℝ) → ∀ j, j ≤ hScale (R : ℝ) →
        (Yp (q.take (s + j))).1 ∈ Metric.ball c (1.01 * (R : ℝ))) →
      ¬ cpConc Cc (stoppedRec Yp depth q) → ordFail Cc (stoppedRec Yp depth q) →
      ∃ k, k < ⌈Cv * (R : ℝ) ^ 2 * Real.log (R : ℝ)⌉₊ ∧
        visitTime (fun p => (Yp p).1 ∈ Metric.ball c (R : ℝ)) N' k q < N' ∧
        visitTime (fun p => (Yp p).1 ∈ Metric.ball c (R : ℝ)) N' k q + hScale (R : ℝ) ≤
          min N' depth ∧
        ∃ u, (hScale (R : ℝ) : ℝ) ^ (0.6 : ℝ) <
          cellVisits (fun j => (Yp (q.take (visitTime
            (fun p => (Yp p).1 ∈ Metric.ball c (R : ℝ)) N' k q + j))).1) u (hScale (R : ℝ)) := by
  obtain ⟨R₀, hR₀, hOW⟩ := ORRW.ParentControllerStep.ordinary_window hd Cex k1 hC hk
  refine ⟨R₀, hR₀, ?_⟩
  intro Yp q depth R N' c Cc Cv J hR0 hdN hu hRC hh hM hpR hm hwin hnc hord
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
  have key := hOW J (by rw [hm.hR]; exact hR0) hm.hhr hm.hp
    (((Finset.range (depth + 1)).image J.Y).filter
      (fun y => ∃ x ∈ J.S, dist y x < (J.r : ℝ) ^ d)) s hEx hm.hEx hV
    (lt_of_le_of_lt hsh2 hm.hT) hB
  -- the relaxed ticks of the parent test are relaxed ticks of the controller test
  have hrel : ∀ i ∈ Finset.Ico s (s + hScale J.R), ORRW.ParentFastRelaxation.RelaxedAt J.trace J.Y J.ρ J.R J.K i →
      ORRW.ControllerWindowPredicates.Relaxed Cc (stoppedRec Yp depth q) i := by
    intro i hi h1
    have hid : i < depth := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hsh2
    exact relaxed_of_relaxedAt Cc (stoppedRec Yp depth q) c J i (Yp (q.take i))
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

/-! ## 5. The fast branch -/

section Fast

/-- **Fast windows.**  The translate `L = S + c` of the flag net of `J` is an admissible list of at most
`k₁` lattice centres whose balls of radius `C.S.ρ` cover the starts of all completed failing fast windows
of the stopped record.  Hence `fastFail` is false. -/
theorem fast_core {d : ℕ} {W I : Type*} (hd : 1 ≤ d)
    (Yp : List W → ORRW.ChildRestriction.St (Cell d) I) (q : List W) (depth R : ℕ) (c : Cell d)
    (Cc : Conc (Cell d)) (Cex k1 : ℝ) (J : ParentInputs d)
    (hu : Cc.S.u = c) (hRC : Cc.S.R = (R : ℝ)) (hh' : Cc.S.h' = hScale (rScale d (R : ℝ) : ℝ))
    (hpR : Cc.S.p ≤ relaxedFraction (R : ℝ)) (hRexp : Real.exp (4 / eta d) ≤ (R : ℝ))
    (hm : RecordMatch Yp q depth R c Cc Cex k1 J) :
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
    have hrelax := ORRW.ParentFastRelaxation.window_parent_relaxed J hnorm
      (lt_of_le_of_lt hsh' hm.hT) hno
    have hcnt : ((((Finset.Ico s (s + J.hr)).filter
          (ORRW.ParentFastRelaxation.RelaxedAt J.trace J.Y J.ρ J.R J.K)).card : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.Ico s (s + J.hr),
          (if ORRW.ControllerWindowPredicates.Relaxed Cc (stoppedRec Yp depth q) i then (1 : ℝ) else 0) := by
      refine le_trans (le_of_eq (Finset.sum_boole _ _).symm) (Finset.sum_le_sum ?_)
      intro i hi
      have hid : i < depth := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hsh'
      by_cases h1 : ORRW.ParentFastRelaxation.RelaxedAt J.trace J.Y J.ρ J.R J.K i
      · have h2 : ORRW.ControllerWindowPredicates.Relaxed Cc (stoppedRec Yp depth q) i :=
          relaxed_of_relaxedAt Cc (stoppedRec Yp depth q) c J i (Yp (q.take i))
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

/-! ## 6. The exact inclusion consumed by `PolicyCover` -/

section Cover

variable {d : ℕ} {I L : Type*}

/-- The policies of `ChildEstimateAt`, as in `PolicyCover`. -/
abbrev CoverPolicy (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) :=
  ChildPolicy (childTest (freshSetup T (Metric.closedBall c (4 * (R : ℝ))))
      (recTest (fun xs => flConc C xs ∧ ¬ cpConc C xs)) (recTest (cpConc C))) (N + 1)
    ((0, i, ∅), [])

/-- **The analytic input.**  Outside the trigger event `Trig`, a failing padded word has a `ParentInputs`
matching its observed record (`RecordMatch`).  The inputs `logEst`, `fineTest`, `hcells`, `hmax`, … are the
fields of `ParentInputs`; they are the analytic estimates that remain. -/
def PolicyInputs (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (Cex k1 : ℝ) (policy : CoverPolicy T i R N c C)
    (Trig : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) : Prop :=
  ∀ w, w ∉ Trig → childPolicyFails policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w) →
    ∃ J : ParentInputs d, RecordMatch (fun p => (policyAt policy p).1) (List.ofFn w)
      (policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)) R c C Cex k1 J

/-- The ordinary windows stay in the parent ball: the visit to `B(c, R)` is followed by `h` steps in
`B(c, 1.01 R)` (the controller cannot intervene). -/
theorem policy_window_inside (T : Table (Cell d) I L)
    (Yp : List (Rows I L) → ORRW.ChildRestriction.St (Cell d) I) (D B : Set (Cell d)) (h : ℕ)
    (step : ∀ p r, (tick T r (Yp p)).1 ∈ D → Yp (p ++ [r]) = tick T r (Yp p))
    (inside : ∀ z : ORRW.ChildRestriction.St (Cell d) I, z.1 ∈ B →
      ∀ q : List (Rows I L), q.length ≤ h → (run T z q).1 ∈ D)
    (q : List (Rows I L)) (s : ℕ) (hs : (Yp (q.take s)).1 ∈ B) (j : ℕ) (hj : j ≤ h) :
    (Yp (q.take (s + j))).1 ∈ D := by
  have hlen : ((q.drop s).take j).length ≤ h := (List.length_take_le _ _).trans hj
  have hag := record_agrees T Yp D B h step inside (q.take s) hs ((q.drop s).take j) hlen
  have hin := inside (Yp (q.take s)) hs ((q.drop s).take j) hlen
  rw [List.take_add, hag]
  exact hin

/-- **The failure event is covered by the trigger event and the failing windows of the actual record.**
For the exact policy `policy`, the padding `padRestrict (N+1) (hScale R + 1)`, the stopping depth `policyDepth`
and the arguments of `windowFail` consumed by `PolicyCover`, outside `Trig` a failing word lies in some
`windowFail k`, `k < ⌈C_v R² log R⌉₊`.  The fast branch is excluded by `fast_core`. -/
theorem failure_subset_cover (hd : 1 ≤ d) (Cex k1 : ℝ) (hC : 0 ≤ Cex) (hk : 0 ≤ k1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
      (C : Conc (Cell d)) (Cv : ℝ) (policy : CoverPolicy T i R N c C)
      (Trig : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)),
      R₀ ≤ (R : ℝ) →
      (∀ z : ORRW.ChildRestriction.St (Cell d) I, z.1 ∈ Metric.ball c (R : ℝ) →
        ∀ q : List (Rows I L), q.length ≤ hScale (R : ℝ) →
          (run T z q).1 ∈ Metric.ball c (1.01 * (R : ℝ))) →
      C.S.u = c → C.S.R = (R : ℝ) → C.S.h = hScale (R : ℝ) →
      C.S.h' = hScale (rScale d (R : ℝ) : ℝ) →
      C.M = ⌈Cv * (R : ℝ) ^ 2 * Real.log (R : ℝ)⌉₊ → C.S.p ≤ relaxedFraction (R : ℝ) →
      Real.exp (4 / eta d) ≤ (R : ℝ) →
      PolicyInputs T i R N c C Cex k1 policy Trig →
      {w | childPolicyFails policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)} ⊆
        Trig ∪ ⋃ k ∈ Finset.range ⌈Cv * (R : ℝ) ^ 2 * Real.log (R : ℝ)⌉₊,
          windowFail (fun p => (policyAt policy p).1) (Metric.ball c (R : ℝ)) (N + 1)
            (hScale (R : ℝ)) k
            (fun w => policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)) := by
  obtain ⟨R₀, hR₀, hordc⟩ := ordinary_core (W := Rows I L) (I := I) hd Cex k1 hC hk
  refine ⟨R₀, hR₀, ?_⟩
  intro T i R N c C Cv policy Trig hR0 inside hu hRC hh hh' hM hpR hRexp hinputs w hw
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
    have step : ∀ (p : List (Rows I L)) (r : Rows I L),
        (tick T r ((fun p => (policyAt policy p).1) p)).1 ∈ Metric.ball c (1.01 * (R : ℝ)) →
          (fun p => (policyAt policy p).1) (p ++ [r]) =
            tick T r ((fun p => (policyAt policy p).1) p) := by
      intro p r hD
      apply policyAt_step (freshSetup T (Metric.closedBall c (4 * (R : ℝ)))) _ _ policy p r
      exact (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall
          (by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ (R : ℝ))]))) hD
    rcases hrec.1 with hord | hfast
    · obtain ⟨k, hk', h2, h3, u, hu'⟩ := hordc (fun p => (policyAt policy p).1) (List.ofFn w)
        (policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)) R (N + 1) c C Cv J hR0
        hdepth hu hRC hh hM hpR hm
        (fun s _ hs j hj => policy_window_inside T (fun p => (policyAt policy p).1)
          (Metric.ball c (1.01 * (R : ℝ))) (Metric.ball c (R : ℝ)) (hScale (R : ℝ)) step inside
          (List.ofFn w) s hs j hj)
        hrec.2 hord
      refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk', ?_⟩
      simp only [windowFail, Set.mem_setOf_eq]
      exact ⟨h2, h3, u, hu'⟩
    · exact absurd hfast (fast_core hd (fun p => (policyAt policy p).1) (List.ofFn w)
        (policyDepth policy (padRestrict (N + 1) (hScale (R : ℝ) + 1) w)) R c C Cex k1 J hu hRC
        hh' hpR hRexp hm)

end Cover

/-! ## 7. `PolicyCover` -/

section Consumer

variable {d : ℕ} {I L : Type*} [MeasurableSpace L]

/-- **`PolicyCover` from the trigger event and `PolicyInputs`.**  The probability hypothesis on `Trig`
(`3 R^{-(Pc+5)}`, the output of `controllerTriggers_with_occupation` with its probability hypotheses)
and `PolicyInputs` stay explicit; the inclusion is proved. -/
theorem policyCover_of_inputs (hd : 1 ≤ d) (Cex k1 : ℝ) (hC : 0 ≤ Cex) (hk : 0 ≤ k1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (i : I) (R N : ℕ)
      (c : Cell d) (C : Conc (Cell d)) (Cv Pc : ℝ),
      R₀ ≤ (R : ℝ) →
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
          PolicyInputs T i R N c C Cex k1 policy Trig) →
      PolicyCover T ν i R N c C Cv Pc := by
  obtain ⟨R₀, hR₀, hsub⟩ := failure_subset_cover (I := I) (L := L) hd Cex k1 hC hk
  refine ⟨R₀, hR₀, ?_⟩
  intro T ν i R N c C Cv Pc hR0 inside hu hRC hh hh' hM hpR hRexp hyp policy
  obtain ⟨Trig, hTrig, hinp⟩ := hyp policy
  exact ⟨Trig, hTrig,
    hsub T i R N c C Cv policy Trig hR0 inside hu hRC hh hh' hM hpR hRexp hinp⟩

end Consumer

#print axioms stoppedRec_take
#print axioms length_filter_map_range
#print axioms relaxed_of_relaxedAt
#print axioms ordinary_core
#print axioms fast_core
#print axioms policy_window_inside
#print axioms failure_subset_cover
#print axioms policyCover_of_inputs
end ORRW.Theorem11.Coupling
