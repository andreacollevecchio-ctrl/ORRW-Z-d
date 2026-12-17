/-
  Task 69.  UNCHECKED: not compiled with Lean 4.19.0 (no built mathlib in this workspace).

  The restricted past potential at a relaxed tick `y`, split as in "Stopped comparisons and the first
  violation" of the manuscript, from the live prefix of the occupation test.

  * `potentialAt_union_le_add`, `potentialAt_le_card_div_of_far`, `potentialAt_le_smoothed`:
        pot(A ∪ B) ≤ pot A + pot B;  pot A ≤ |A| / b² if all of A is at distance ≥ b;
        pot A ≤ (1 + c²/b²) · Σ_j 1/(c² + |Y_j - z|²)  if A ⊆ {Y_j : j ∈ ticks}, distance ≥ b from z.
  * `restricted_far_potential_of_live`: for `¬ occViolated`, a pole `‖z‖ ≤ (t - ξ/2) R`, cells in
        `closedBall 0 (tR) ∩ outsideHoles centres (L r)` that are retained ticks and at distance `≥ b` from
        `z`: potential `≤ (1 + (D r)²/b²) · Clog log R`.  (`b = ρ r` gives the factor `1 + D²/ρ²`.)
  * `restricted_potential_at_r_tick`: the four-part bound at a relaxed tick `y` of an `r`-test with pole
        `z = y`: local part (the relaxed bound), hole rings divided by `(ρ r)²`, `B_{tR} ∖ U_L` by the smoothed
        bound, outside `B_{tR}` at distance `≥ gap`.  The hole count and the outside count are hypotheses.
  * `distinct_mass_le_of_live`: distinct retained cells `≤ Clog R² log R` (middle) + hole count + shell count.
  * `restricted_potential_at_s_tick`: an `s`-test tick: local bound plus total mass over `b²`; no pole is
        used, so it applies when `y` is outside the ball of admissible poles.
  * `cmp_of_offsetRetryWeak_clock`: the stopped comparison from `PolicyOffsetRetryWeak` at a clock
        `violationStop … T₀ …` with an arbitrary `T₀ ≤ N + 2` (the manuscript's interruption clock).
-/
import PolicyOuterAttempt
import PolicyOuterWeakBudget

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators InnerProductSpace

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
open ORRW.ParentWindowLocal (WindowInputs)

/-! ## 1. Potential of finite sets -/

theorem potentialAt_union_le_add {E : Type*} [NormedAddCommGroup E] (A B : Finset E) (x : E) :
    potentialAt (A ∪ B) x ≤ potentialAt A x + potentialAt B x := by
  unfold potentialAt
  have h : ∑ y ∈ A ∪ B, ((1 + ‖y - x‖)⁻¹) ^ 2 + ∑ y ∈ A ∩ B, ((1 + ‖y - x‖)⁻¹) ^ 2 =
      ∑ y ∈ A, ((1 + ‖y - x‖)⁻¹) ^ 2 + ∑ y ∈ B, ((1 + ‖y - x‖)⁻¹) ^ 2 := Finset.sum_union_inter
  have hn : 0 ≤ ∑ y ∈ A ∩ B, ((1 + ‖y - x‖)⁻¹) ^ 2 :=
    Finset.sum_nonneg (fun y _ => by positivity)
  linarith

theorem potentialAt_le_card_div_of_far {E : Type*} [NormedAddCommGroup E] (A : Finset E) (x : E)
    {b : ℝ} (hb : 0 < b) (far : ∀ y ∈ A, b ≤ ‖y - x‖) :
    potentialAt A x ≤ (A.card : ℝ) / b ^ 2 := by
  unfold potentialAt
  have h1 : ∀ y ∈ A, ((1 + ‖y - x‖)⁻¹) ^ 2 ≤ 1 / b ^ 2 := by
    intro y hy
    have h2 : b ≤ 1 + ‖y - x‖ := by linarith [far y hy]
    have h3 : (1 + ‖y - x‖)⁻¹ ≤ b⁻¹ := inv_anti₀ hb h2
    calc ((1 + ‖y - x‖)⁻¹) ^ 2 ≤ (b⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = 1 / b ^ 2 := by rw [inv_pow, one_div]
  calc ∑ y ∈ A, ((1 + ‖y - x‖)⁻¹) ^ 2 ≤ A.card • (1 / b ^ 2) := Finset.sum_le_card_nsmul _ _ _ h1
    _ = (A.card : ℝ) / b ^ 2 := by rw [nsmul_eq_mul]; ring

/-- **Smoothing.**  Cells of `A` that are recorded positions `Y j`, `j ∈ ticks`, at distance `≥ b` from the
pole `z`, have potential at most `1 + c²/b²` times the smoothed occupation with length `c`. -/
theorem potentialAt_le_smoothed {d : ℕ} (A : Finset (Cell d)) (Y : ℕ → Cell d) (ticks : Finset ℕ)
    (c b : ℝ) (z : Cell d) (hc : 0 < c) (hb : 0 < b) (hA : ∀ y ∈ A, y ∈ ticks.image Y)
    (far : ∀ y ∈ A, b ≤ ‖y - z‖) :
    potentialAt A z ≤ (1 + c ^ 2 / b ^ 2) * weightedOccupation Y ticks c z := by
  have kern : ∀ y : Cell d, 0 ≤ occupationKernel c y z := by
    intro y
    unfold occupationKernel
    positivity
  have per : ∀ y ∈ A, ((1 + ‖y - z‖)⁻¹) ^ 2 ≤ (1 + c ^ 2 / b ^ 2) * occupationKernel c y z := by
    intro y hy
    have hu : b ≤ ‖y - z‖ := far y hy
    have hupos : 0 < ‖y - z‖ := lt_of_lt_of_le hb hu
    have e : dist y z = ‖y - z‖ := dist_eq_norm y z
    unfold occupationKernel
    rw [e]
    have step1 : ((1 + ‖y - z‖)⁻¹) ^ 2 ≤ 1 / ‖y - z‖ ^ 2 := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (pow_pos hupos 2) (by nlinarith)
    have h1 : b ^ 2 ≤ ‖y - z‖ ^ 2 := pow_le_pow_left₀ hb.le hu 2
    have h2 : c ^ 2 ≤ c ^ 2 / b ^ 2 * ‖y - z‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb 2)]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
    have step2 : 1 / ‖y - z‖ ^ 2 ≤ (1 + c ^ 2 / b ^ 2) * (1 / (c ^ 2 + ‖y - z‖ ^ 2)) := by
      rw [mul_one_div, div_le_div_iff₀ (pow_pos hupos 2)
        (add_pos_of_pos_of_nonneg (pow_pos hc 2) (sq_nonneg _))]
      nlinarith [h2]
    exact step1.trans step2
  calc potentialAt A z ≤ ∑ y ∈ A, (1 + c ^ 2 / b ^ 2) * occupationKernel c y z := by
        unfold potentialAt
        exact Finset.sum_le_sum per
    _ = (1 + c ^ 2 / b ^ 2) * ∑ y ∈ A, occupationKernel c y z := by rw [Finset.mul_sum]
    _ ≤ (1 + c ^ 2 / b ^ 2) * ∑ y ∈ ticks.image Y, occupationKernel c y z :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => hA y hy) (fun y _ _ => kern y))
          (by positivity)
    _ ≤ (1 + c ^ 2 / b ^ 2) * ∑ j ∈ ticks, occupationKernel c (Y j) z :=
        mul_le_mul_of_nonneg_left (Finset.sum_image_le_of_nonneg (fun y _ => kern y)) (by positivity)
    _ = (1 + c ^ 2 / b ^ 2) * weightedOccupation Y ticks c z := rfl

/-! ## 2. The live prefix -/

/-- **Far retained mass on the live prefix.**  `A` consists of recorded positions through tick `n`
inside `closedBall 0 (tR) ∩ outsideHoles centres (L r)`, at distance `≥ b` from the pole `z`,
`‖z‖ ≤ (t - ξ/2) R`.  The occupation test through tick `n` bounds its potential by
`(1 + (D r)²/b²) Clog log R`. -/
theorem restricted_far_potential_of_live {d : ℕ} (s : OccScale)
    (centres : Finset (Cell d)) (Y : ℕ → Cell d) (n : ℕ)
    (hlive : ¬ occViolated s centres Y n) (hc : 0 < s.D * (s.r : ℝ))
    (z : Cell d) (hz : ‖z‖ ≤ (s.t - s.ξ / 2) * s.R) {b : ℝ} (hb : 0 < b) (A : Finset (Cell d))
    (hA : ∀ y ∈ A, ∃ j ≤ n, Y j = y)
    (hreg : ∀ y ∈ A, y ∈ Metric.closedBall (0 : Cell d) (s.t * s.R) ∩
      outsideHoles centres (s.L * (s.r : ℝ)))
    (far : ∀ y ∈ A, b ≤ ‖y - z‖) :
    potentialAt A z ≤ (1 + (s.D * (s.r : ℝ)) ^ 2 / b ^ 2) * (s.Clog * Real.log s.R) := by
  have hw : weightedOccupation Y (retainedTicks Y n (Metric.closedBall (0 : Cell d) (s.t * s.R) ∩
      outsideHoles centres (s.L * (s.r : ℝ)))) (s.D * (s.r : ℝ)) z ≤ s.Clog * Real.log s.R := by
    unfold occViolated at hlive
    push_neg at hlive
    exact hlive.1 z hz
  have hA' : ∀ y ∈ A, y ∈ (retainedTicks Y n (Metric.closedBall (0 : Cell d) (s.t * s.R) ∩
      outsideHoles centres (s.L * (s.r : ℝ)))).image Y := by
    intro y hy
    obtain ⟨j, hj, hY⟩ := hA y hy
    refine Finset.mem_image.mpr ⟨j, ?_, hY⟩
    unfold retainedTicks
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hj, hY.symm ▸ hreg y hy⟩
  have key := potentialAt_le_smoothed A Y _ (s.D * (s.r : ℝ)) b z hc hb hA' far
  exact key.trans (mul_le_mul_of_nonneg_left hw (by positivity))

/-- **Distinct retained mass on the live prefix.**  Cells of `A` that are positions through tick `n`:
those in the tested region number at most the retained ticks, `≤ Clog R² log R`; the cells in the
hole rings and in the shell outside `closedBall 0 (tR)` are counted by the two hypotheses (the local-mass
bound and the annulus visit count; neither is tested by `occViolated`). -/
theorem distinct_mass_le_of_live {d : ℕ} (s : OccScale)
    (centres : Finset (Cell d)) (Y : ℕ → Cell d) (n : ℕ)
    (hlive : ¬ occViolated s centres Y n) (A : Finset (Cell d))
    (hA : ∀ y ∈ A, ∃ j ≤ n, Y j = y) (Mhole Mshell : ℝ)
    (hhole : ((A.filter (fun u => u ∉ outsideHoles centres (s.L * (s.r : ℝ)))).card : ℝ) ≤ Mhole)
    (hshell : ((A.filter (fun u => u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧
      s.t * s.R < ‖u‖)).card : ℝ) ≤ Mshell) :
    (A.card : ℝ) ≤ s.Clog * (s.R : ℝ) ^ 2 * Real.log s.R + Mhole + Mshell := by
  have hcount := retained_card_of_not_violated s centres Y n hlive
  obtain ⟨mid, hm⟩ : ∃ S : Finset (Cell d), S = A.filter
      (fun u => u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧ ‖u‖ ≤ s.t * s.R) := ⟨_, rfl⟩
  have memM : ∀ u, u ∈ mid ↔ u ∈ A ∧ (u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧ ‖u‖ ≤ s.t * s.R) := by
    intro u
    rw [hm, Finset.mem_filter]
  have hmid : mid ⊆ (retainedTicks Y n (Metric.closedBall (0 : Cell d) (s.t * s.R) ∩
      outsideHoles centres (s.L * (s.r : ℝ)))).image Y := by
    intro y hy
    obtain ⟨hyA, hyH, hyN⟩ := (memM y).mp hy
    obtain ⟨j, hj, hY⟩ := hA y hyA
    refine Finset.mem_image.mpr ⟨j, ?_, hY⟩
    unfold retainedTicks
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le hj, ?_⟩
    rw [hY]
    exact ⟨by rw [mem_closedBall_zero_iff]; exact hyN, hyH⟩
  have hmidcard : (mid.card : ℝ) ≤ s.Clog * (s.R : ℝ) ^ 2 * Real.log s.R := by
    have h1 : mid.card ≤ ((retainedTicks Y n (Metric.closedBall (0 : Cell d) (s.t * s.R) ∩
        outsideHoles centres (s.L * (s.r : ℝ)))).image Y).card := Finset.card_le_card hmid
    have h2 := Finset.card_image_le (s := retainedTicks Y n (Metric.closedBall (0 : Cell d)
      (s.t * s.R) ∩ outsideHoles centres (s.L * (s.r : ℝ)))) (f := Y)
    have h3 : (mid.card : ℝ) ≤ ((retainedTicks Y n (Metric.closedBall (0 : Cell d) (s.t * s.R) ∩
        outsideHoles centres (s.L * (s.r : ℝ)))).card : ℝ) := by exact_mod_cast h1.trans h2
    exact h3.trans hcount
  have cover : A ⊆ (A.filter (fun u => u ∉ outsideHoles centres (s.L * (s.r : ℝ)))) ∪
      ((A.filter (fun u => u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧ s.t * s.R < ‖u‖)) ∪ mid) := by
    intro u hu
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, memM]
    by_cases h1 : u ∈ outsideHoles centres (s.L * (s.r : ℝ))
    · by_cases h2 : s.t * s.R < ‖u‖
      · exact Or.inr (Or.inl ⟨hu, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hu, h1, not_lt.mp h2⟩)
    · exact Or.inl ⟨hu, h1⟩
  have c1 := Finset.card_le_card cover
  have c2 := Finset.card_union_le (A.filter (fun u => u ∉ outsideHoles centres (s.L * (s.r : ℝ))))
    ((A.filter (fun u => u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧ s.t * s.R < ‖u‖)) ∪ mid)
  have c3 := Finset.card_union_le
    (A.filter (fun u => u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧ s.t * s.R < ‖u‖)) mid
  have c4 : (A.card : ℝ) ≤ ((A.filter (fun u => u ∉ outsideHoles centres (s.L * (s.r : ℝ)))).card : ℝ)
      + (((A.filter (fun u => u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧ s.t * s.R < ‖u‖)).card : ℝ)
      + (mid.card : ℝ)) := by
    exact_mod_cast (c1.trans (c2.trans (Nat.add_le_add_left c3 _)))
  linarith [c4, hhole, hshell, hmidcard]

/-! ## 3. The potential at a relaxed tick -/

private theorem potentialAt_cover_four {E : Type*} [NormedAddCommGroup E]
    (A B C D U : Finset E) (y : E) (cover : A ⊆ ((B ∪ C) ∪ D) ∪ U)
    (v₁ v₂ v₃ v₄ : ℝ)
    (hb : potentialAt B y ≤ v₁) (hc : potentialAt C y ≤ v₂)
    (hd : potentialAt D y ≤ v₃) (hu : potentialAt U y ≤ v₄) :
    potentialAt A y ≤ v₁+v₂+v₃+v₄ := by
  exact (potentialAt_mono _ _ y cover).trans ((potentialAt_union_le_add _ _ _).trans
    (add_le_add ((potentialAt_union_le_add _ _ _).trans
      (add_le_add ((potentialAt_union_le_add _ _ _).trans (add_le_add hb hc)) hd)) hu))

/-- **`r`-test, pole `z = y`.**  Let `y` be the current cell, `‖y‖ ≤ (t - ξ/2) R` and
`‖y‖ + gap ≤ t R`.  Let `A` be the distinct retained cells of the comparison region at tick `n` (recorded
positions through tick `n`) and assume the live prefix.  If the cells of `A` within `ρl` of `y` have
potential at most `Kloc` (the relaxed tick), the cells at distance `≥ ρl` in the hole rings number at most
`Mhole` and those outside `closedBall 0 (tR)` at most `Mout`, then
`pot A y ≤ Kloc + Mhole/(ρl)² + (1 + (D r)²/(ρl)²) Clog log R + Mout/gap²`. -/
theorem restricted_potential_at_r_tick {d : ℕ} (s : OccScale)
    (centres : Finset (Cell d)) (Y : ℕ → Cell d) (n : ℕ)
    (hlive : ¬ occViolated s centres Y n) (hc : 0 < s.D * (s.r : ℝ))
    (y : Cell d) (hy : ‖y‖ ≤ (s.t - s.ξ / 2) * s.R) {gap ρl : ℝ} (hρl : 0 < ρl) (hgap : 0 < gap)
    (hygap : ‖y‖ + gap ≤ s.t * s.R) (A : Finset (Cell d)) (hA : ∀ u ∈ A, ∃ j ≤ n, Y j = u)
    (Kloc Mhole Mout : ℝ)
    (hloc : potentialAt (A.filter (fun u => ‖u - y‖ < ρl)) y ≤ Kloc)
    (hhole : ((A.filter (fun u => ρl ≤ ‖u - y‖ ∧
      u ∉ outsideHoles centres (s.L * (s.r : ℝ)))).card : ℝ) ≤ Mhole)
    (hout : ((A.filter (fun u => ρl ≤ ‖u - y‖ ∧ u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧
      s.t * s.R < ‖u‖)).card : ℝ) ≤ Mout) :
    potentialAt A y ≤ Kloc + Mhole / ρl ^ 2 +
      (1 + (s.D * (s.r : ℝ)) ^ 2 / ρl ^ 2) * (s.Clog * Real.log s.R) + Mout / gap ^ 2 := by
  let loc := A.filter (fun u => ‖u - y‖ < ρl)
  let hole := A.filter (fun u => ρl ≤ ‖u - y‖ ∧
    u ∉ outsideHoles centres (s.L * (s.r : ℝ)))
  let mid := A.filter (fun u => ρl ≤ ‖u - y‖ ∧
    u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧ ‖u‖ ≤ s.t * s.R)
  let out := A.filter (fun u => ρl ≤ ‖u - y‖ ∧
    u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧ s.t * s.R < ‖u‖)
  have memL : ∀ u, u ∈ loc ↔ u ∈ A ∧ ‖u - y‖ < ρl := fun u => by exact Finset.mem_filter
  have memH : ∀ u, u ∈ hole ↔ u ∈ A ∧ (ρl ≤ ‖u - y‖ ∧ u ∉ outsideHoles centres (s.L * (s.r : ℝ))) :=
    fun u => by exact Finset.mem_filter
  have memM : ∀ u, u ∈ mid ↔ u ∈ A ∧ (ρl ≤ ‖u - y‖ ∧
      u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧ ‖u‖ ≤ s.t * s.R) :=
    fun u => by exact Finset.mem_filter
  have memO : ∀ u, u ∈ out ↔ u ∈ A ∧ (ρl ≤ ‖u - y‖ ∧
      u ∈ outsideHoles centres (s.L * (s.r : ℝ)) ∧ s.t * s.R < ‖u‖) :=
    fun u => by exact Finset.mem_filter
  have cover : A ⊆ ((loc ∪ hole) ∪ mid) ∪ out := by
    intro u hu
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, memL, memH, memM, memO]
    by_cases h1 : ‖u - y‖ < ρl
    · exact Or.inl (Or.inl (Or.inl ⟨hu, h1⟩))
    · have h1' : ρl ≤ ‖u - y‖ := not_lt.mp h1
      by_cases h2 : u ∈ outsideHoles centres (s.L * (s.r : ℝ))
      · by_cases h3 : s.t * s.R < ‖u‖
        · exact Or.inr ⟨hu, h1', h2, h3⟩
        · exact Or.inl (Or.inr ⟨hu, h1', h2, not_lt.mp h3⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hu, h1', h2⟩))
  have bhole : potentialAt hole y ≤ Mhole / ρl ^ 2 :=
    (potentialAt_le_card_div_of_far hole y hρl (fun u hu => ((memH u).mp hu).2.1)).trans
      (div_le_div_of_nonneg_right hhole (sq_nonneg ρl))
  have bmid : potentialAt mid y ≤ (1 + (s.D * (s.r : ℝ)) ^ 2 / ρl ^ 2) * (s.Clog * Real.log s.R) :=
    restricted_far_potential_of_live s centres Y n hlive hc y hy hρl mid
      (fun u hu => hA u ((memM u).mp hu).1)
      (fun u hu => by
        obtain ⟨_, _, h2, h3⟩ := (memM u).mp hu
        exact ⟨by rw [mem_closedBall_zero_iff]; exact h3, h2⟩)
      (fun u hu => ((memM u).mp hu).2.1)
  have bout : potentialAt out y ≤ Mout / gap ^ 2 := by
    refine (potentialAt_le_card_div_of_far out y hgap (fun u hu => ?_)).trans
      (div_le_div_of_nonneg_right hout (sq_nonneg gap))
    obtain ⟨_, _, _, h3⟩ := (memO u).mp hu
    linarith only [norm_sub_norm_le u y, h3, hygap]
  have bloc : potentialAt loc y ≤ Kloc := hloc
  exact potentialAt_cover_four A loc hole mid out y (by
    intro u hu
    simpa only [Finset.mem_union] using cover hu) _ _ _ _ bloc bhole bmid bout

/-- **`s`-test (ordinary or fast), any position of `y`.**  The relaxed tick gives the local part; the cells
at distance `> b` cost at most the total distinct mass over `b²`.  No pole is used, so this applies when
`y` lies outside `{‖z‖ ≤ (t - ξ/2) R}` (for instance in the shell `E_w ∖ B_{tR}`). -/
theorem restricted_potential_at_s_tick {d : ℕ} (A : Finset (Cell d)) (y : Cell d) {b : ℝ}
    (hb : 0 < b) (Kloc Mtot : ℝ)
    (hloc : potentialAt (A.filter (fun u => ‖u - y‖ ≤ b)) y ≤ Kloc) (hcard : (A.card : ℝ) ≤ Mtot) :
    potentialAt A y ≤ Kloc + Mtot / b ^ 2 :=
  (potential_far_part A y hb).trans
    (add_le_add hloc (div_le_div_of_nonneg_right hcard (sq_nonneg b)))

/-! ## 4. The stopped comparison at an interruption clock -/

/-- `cmp_of_offsetRetryWeak` with the clock `violationStop … T₀ …` for an arbitrary `T₀ ≤ N + 2`
(for instance the first observed interruption of the manuscript, or its minimum with `policyHorizon`). -/
theorem cmp_of_offsetRetryWeak_clock {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L]
    [Nonempty L] [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₂ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
      ∀ (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i R N c C)
        (sc : OccScale) (centres : Finset (EuclideanSpace ℝ (Fin d)))
        (T₀ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ) (_hT₀ : ∀ w, T₀ w ≤ N + 2)
        (Jt : ℝ) (_hJ : ∀ (r : Rows I L) z, dist (tick T r z).1 z.1 ≤ Jt)
        (t ξ : ℝ) (_hρ : (t + ξ) * (R : ℝ) + Jt ≤ 4 * (R : ℝ)) (r : ℕ), m₂ ≤ r ^ 2 →
        Splices T (tickLaw I L a ha) (4 * R ^ 2) →
        (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤
            (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ∧
          (horizonForm T (tickLaw I L a ha) G.root (4 * R ^ 2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
        PolicyOffsetRetryWeak T i R N c C policy (tickLaw I L a ha)
          (violationStop sc (policyPath T i R N c C policy) T₀ centres)
          (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r →
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
          StoppedOccupationComparison
            (words (tickLaw I L a ha) (N + 1 + (hScale (R : ℝ) + 1)))
            (fun s w => policyHist R w s) (policyPath T i R N c C policy)
            (violationStop sc (policyPath T i R N c C policy) T₀ centres)
            (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B := by
  obtain ⟨m₂, h⟩ := policy_stoppedComparison_of_offsetRetryWeak G
  refine ⟨m₂, ?_⟩
  intro a ha weak i R N c C policy sc centres T₀ hT₀ Jt hJ t ξ hρ r hr splice spec retry
  refine h a ha weak i R N c C policy
    (violationStop sc (policyPath T i R N c C policy) T₀ centres)
    (fun v => (violationStop_le sc _ _ centres v).trans (hT₀ v))
    (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r))
    ((t + ξ) * (R : ℝ)) Jt ?_ hJ hρ r hr splice spec retry
  intro y hy
  have h1 := hy.1
  rwa [Metric.mem_closedBall, dist_zero_right] at h1

end ORRW.Theorem11.Coupling
