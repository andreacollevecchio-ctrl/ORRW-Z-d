import GreenHorizonWhitening

/-!
# `CapClause3` for the actual ORRW: the conditional radial-record return bound

See the accompanying compiler and axiom logs.

Build after `lean/GreenHorizonWhitening.lean`.

At a live `capExitTick` `e` with positive-mass observed-history atom `E`, the file proves that the
conditional probability of a later visit to the whitened `2k`-ball strictly before the killing clock
is at most `1/2`, from one explicit transition estimate (`ReturnCrossingBound`).

Construction (all in `capReturn_generic`):
* `ρ := ‖Z_e‖ ≥ 4k` is constant on the atom `E`.  The clipped process `clippedRadius` equals `ρ+1`
  before the exit tick (and everywhere off `E`) and `‖Z_t‖` from the exit tick on `E`.  It is
  observed (depends only on rows `< t`) and has steps `≤ D := 2J+1`.
* The dyadic record of the clipped process with base radius `s = 2k` and initial label `1`
  (`labelRadius (2k) 1 = 4k`) starts at the first tick `≥ e` with `‖Z‖ ≤ 4k`; an overshoot of `4k`
  at the exit is therefore absorbed by the clipped constant and the record start.
* `radialRecordHitBound` on `cond μ E` with `R = 8k` gives `8 (2k/(8k))² = 1/2`.
* Its annulus hypothesis is derived from `ReturnCrossingBound` (any stopping time, positive-mass
  history atom, window `|‖Z_c‖ - r| ≤ D`), using `capCondOfCond` for the passage from the exit atom
  to a later crossing atom (the later atom lies inside `E` because the record clock is `≥ e`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum

section Generic

/-- The inward event of the process `f` after the clock `c0`, in the exact shape used by
`radialRecordHitBound`, `AnnulusBody` and `recorded_annulus_crossing`. -/
def inwardAfter (f : ℕ → ℝ) (kill c0 n : ℕ) (r : ℝ) : Prop :=
  inwardAtTicks (fun t => f (c0 + ⌊t⌋₊)/r) (kill - c0) n (1/2) 2

/-- **The transition estimate left as an input.**  For every bounded stopping rule `c` (the record
clock), every point `w` with `c w < kill w`, every label `l+1` whose radius `r = s·2^(l+1)` is within
`D` of the whitened radius at the clock, and the positive-mass history atom `F` of `c` at `w`:
the conditional probability of an inward crossing of the annulus `(r/2, 2r)` within `n` ticks after
the clock, before killing, is at most `1/5 + C r^(-0.01)`. -/
def ReturnCrossingBound {A : Type*} [MeasurableSpace A] {M : ℕ} (μ : Measure (Fin M → A))
    (Z : (Fin M → A) → ℕ → ℝ) (kill : (Fin M → A) → ℕ) (n : ℕ) (s D C : ℝ) : Prop :=
  ∀ c : (Fin M → A) → ℕ, ProposalStoppingRule c → (∀ v, c v ≤ n+1) →
    ∀ w : Fin M → A, c w < kill w → ∀ l : ℕ,
      |Z w (c w) - labelRadius s (l+1)| ≤ D →
      μ (stoppedProposalHistory c ⁻¹' {stoppedProposalHistory c w}) ≠ 0 →
      (ProbabilityTheory.cond μ (stoppedProposalHistory c ⁻¹' {stoppedProposalHistory c w}))
        {v | inwardAfter (Z v) (kill v) (c w) n (labelRadius s (l+1))} ≤
          ENNReal.ofReal (1/5 + C*(labelRadius s (l+1))^(-0.01:ℝ))

theorem inwardAfter_congr (f g : ℕ → ℝ) (kill c0 n : ℕ) (r : ℝ)
    (h : ∀ t, c0 ≤ t → f t = g t) :
    inwardAfter f kill c0 n r ↔ inwardAfter g kill c0 n r := by
  unfold inwardAfter
  have e : (fun t : ℝ => f (c0 + ⌊t⌋₊)/r) = fun t : ℝ => g (c0 + ⌊t⌋₊)/r :=
    funext fun t => by rw [h _ (Nat.le_add_right _ _)]
  rw [e]

/-- Clock monotonicity of a dyadic record. -/
theorem radialRecord_clock_mono (X : ℕ → ℝ) (s : ℝ) (kill k j : ℕ) :
    (radialRecord X s kill k 0).1 ≤ (radialRecord X s kill k j).1 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have valid := radialRecord_valid X s kill k j
    obtain ⟨mono, _⟩ := radialRecordStep_spec X s kill (radialRecord X s kill k j) valid.1 valid.2.2
    exact ih.trans mono

/-- The process held at `ρ+1` before the exit tick `e0` and off the exit atom `E`, and equal to `Z`
from `e0` on `E`. -/
noncomputable def clippedRadius {A : Type*} {M : ℕ} (Z : (Fin M → A) → ℕ → ℝ)
    (E : Set (Fin M → A)) (e0 : ℕ) (ρ : ℝ) (w : Fin M → A) (t : ℕ) : ℝ :=
  if w ∈ E ∧ e0 ≤ t then Z w t else ρ+1

theorem clippedRadius_of_mem {A : Type*} {M : ℕ} (Z : (Fin M → A) → ℕ → ℝ)
    (E : Set (Fin M → A)) (e0 : ℕ) (ρ : ℝ) (w : Fin M → A) (t : ℕ) (h : w ∈ E) (ht : e0 ≤ t) :
    clippedRadius Z E e0 ρ w t = Z w t := by
  unfold clippedRadius
  rw [if_pos (And.intro h ht)]

theorem clippedRadius_of_lt {A : Type*} {M : ℕ} (Z : (Fin M → A) → ℕ → ℝ)
    (E : Set (Fin M → A)) (e0 : ℕ) (ρ : ℝ) (w : Fin M → A) (t : ℕ) (ht : t < e0) :
    clippedRadius Z E e0 ρ w t = ρ+1 := by
  unfold clippedRadius
  have h : ¬ (w ∈ E ∧ e0 ≤ t) := fun h => absurd h.2 (not_le.mpr ht)
  rw [if_neg h]

theorem clippedRadius_of_not_mem {A : Type*} {M : ℕ} (Z : (Fin M → A) → ℕ → ℝ)
    (E : Set (Fin M → A)) (e0 : ℕ) (ρ : ℝ) (w : Fin M → A) (t : ℕ) (hw : w ∉ E) :
    clippedRadius Z E e0 ρ w t = ρ+1 := by
  unfold clippedRadius
  have h : ¬ (w ∈ E ∧ e0 ≤ t) := fun h => hw h.1
  rw [if_neg h]

theorem clippedRadius_observed {A : Type*} {M : ℕ} (Z : (Fin M → A) → ℕ → ℝ)
    (E : Set (Fin M → A)) (e0 : ℕ) (ρ : ℝ)
    (Zobs : ∀ t w v, (∀ j : Fin M, j.val < t → w j = v j) → Z w t = Z v t)
    (Eobs : ∀ w v, (∀ j : Fin M, j.val < e0 → w j = v j) → (w ∈ E ↔ v ∈ E)) :
    ∀ t w v, (∀ j : Fin M, j.val < t → w j = v j) →
      clippedRadius Z E e0 ρ w t = clippedRadius Z E e0 ρ v t := by
  intro t w v past
  by_cases ht : e0 ≤ t
  · have hiff : w ∈ E ↔ v ∈ E := Eobs w v (fun j hj => past j (lt_of_lt_of_le hj ht))
    by_cases hw : w ∈ E
    · rw [clippedRadius_of_mem Z E e0 ρ w t hw ht, clippedRadius_of_mem Z E e0 ρ v t (hiff.mp hw) ht]
      exact Zobs t w v past
    · have hv : v ∉ E := fun h => hw (hiff.mpr h)
      rw [clippedRadius_of_not_mem Z E e0 ρ w t hw, clippedRadius_of_not_mem Z E e0 ρ v t hv]
  · have hlt : t < e0 := not_le.mp ht
    rw [clippedRadius_of_lt Z E e0 ρ w t hlt, clippedRadius_of_lt Z E e0 ρ v t hlt]

set_option maxHeartbeats 1600000 in
/-- **The conditional radial-record return bound, abstractly.**  `E` is an event decided by the
rows `< e0` (an observed-history atom at the exit tick `e0`), `Z` is an observed radius process
with steps `≤ D`, `Z = ρ ≥ 4k` at time `e0` on `E`.  The probability, conditional on `E`, of a visit
of `Z` to `[0, 2k]` strictly after `e0` and strictly before `kill` is at most `1/2`. -/
theorem capReturn_generic {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {M : ℕ} (μ : Measure (Fin M → A)) [IsProbabilityMeasure μ]
    (Z : (Fin M → A) → ℕ → ℝ) (kill : (Fin M → A) → ℕ) (n : ℕ)
    (fit : n+1 ≤ M) (bound : ∀ w, kill w ≤ n+1) (stop : ProposalStoppingRule kill)
    (Zobs : ∀ t w v, (∀ j : Fin M, j.val < t → w j = v j) → Z w t = Z v t)
    (E : Set (Fin M → A)) (e0 : ℕ) (ρ : ℝ)
    (Eobs : ∀ w v, (∀ j : Fin M, j.val < e0 → w j = v j) → (w ∈ E ↔ v ∈ E))
    (hE : μ E ≠ 0) (e0pos : 0 < e0) (atE : ∀ w ∈ E, Z w e0 = ρ)
    (k : ℕ) (hk : 0 < (k:ℝ)) (hρ : 4*(k:ℝ) ≤ ρ)
    (D C K : ℝ) (hD : D < 2*(k:ℝ)) (D1 : 1 ≤ D) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (small : K*(2*(k:ℝ))^(-0.01:ℝ) ≤ 1/2)
    (credit : (15/4)*C ≤ K*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (step : ∀ w t, |Z w (t+1) - Z w t| ≤ D)
    (cross : ReturnCrossingBound μ Z kill n (2*(k:ℝ)) D C) :
    (ProbabilityTheory.cond μ E) {v | ∃ t, e0 < t ∧ t < kill v ∧ Z v t ≤ 2*(k:ℝ)} ≤
      ENNReal.ofReal (1/2) := by
  classical
  have mE : MeasurableSet E := (Set.to_countable E).measurableSet
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
    ProbabilityTheory.cond_isProbabilityMeasure hE
  have hs : 0 < 2*(k:ℝ) := by linarith
  have lab1 : labelRadius (2*(k:ℝ)) 1 = 4*(k:ℝ) := by unfold labelRadius; ring
  have Xobs := clippedRadius_observed Z E e0 ρ Zobs Eobs
  have Xnear : ∀ w, labelRadius (2*(k:ℝ)) 1 ≤ clippedRadius Z E e0 ρ w 0 := by
    intro w
    rw [lab1, clippedRadius_of_lt Z E e0 ρ w 0 e0pos]
    linarith
  have Xstep : ∀ w t, |clippedRadius Z E e0 ρ w (t+1) - clippedRadius Z E e0 ρ w t| ≤ D := by
    intro w t
    by_cases hw : w ∈ E
    · by_cases h1 : e0 ≤ t
      · rw [clippedRadius_of_mem Z E e0 ρ w t hw h1,
          clippedRadius_of_mem Z E e0 ρ w (t+1) hw (h1.trans (Nat.le_succ t))]
        exact step w t
      · have h1' : t < e0 := not_le.mp h1
        rw [clippedRadius_of_lt Z E e0 ρ w t h1']
        by_cases h2 : e0 ≤ t+1
        · have te : t+1 = e0 := by omega
          rw [clippedRadius_of_mem Z E e0 ρ w (t+1) hw h2, te, atE w hw,
            show ρ - (ρ+1) = -1 by ring, abs_neg, abs_one]
          exact D1
        · rw [clippedRadius_of_lt Z E e0 ρ w (t+1) (not_le.mp h2), sub_self, abs_zero]
          linarith
    · rw [clippedRadius_of_not_mem Z E e0 ρ w (t+1) hw,
        clippedRadius_of_not_mem Z E e0 ρ w t hw, sub_self, abs_zero]
      linarith
  have cBound : ∀ j v, (radialRecord (clippedRadius Z E e0 ρ v) (2*(k:ℝ)) (kill v) 1 j).1 ≤ n+1 :=
    fun j v => (radialRecord_valid (clippedRadius Z E e0 ρ v) (2*(k:ℝ)) (kill v) 1 j).1.trans
      (bound v)
  have cStop : ∀ j, ProposalStoppingRule
      (fun v => (radialRecord (clippedRadius Z E e0 ρ v) (2*(k:ℝ)) (kill v) 1 j).1) :=
    fun j w v same => congrArg Prod.fst
      (radialRecord_observed (clippedRadius Z E e0 ρ) Xobs kill stop (2*(k:ℝ)) 1 j w v same)
  have annulus : ∀ j < n+1, ∀ w l,
      (radialRecord (clippedRadius Z E e0 ρ w) (2*(k:ℝ)) (kill w) 1 j).2 = some (l+1) →
      let clock := fun v => (radialRecord (clippedRadius Z E e0 ρ v) (2*(k:ℝ)) (kill v) 1 j).1
      let F := stoppedProposalHistory clock ⁻¹' {stoppedProposalHistory clock w}
      (ProbabilityTheory.cond μ E) F ≠ 0 →
      (ProbabilityTheory.cond (ProbabilityTheory.cond μ E) F)
        {v | inwardAtTicks (fun t => clippedRadius Z E e0 ρ v (clock w + ⌊t⌋₊)/
              labelRadius (2*(k:ℝ)) (l+1)) (kill v - clock w) n (1/2) 2} ≤
        ENNReal.ofReal (1/5 + C*(labelRadius (2*(k:ℝ)) (l+1))^(-0.01:ℝ)) := by
    intro j _ w l lab clock F hpos
    have mF : MeasurableSet F := (Set.to_countable F).measurableSet
    have hEF : μ (E ∩ F) ≠ 0 := by
      intro h
      apply hpos
      rw [ProbabilityTheory.cond_apply mE, h, mul_zero]
    have hFne : μ F ≠ 0 := fun h => hEF (measure_mono_null Set.inter_subset_right h)
    obtain ⟨w', hw'E, hw'F⟩ : (E ∩ F).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro h
      exact hEF (by rw [h, measure_empty])
    have hclockM : clock w ≤ M :=
      (radialRecord_valid (clippedRadius Z E e0 ρ w) (2*(k:ℝ)) (kill w) 1 j).1.trans
        ((bound w).trans fit)
    have atom : F = proposalPrefix (clock w) hclockM ⁻¹' {proposalPrefix (clock w) hclockM w} :=
      stoppedHistoryAtom clock (cStop j) w hclockM
    have agree : ∀ v ∈ F, ∀ q : Fin M, q.val < clock w → v q = w q := by
      intro v hv q hq
      rw [atom] at hv
      have h : proposalPrefix (clock w) hclockM v = proposalPrefix (clock w) hclockM w := hv
      exact congrFun h ⟨q.val, hq⟩
    have rec' : radialRecord (clippedRadius Z E e0 ρ w') (2*(k:ℝ)) (kill w') 1 j =
        radialRecord (clippedRadius Z E e0 ρ w) (2*(k:ℝ)) (kill w) 1 j :=
      radialRecord_observed (clippedRadius Z E e0 ρ) Xobs kill stop (2*(k:ℝ)) 1 j w w'
        (fun q hq => (agree w' hw'F q hq).symm)
    have cw' : clock w' = clock w := congrArg Prod.fst rec'
    have lab' : (radialRecord (clippedRadius Z E e0 ρ w') (2*(k:ℝ)) (kill w') 1 j).2 =
        some (l+1) := by rw [rec']; exact lab
    have alive' : clock w' < kill w' :=
      (radialRecord_valid (clippedRadius Z E e0 ρ w') (2*(k:ℝ)) (kill w') 1 j).2.2 l lab'
    have e0le : e0 ≤ clock w' := by
      have mono := radialRecord_clock_mono (clippedRadius Z E e0 ρ w') (2*(k:ℝ)) (kill w') 1 j
      have z0 : (radialRecord (clippedRadius Z E e0 ρ w') (2*(k:ℝ)) (kill w') 1 0).1 =
          firstRecordTick (fun u => clippedRadius Z E e0 ρ w' u ≤ labelRadius (2*(k:ℝ)) 1)
            (kill w') := rfl
      have spec := firstRecordTick_spec
        (fun u => clippedRadius Z E e0 ρ w' u ≤ labelRadius (2*(k:ℝ)) 1) (kill w')
      by_contra hlt
      have hlt' : clock w' < e0 := not_le.mp hlt
      have t0lt : firstRecordTick
          (fun u => clippedRadius Z E e0 ρ w' u ≤ labelRadius (2*(k:ℝ)) 1) (kill w') < e0 := by
        rw [← z0]; exact lt_of_le_of_lt mono hlt'
      have t0kill : firstRecordTick
          (fun u => clippedRadius Z E e0 ρ w' u ≤ labelRadius (2*(k:ℝ)) 1) (kill w') <
            kill w' := by
        rw [← z0]; exact lt_of_le_of_lt mono alive'
      have hit : clippedRadius Z E e0 ρ w' (firstRecordTick
          (fun u => clippedRadius Z E e0 ρ w' u ≤ labelRadius (2*(k:ℝ)) 1) (kill w')) ≤
          labelRadius (2*(k:ℝ)) 1 := spec.2.2 t0kill
      rw [clippedRadius_of_lt Z E e0 ρ w' _ t0lt, lab1] at hit
      linarith
    have e0le' : e0 ≤ clock w := by rw [← cw']; exact e0le
    have win : |Z w' (clock w') - labelRadius (2*(k:ℝ)) (l+1)| ≤ D := by
      have ov : |clippedRadius Z E e0 ρ w' (clock w') - labelRadius (2*(k:ℝ)) (l+1)| ≤ D :=
        radialRecord_overshoot (clippedRadius Z E e0 ρ w') (2*(k:ℝ)) D (kill w') 1 hs hD
          (by linarith) (Xnear w') (Xstep w') j (l+1) lab' alive'
      rwa [clippedRadius_of_mem Z E e0 ρ w' (clock w') hw'E e0le] at ov
    have hF' : stoppedProposalHistory clock ⁻¹' {stoppedProposalHistory clock w'} = F := by
      ext v
      constructor
      · intro hv
        have h1 : stoppedProposalHistory clock v = stoppedProposalHistory clock w' := hv
        have h2 : stoppedProposalHistory clock w' = stoppedProposalHistory clock w := hw'F
        exact h1.trans h2
      · intro hv
        have h1 : stoppedProposalHistory clock v = stoppedProposalHistory clock w := hv
        have h2 : stoppedProposalHistory clock w' = stoppedProposalHistory clock w := hw'F
        exact h1.trans h2.symm
    have hF'ne : μ (stoppedProposalHistory clock ⁻¹' {stoppedProposalHistory clock w'}) ≠ 0 := by
      rw [hF']; exact hFne
    have key := cross clock (cStop j) (fun v => cBound j v) w' alive' l win hF'ne
    rw [hF', cw'] at key
    have sub : F ⊆ E := by
      intro v hv
      have hvw : ∀ q : Fin M, q.val < clock w → v q = w' q :=
        fun q hq => (agree v hv q hq).trans (agree w' hw'F q hq).symm
      exact (Eobs w' v (fun q hq => (hvw q (lt_of_lt_of_le hq e0le')).symm)).mp hw'E
    rw [capCondOfCond μ E F mE mF sub hE]
    have incl : F ∩ {v | inwardAfter (clippedRadius Z E e0 ρ v) (kill v) (clock w) n
        (labelRadius (2*(k:ℝ)) (l+1))} ⊆
        F ∩ {v | inwardAfter (Z v) (kill v) (clock w) n (labelRadius (2*(k:ℝ)) (l+1))} := by
      rintro v ⟨hvF, hv⟩
      refine ⟨hvF, ?_⟩
      exact (inwardAfter_congr (clippedRadius Z E e0 ρ v) (Z v) (kill v) (clock w) n
        (labelRadius (2*(k:ℝ)) (l+1))
        (fun t ht => clippedRadius_of_mem Z E e0 ρ v t (sub hvF) (e0le'.trans ht))).mp hv
    calc (ProbabilityTheory.cond μ F) {v | inwardAfter (clippedRadius Z E e0 ρ v) (kill v)
          (clock w) n (labelRadius (2*(k:ℝ)) (l+1))}
        = (μ F)⁻¹ * μ (F ∩ {v | inwardAfter (clippedRadius Z E e0 ρ v) (kill v) (clock w) n
          (labelRadius (2*(k:ℝ)) (l+1))}) := ProbabilityTheory.cond_apply mF _ _
      _ ≤ (μ F)⁻¹ * μ (F ∩ {v | inwardAfter (Z v) (kill v) (clock w) n
          (labelRadius (2*(k:ℝ)) (l+1))}) := mul_le_mul_left' (measure_mono incl) _
      _ = (ProbabilityTheory.cond μ F) {v | inwardAfter (Z v) (kill v) (clock w) n
          (labelRadius (2*(k:ℝ)) (l+1))} := (ProbabilityTheory.cond_apply mF _ _).symm
      _ ≤ _ := key
  have hit := radialRecordHitBound (ProbabilityTheory.cond μ E) (clippedRadius Z E e0 ρ) kill n
    fit bound stop Xobs (2*(k:ℝ)) D C K (8*(k:ℝ)) 1 hs hD (by linarith) hC hK small credit Xnear
    (by linarith) (by rw [lab1]; linarith) Xstep annulus
  have h8 : (8*(k:ℝ)) ≠ 0 := (by linarith : (0:ℝ) < 8*(k:ℝ)).ne'
  have q : (2*(k:ℝ))/(8*(k:ℝ)) = 1/4 := by rw [div_eq_iff h8]; ring
  have frac : 8*((2*(k:ℝ))/(8*(k:ℝ)))^2 = 1/2 := by rw [q]; norm_num
  have hY : (ProbabilityTheory.cond μ E)
      {w | ∃ t, t < kill w ∧ clippedRadius Z E e0 ρ w t ≤ 2*(k:ℝ)} ≤ ENNReal.ofReal (1/2) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num)).mpr (hit.trans_eq frac)
  have incl : E ∩ {v | ∃ t, e0 < t ∧ t < kill v ∧ Z v t ≤ 2*(k:ℝ)} ⊆
      E ∩ {w | ∃ t, t < kill w ∧ clippedRadius Z E e0 ρ w t ≤ 2*(k:ℝ)} := by
    rintro v ⟨hvE, t, ht1, ht2, ht3⟩
    refine ⟨hvE, t, ht2, ?_⟩
    rw [clippedRadius_of_mem Z E e0 ρ v t hvE ht1.le]
    exact ht3
  calc (ProbabilityTheory.cond μ E) {v | ∃ t, e0 < t ∧ t < kill v ∧ Z v t ≤ 2*(k:ℝ)}
      = (μ E)⁻¹ * μ (E ∩ {v | ∃ t, e0 < t ∧ t < kill v ∧ Z v t ≤ 2*(k:ℝ)}) :=
        ProbabilityTheory.cond_apply mE _ _
    _ ≤ (μ E)⁻¹ * μ (E ∩ {w | ∃ t, t < kill w ∧ clippedRadius Z E e0 ρ w t ≤ 2*(k:ℝ)}) :=
        mul_le_mul_left' (measure_mono incl) _
    _ = (ProbabilityTheory.cond μ E)
        {w | ∃ t, t < kill w ∧ clippedRadius Z E e0 ρ w t ≤ 2*(k:ℝ)} :=
        (ProbabilityTheory.cond_apply mE _ _).symm
    _ ≤ _ := hY

#print axioms inwardAfter_congr
#print axioms radialRecord_clock_mono
#print axioms clippedRadius_observed
#print axioms capReturn_generic

end Generic

section Concrete
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
  [MeasurableSingletonClass L]

/-- The transition estimate for the actual walk, at one call site.  Radius process
`‖toEuclideanLin W (pos T i w t - x)‖`, base radius `2k` (labels `labelRadius (2k) (l+1)`),
killing clock `proposalSigma T i x n active (greenCap A) failure` (so the active set is `active`),
conditioning event the observed-history atom of an arbitrary bounded stopping rule `c`
(the record clock), window `D`, constant `C`. -/
def CapReturnCrossing (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (A : ℝ) (failure : ℕ → List (Rows I L) → Prop)
    (n k : ℕ) (i : I) (x : Cell d) (M : ℕ) (active : Finset ℕ) (D C : ℝ) : Prop :=
  ReturnCrossingBound (words (tickLaw I L a ha) M)
    (fun (w : Fin M → Rows I L) t => ‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) t - x)‖)
    (fun w : Fin M → Rows I L => proposalSigma T i x n active (greenCap A) failure w)
    n (2*(k:ℝ)) D C

set_option maxHeartbeats 1600000 in
/-- **`CapClause3` for the actual ORRW**, from the transition estimate `CapReturnCrossing`
(window `D = 2J+1`).  Everything else is proved: `‖Z_e‖ ≥ 4k` from the live exit, the clipped
dyadic record after `e` with base radius `2k` and initial label `1`, the overshoot, the
`1/2 = 8 (2k/8k)²` conclusion, and the passage from the exit atom to later crossing atoms. -/
theorem capClause3_of_return_crossing (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    (W : Matrix (Fin d) (Fin d) ℝ) (up : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖)
    (A : ℝ) (failure : ℕ → List (Rows I L) → Prop) (n k : ℕ) (i : I) (x : Cell d) (M : ℕ)
    (active : Finset ℕ) (J C K : ℝ) (J0 : 0 ≤ J)
    (edge : ∀ i l u b, T i l = some (u,b) → ‖u‖ ≤ J)
    (hk : 0 < k) (hJ : 2*J+1 < 2*(k:ℝ)) (fit : n+1 ≤ M) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (small : K*(2*(k:ℝ))^(-0.01:ℝ) ≤ 1/2)
    (credit : (15/4)*C ≤ K*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (cross : CapReturnCrossing T a ha W A failure n k i x M active (2*J+1) C) :
    CapClause3 T a ha W A failure n k i x M active := by
  classical
  unfold CapClause3
  intro _ kill _ Z gap _ j _ w _ b _ _ _ e _ u E elive hμE
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have baseStop : ProposalStoppingRule kill :=
    proposalSigma_stop T i x n active (greenCap A) failure M
  have observed : ∀ t (w v : Fin M → Rows I L), (∀ q : Fin M, q.val < t → w q = v q) →
      ‖Z w t‖ = ‖Z v t‖ := fun t w v past => proposalRadiusObserved T i W x t w v past
  have bound : ∀ v, kill v ≤ n+1 := fun v => (firstRecordTick_spec _ _).1
  have child : ProposalStoppingRule e :=
    capExitTick_stop (fun v t => ‖Z v t‖) observed (k:ℝ) b gap kill baseStop
  -- live exit: `b < e u` and `4k ≤ ‖Z_e‖`
  have live := (firstRecordTick_spec (fun t => b < t ∧ 4*(k:ℝ) ≤ ‖Z u t‖)
    (min (kill u) (b+gap+1))).2.2 elive
  have eM : e u ≤ M := by
    have h1 : e u ≤ min (kill u) (b+gap+1) := (firstRecordTick_spec _ _).1
    exact (h1.trans (min_le_left _ _)).trans ((bound u).trans fit)
  have atom : E = proposalPrefix (e u) eM ⁻¹' {proposalPrefix (e u) eM u} :=
    stoppedHistoryAtom e child u eM
  have Eobs : ∀ w v : Fin M → Rows I L, (∀ q : Fin M, q.val < e u → w q = v q) →
      (w ∈ E ↔ v ∈ E) := by
    intro w v same
    have pw : proposalPrefix (e u) eM w = proposalPrefix (e u) eM v := by
      funext q
      exact same (Fin.castLE eM q) q.isLt
    rw [atom]
    change proposalPrefix (e u) eM w = proposalPrefix (e u) eM u ↔
      proposalPrefix (e u) eM v = proposalPrefix (e u) eM u
    rw [pw]
  have atE : ∀ w ∈ E, ‖Z w (e u)‖ = ‖Z u (e u)‖ := by
    intro w hw
    rw [atom] at hw
    have h : proposalPrefix (e u) eM w = proposalPrefix (e u) eM u := hw
    exact observed (e u) w u (fun q hq => congrFun h ⟨q.val, hq⟩)
  have stepZ : ∀ (w : Fin M → Rows I L) t, abs (‖Z w (t+1)‖ - ‖Z w t‖) ≤ 2*J+1 := by
    intro w t
    have h := radialNormStep W x _ _ J up (proposalStepBound T i J J0 edge (List.ofFn w) t)
    exact h.trans (by linarith)
  exact capReturn_generic (words (tickLaw I L a ha) M) (fun v t => ‖Z v t‖) kill n fit bound
    baseStop observed E (e u) ‖Z u (e u)‖ Eobs hμE (lt_of_le_of_lt (Nat.zero_le b) live.1) atE
    k hkR live.2 (2*J+1) C K hJ (by linarith) hC hK small credit stepZ cross

#print axioms capClause3_of_return_crossing

end Concrete

end ORRW.Theorem11.Coupling
