import PolicyMarkedReadyWindows

/-!
# A conditional obstruction to the bad-window bound

`policy_offset_on_observed_windows` bounds excessive discrepancy *jointly with good windows*.  The consumer
`PolicyOffsetRetry` needs a bound for excessive discrepancy outright, and a rare bad-window event would suffice. The following implications describe the proposed obstruction:

* `pot_ge_of_cluster`              : a cluster of `n` recorded cells within distance `b` of the walker adds
                                     potential at least `n / (1+b)^2`.
* `not_relaxed_of_cluster`         : if that exceeds `K log R` the tick is not relaxed.
* `bad_mem_of_unrelaxed_window`    : a window of `freshH m` ticks without a marked-ready tick is bad.
* `bad_real_eq_one_of_unrelaxed`   : if on every continuation the first `freshH m` ticks are not
                                     marked-ready and the killing tick is at least `freshH m`, then the bad
                                     event has probability one.
* `policyBad_eq_empty_of_kill_lt`  : the benign case `kill < freshH m` (policy already stopped).
* `bad_bound_fails_of_unrelaxed`   : hence the bound `m^(-100) - m^(-450)` of the task fails for `m ≥ 2`.

The remaining facts used to exhibit an admissible atom with these hypotheses (a live record, a positive
mass prefix, `kill ≥ freshH m` for every continuation) are the geometric construction described in the
README; they are not formalised, so the existence of such an atom is an argued claim, not a Lean theorem.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization ORRW.PolicyRecord ORRW.ChildRestriction
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

universe u v
variable {d : ℕ} {I : Type u} {L : Type v} {F : Type*}
local notation "Row" => Rows I L

section Potential
variable {G : Type*} [NormedAddCommGroup G]

theorem pot_ge_of_cluster (A Q : Finset G) (x : G) (b : ℝ) (hQ : Q ⊆ A)
    (hb : ∀ y ∈ Q, dist y x ≤ b) (_hb0 : 0 ≤ b) :
    (Q.card : ℝ) * ((1 + b) ^ 2)⁻¹ ≤ pot A x := by
  unfold pot
  calc (Q.card : ℝ) * ((1 + b) ^ 2)⁻¹ = ∑ _y ∈ Q, ((1 + b) ^ 2)⁻¹ := by simp
    _ ≤ ∑ y ∈ Q, ((1 + dist y x) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro y hy
        have hd : 0 ≤ dist y x := dist_nonneg
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_left₀ (by linarith only [hd]) (add_le_add_left (hb y hy) 1) 2
    _ ≤ ∑ y ∈ A, ((1 + dist y x) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hQ (fun y _ _ => by positivity)

end Potential

section Relax
variable {G I' : Type*} [NormedAddCommGroup G]

/-- A tick whose recorded trace contains a heavy cluster near the walker is not relaxed. -/
theorem not_relaxed_of_cluster (C : Conc G) (rec : List (St G I')) (j : ℕ) (z : St G I')
    (hz : rec[j]? = some z) (Q : Finset G) (hQ : Q ⊆ cellsThrough rec j) (b : ℝ) (hb0 : 0 ≤ b)
    (hdist : ∀ y ∈ Q, dist y z.1 ≤ b)
    (hball : ∀ y ∈ Q, y ∈ Metric.ball z.1 (C.rho * C.S.R))
    (hheavy : C.K * Real.log C.S.R < (Q.card : ℝ) * ((1 + b) ^ 2)⁻¹) :
    ¬ Relaxed C rec j := by
  rintro ⟨z', hz', hle⟩
  rw [hz] at hz'
  obtain rfl : z = z' := Option.some.inj hz'
  refine absurd hle (not_le.mpr (lt_of_lt_of_le hheavy
    (pot_ge_of_cluster _ Q z.1 b ?_ hdist hb0)))
  intro y hy
  exact Finset.mem_filter.mpr ⟨hQ hy, hball y hy⟩

end Relax

theorem bad_mem_of_unrelaxed_window (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) (w : Fin m → Row) (j : ℕ)
    (hj : j + freshH m ≤ kill w)
    (hnot : ∀ t, j ≤ t → t < j + freshH m → ¬ policyMarkedReady T i R N c C P p w t) :
    w ∈ policyBadWindowEvent T i R N c C P p K kill :=
  ⟨j, hj, fun t h1 h2 hr => hnot t h1 h2 ((policyJointReady_iff T i R N c C P p K w t).mp hr).1⟩

/-- The benign case: if no continuation has a full window before the killing tick (for instance when the
policy has already stopped, `kill ≤ Tstop - σ ≤ 1 < freshH m`), the bad event is empty. -/
theorem policyBad_eq_empty_of_kill_lt (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) (hk : ∀ w, kill w < freshH m) :
    policyBadWindowEvent T i R N c C P p K kill = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨j, hj, _⟩
  have := hk w
  omega

/-- With bounded steps, a first window with no jointly ready tick still has
sub-threshold discrepancy on every word once the horizon is large enough. -/
theorem recordedOffset_le_first_window (J : ℝ) (hJ : 0≤J) :
    ∀ᶠ m : ℕ in atTop, ∀ (T : Table (Cell d) I L),
    (∀ row z, ‖(tick T row z).1-z.1‖ ≤ J) →
    ∀ (s : St (Cell d) I) (w : Fin m → Row) (t : ℕ), t ≤ m → t ≤ freshH m →
      ‖recordedOffset T s (List.ofFn w) t‖ ≤ (m:ℝ)^(0.05:ℝ) := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.015)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_ge_atTop (4*J),eventually_ge_atTop (1:ℕ)] with m large hm
  intro T step s w t fit window
  let X := fun k => recordedOffset T s (List.ofFn w) k
  have bound (k : ℕ) (hk : k≤m) : ‖X k‖ ≤ 2*J*k := by
    induction k with
    | zero => simp [X,recordedOffset,pos,run]
    | succ k ih =>
      have delta := recordedOffset_step T s J step w k (by omega)
      have tri : ‖X (k+1)‖ ≤ ‖X (k+1)-X k‖ + ‖X k‖ := by
        simpa using norm_add_le (X (k+1)-X k) (X k)
      change ‖X (k+1)-X k‖ ≤ 2*J at delta
      push_cast
      linarith only [tri,delta,ih (by omega)]
  have mp : (1:ℝ)≤m := by exact_mod_cast hm
  have x1 : 1≤(m:ℝ)^(0.035:ℝ) := Real.one_le_rpow mp (by norm_num)
  have hceil : (freshH m:ℝ)<(m:ℝ)^(0.035:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have tw : (t:ℝ)≤freshH m := by exact_mod_cast window
  have gain : 4*J ≤ (m:ℝ)^(0.015:ℝ) := large
  calc ‖X t‖ ≤ 2*J*t := bound t fit
       _ ≤ 2*J*(2*(m:ℝ)^(0.035:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
       _ = (4*J)*(m:ℝ)^(0.035:ℝ) := by ring
       _ ≤ (m:ℝ)^(0.015:ℝ)*(m:ℝ)^(0.035:ℝ) := mul_le_mul_of_nonneg_right gain (by positivity)
       _ = (m:ℝ)^(0.05:ℝ) := by rw [← Real.rpow_add (by linarith : 0<(m:ℝ))]; norm_num

section Prob
variable [MeasurableSpace L]

/-- If every continuation has `freshH m` unrelaxed (or capped) ticks at the start and the killing tick
is at least `freshH m`, the bad event has probability one. -/
theorem bad_real_eq_one_of_unrelaxed (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) (μ : Measure (Fin m → Row)) [IsProbabilityMeasure μ]
    (hkill : ∀ w, freshH m ≤ kill w)
    (hnot : ∀ (w : Fin m → Row) t, t < freshH m → ¬ policyMarkedReady T i R N c C P p w t) :
    μ.real (policyBadWindowEvent T i R N c C P p K kill) = 1 := by
  have hall : policyBadWindowEvent T i R N c C P p K kill = Set.univ := by
    ext w
    simp only [Set.mem_univ, iff_true]
    refine bad_mem_of_unrelaxed_window T i R N c C P p K kill w 0 (by simpa using hkill w) ?_
    intro t _ h2
    exact hnot w t (by simpa using h2)
  rw [hall]
  exact measureReal_univ_eq_one

/-- **The task's bad-window bound fails under these hypotheses.** -/
theorem bad_bound_fails_of_unrelaxed (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C) (p : List Row) (K : ℝ)
    {m : ℕ} (kill : (Fin m → Row) → ℕ) (μ : Measure (Fin m → Row)) [IsProbabilityMeasure μ]
    (hkill : ∀ w, freshH m ≤ kill w)
    (hnot : ∀ (w : Fin m → Row) t, t < freshH m → ¬ policyMarkedReady T i R N c C P p w t) (m2 : 2 ≤ m) :
    ¬ μ.real (policyBadWindowEvent T i R N c C P p K kill) ≤
      (m : ℝ) ^ (-100 : ℝ) - (m : ℝ) ^ (-450 : ℝ) := by
  intro h
  rw [bad_real_eq_one_of_unrelaxed T i R N c C P p K kill μ hkill hnot] at h
  have m1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hlt : (m : ℝ) ^ (-100 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg m1 (by norm_num)
  have hnn : 0 ≤ (m : ℝ) ^ (-450 : ℝ) := Real.rpow_nonneg (by linarith) _
  linarith

end Prob

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms pot_ge_of_cluster
#print axioms not_relaxed_of_cluster
#print axioms policyBad_eq_empty_of_kill_lt
#print axioms bad_mem_of_unrelaxed_window
#print axioms bad_real_eq_one_of_unrelaxed
#print axioms bad_bound_fails_of_unrelaxed
end ORRW.Theorem11.Coupling
