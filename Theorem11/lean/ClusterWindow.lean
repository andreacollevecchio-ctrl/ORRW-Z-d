import PolicyBadWindowObstruction

/-! Observable obstruction: a heavy cluster throughout a completed window
forces failure at that window's last tick, not its start. -/
open Set
open scoped Classical
namespace ORRW.Theorem11.Coupling
open ORRW.ControllerWindowPredicates ORRW.ChildRestriction
variable {G I : Type*} [NormedAddCommGroup G]

theorem failsAt_of_all_not_relaxed (C : Conc G) (rec : List (St G I))
    (p : ℝ) (s h : ℕ) (hp : 0 < p) (hh : 0 < h)
    (bad : ∀ i, s ≤ i → i < s+h → ¬ Relaxed C rec i) :
    FailsAt C rec p s h := by
  unfold FailsAt
  have zero : (∑ i ∈ Finset.Ico s (s+h), (if Relaxed C rec i then (1:ℝ) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    exact if_neg (bad i hi'.1 hi'.2)
  rw [zero]
  exact mul_pos hp (by exact_mod_cast hh)

theorem failsAt_of_heavy_cluster (C : Conc G) (rec : List (St G I))
    (p : ℝ) (s h : ℕ) (Q : Finset G) (b : ℝ)
    (hp : 0 < p) (hh : 0 < h) (hb : 0 ≤ b) (hball : b < C.rho * C.S.R)
    (heavy : C.K * Real.log C.S.R < (Q.card : ℝ) * ((1+b)^2)⁻¹)
    (cluster : ∀ i, s ≤ i → i < s+h →
      ∃ z, rec[i]? = some z ∧ Q ⊆ cellsThrough rec i ∧ ∀ y ∈ Q, dist y z.1 ≤ b) :
    FailsAt C rec p s h := by
  apply failsAt_of_all_not_relaxed C rec p s h hp hh
  intro i hi hj
  obtain ⟨z,hz,hQ,hd⟩ := cluster i hi hj
  refine not_relaxed_of_cluster C rec i z hz Q hQ b hb hd ?_ heavy
  intro y hy
  exact Metric.mem_ball.mpr ((hd y hy).trans_lt hball)

/-- A completed ordinary window has already failed on the prefix ending at
its last tick. A cap condition, if needed, is separate. -/
theorem ordinary_failure_at_last_tick (C : Conc G) (rec : List (St G I))
    (s : ℕ) (hfit : s+C.S.h ≤ rec.length) (hh : 0 < C.S.h)
    (start : StartIn C rec s) (bad : FailsAt C rec C.S.p s C.S.h) :
    ordFail C (rec.take (s+C.S.h)) := by
  refine ⟨s, by simp [List.length_take, min_eq_left hfit], ?_, ?_⟩
  · exact (startIn_take C rec (by omega : s < s+C.S.h)).mpr start
  · exact (failsAt_take C rec C.S.p (le_refl (s+C.S.h))).mpr bad

/-- Unlike fastFail (a single-list cover test), the selected annulus
requires each fast window starting there to pass. This gives the individual
failing window at its exact observation prefix. -/
theorem fast_failure_at_last_tick (C : Conc G) (rec : List (St G I))
    (s : ℕ) (hfit : s+C.S.h' ≤ rec.length) (hh : 0 < C.S.h')
    (start : StartIn C rec s) (bad : FailsAt C rec C.S.p s C.S.h') :
    FailStart C (rec.take (s+C.S.h')) s := by
  refine ⟨by simp [List.length_take,min_eq_left hfit], ?_, ?_⟩
  · exact (startIn_take C rec (by omega : s < s+C.S.h')).mpr start
  · exact (failsAt_take C rec C.S.p (le_refl (s+C.S.h'))).mpr bad

omit [NormedAddCommGroup G] in
/-- The recorded set of past cells only increases with the tick. -/
theorem cellsThrough_mono_cluster (rec : List (St G I)) {s i : ℕ} (hs : s ≤ i) :
    cellsThrough rec s ⊆ cellsThrough rec i := by
  intro y hy
  unfold cellsThrough at *
  simp only [List.mem_toFinset, List.mem_map] at hy ⊢
  obtain ⟨z,hz,rfl⟩ := hy
  refine ⟨z, ?_, rfl⟩
  have eq : (rec.take (i+1)).take (s+1) = rec.take (s+1) := by
    rw [List.take_take, min_eq_left (by omega : s+1 ≤ i+1)]
  exact List.mem_of_mem_take (eq.symm ▸ hz)

/-- Quantified exclusion of a persistent dense cluster: a full window
that starts near a recorded cluster and cannot move far enough away has
no relaxed tick.  The precise window length and local scale are explicit. -/
theorem failsAt_of_persistent_cluster (C : Conc G) (rec : List (St G I))
    (p : ℝ) (s h : ℕ) (Q : Finset G) (x : G) (b H : ℝ)
    (hp : 0 < p) (hh : 0 < h) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hball : b+H < C.rho * C.S.R)
    (heavy : C.K * Real.log C.S.R < (Q.card : ℝ) * ((1+(b+H))^2)⁻¹)
    (past : Q ⊆ cellsThrough rec s) (near : ∀ y ∈ Q, dist y x ≤ b)
    (stay : ∀ i, s ≤ i → i < s+h → ∃ z, rec[i]? = some z ∧ dist x z.1 ≤ H) :
    FailsAt C rec p s h := by
  refine failsAt_of_heavy_cluster C rec p s h Q (b+H) hp hh (add_nonneg hb hH)
    hball heavy ?_
  intro i hi hj
  obtain ⟨z,hz,hzdist⟩ := stay i hi hj
  refine ⟨z,hz,past.trans (cellsThrough_mono_cluster rec hi), ?_⟩
  intro y hy
  exact (dist_triangle y x z.1).trans (add_le_add (near y hy) hzdist)

end ORRW.Theorem11.Coupling
