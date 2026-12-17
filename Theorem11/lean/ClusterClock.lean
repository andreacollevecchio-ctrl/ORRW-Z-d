import PolicyLogOccupation

/-! The occupation test is blind to an arbitrarily long continuation outside
its retained region. A first-violation clock cannot fire on such a continuation
if the retained prefix was valid, except at the supplied horizon. -/
open Set
open scoped Classical
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation
variable {d : ℕ} {Ω : Type*}

theorem retainedTicks_eq_of_outside {E : Type*} (Y : ℕ → E) (B : Set E)
    {n e : ℕ} (he : e ≤ n) (outside : ∀ k, e < k → k ≤ n → Y k ∉ B) :
    retainedTicks Y n B = retainedTicks Y e B := by
  ext k
  simp only [retainedTicks, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, hB⟩
    refine ⟨?_, hB⟩
    by_contra hn
    exact outside k (by omega) (by omega) hB
  · rintro ⟨hk,hB⟩
    exact ⟨by omega,hB⟩

theorem occViolated_iff_of_outside (s : OccScale) (centres : Finset (EuclideanSpace ℝ (Fin d)))
    (Y : ℕ → EuclideanSpace ℝ (Fin d)) {e n : ℕ} (he : e ≤ n)
    (outside : ∀ k, e < k → k ≤ n → ‖Y k‖ > s.t * s.R) :
    occViolated s centres Y n ↔ occViolated s centres Y e := by
  have eq := retainedTicks_eq_of_outside Y
    (Metric.closedBall 0 (s.t * s.R) ∩ outsideHoles centres (s.L * (s.r : ℝ))) he
      (fun k hk hn hmem => by
        have hh := hmem.1
        rw [Metric.mem_closedBall, dist_zero_right] at hh
        exact not_lt_of_ge hh (outside k hk hn))
  unfold occViolated
  rw [eq]

theorem lt_violationStop_of_live (s : OccScale) (centres : Finset (EuclideanSpace ℝ (Fin d)))
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (H : Ω → ℕ) (w : Ω) (n : ℕ)
    (hH : n < H w) (live : ∀ k ≤ n, ¬ occViolated s centres (Y w) k) :
    n < violationStop s Y H centres w := by
  by_contra! h
  rcases firstStop_mem (fun t => occViolated s centres (Y w) t) (H w) with hv | hT
  · exact live _ h hv
  · have eq : violationStop s Y H centres w = H w := hT
    omega

theorem shell_continuation_live (s : OccScale) (centres : Finset (EuclideanSpace ℝ (Fin d)))
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (H : Ω → ℕ) (w : Ω) {e n : ℕ} (_he : e ≤ n)
    (hH : n < H w)
    (live : ∀ k ≤ e, ¬ occViolated s centres (Y w) k)
    (outside : ∀ k, e < k → k ≤ n → ‖Y w k‖ > s.t * s.R) :
    n < violationStop s Y H centres w := by
  apply lt_violationStop_of_live s centres Y H w n hH
  intro k hk
  by_cases hke : k ≤ e
  · exact live k hke
  · have hek : e ≤ k := by omega
    rw [occViolated_iff_of_outside s centres (Y w) hek
      (fun j hj hjk => outside j hj (hjk.trans hk))]
    exact live e le_rfl
end ORRW.Theorem11.Coupling
