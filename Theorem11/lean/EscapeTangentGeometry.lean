/-
  Task 74, part A/B (deterministic).  The tangent net on `∂F^{16l}` and boundary crossings of integer steps.

  Integrated against the cumulative sources. See the compiler and axiom logs in the bundle.

  Manuscript (proof of Lemma `flux`): "Choose a maximal set of points on `∂A ∩ B_{1.6R}` at pairwise distance at
  least `l`.  By maximality every possible hit point is within `l` of this set."  At integer observations the
  first observed point of `A = F^{16l}` need not lie on `∂A`; when the last increment is at most `l/4`, a point
  of `∂A` lies on the segment between the previous and the hitting position, within `l/4` of the latter.

  * `infDist_gt_of_not_mem`, `infDist_le_of_mem`: `A = {x | ∃ u ∈ F, dist x u ≤ r}` and the infimal distance.
  * `exists_crossing`: on a segment from a point at infimal distance `> r` to one at `≤ r` there is a point at
    infimal distance exactly `r`, within `‖q − p‖` of the endpoint `q`.
  * `boundaryPiece`, `boundaryPiece_compact`: `{s ∈ closedBall c ρ | infDist s F = r}` is compact.
  * `exists_tangent_net`: a finite `l`-separated set `Z` of points of `boundaryPiece` such that every point of
    `boundaryPiece` is within `5l/4` of `Z`.
  * `nearest_flag`: every `z` at infimal distance `r` has a flag at distance exactly `r`, and all flags are at
    distance at least `r` (all flags, including half-cap flags).
-/
import EscapeUniformity
import BrownianReverseCover

open Set Metric
open scoped Classical

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.PathMaximum ORRW.ControllerTriggers

variable {d : ℕ}

section Distances

variable (F : Finset (Cell d))

theorem infDist_le_of_mem {x : Cell d} {r : ℝ} (h : ∃ u ∈ F, dist x u ≤ r) :
    infDist x (F : Set (Cell d)) ≤ r := by
  obtain ⟨u, hu, hd⟩ := h
  exact (infDist_le_dist_of_mem (Finset.mem_coe.mpr hu)).trans hd

theorem infDist_gt_of_not_mem (hF : F.Nonempty) {x : Cell d} {r : ℝ}
    (h : ∀ u ∈ F, r < dist x u) : r < infDist x (F : Set (Cell d)) := by
  have hcpt : IsCompact (F : Set (Cell d)) := F.finite_toSet.isCompact
  obtain ⟨u, hu, hxu⟩ := hcpt.exists_infDist_eq_dist (Finset.coe_nonempty.mpr hF) x
  rw [hxu]
  exact h u (Finset.mem_coe.mp hu)

/-- **Nearest flag** of a point at infimal distance `r`. -/
theorem nearest_flag (hF : F.Nonempty) {z : Cell d} {r : ℝ}
    (h : infDist z (F : Set (Cell d)) = r) :
    (∃ u ∈ F, dist z u = r) ∧ ∀ u ∈ F, r ≤ dist z u := by
  have hcpt : IsCompact (F : Set (Cell d)) := F.finite_toSet.isCompact
  obtain ⟨u, hu, hzu⟩ := hcpt.exists_infDist_eq_dist (Finset.coe_nonempty.mpr hF) z
  refine ⟨⟨u, Finset.mem_coe.mp hu, by rw [← hzu, h]⟩, fun v hv => ?_⟩
  rw [← h]
  exact infDist_le_dist_of_mem (Finset.mem_coe.mpr hv)

/-- **Boundary crossing on a segment.** -/
theorem exists_crossing {r : ℝ} {p q : Cell d} (hp : r < infDist p (F : Set (Cell d)))
    (hq : infDist q (F : Set (Cell d)) ≤ r) :
    ∃ s : Cell d, infDist s (F : Set (Cell d)) = r ∧ dist s q ≤ dist p q := by
  let g : ℝ → ℝ := fun t => infDist (p + t • (q - p)) (F : Set (Cell d))
  have gc : Continuous g :=
    (continuous_infDist_pt (F : Set (Cell d))).comp (continuous_const.add (continuous_id.smul continuous_const))
  have g0 : g 0 = infDist p (F : Set (Cell d)) := by simp [g]
  have g1 : g 1 = infDist q (F : Set (Cell d)) := by simp [g]
  have mem : r ∈ Icc (g 1) (g 0) := ⟨by rw [g1]; exact hq, by rw [g0]; exact hp.le⟩
  obtain ⟨t, ⟨t0, t1⟩, ht⟩ := intermediate_value_Icc' zero_le_one gc.continuousOn mem
  refine ⟨p + t • (q - p), ht, ?_⟩
  have e : p + t • (q - p) - q = (1 - t) • (p - q) := by
    rw [sub_smul, one_smul, smul_sub, smul_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hn := norm_nonneg (p - q)
  nlinarith [mul_nonneg t0 hn]

end Distances

section Net

variable (F : Finset (Cell d))

/-- The relevant portion of `∂F^{r}`: points of `closedBall c ρ` at infimal distance exactly `r`. -/
def boundaryPiece (c : Cell d) (ρ r : ℝ) : Set (Cell d) :=
  closedBall c ρ ∩ {s | infDist s (F : Set (Cell d)) = r}

theorem boundaryPiece_compact (c : Cell d) (ρ r : ℝ) : IsCompact (boundaryPiece F c ρ r) :=
  (isCompact_closedBall c ρ).inter_right (isClosed_eq (continuous_infDist_pt (F : Set (Cell d))) continuous_const)

/-- **The tangent net.**  A finite `l`-separated subset of the boundary piece that comes within `5l/4` of
every point of it. -/
theorem exists_tangent_net (c : Cell d) (ρ r : ℝ) {ell : ℝ} (hell : 0 < ell) :
    ∃ Z : Finset (Cell d), (↑Z : Set (Cell d)) ⊆ boundaryPiece F c ρ r ∧
      (∀ y ∈ Z, ∀ z ∈ Z, y ≠ z → ell ≤ dist y z) ∧
      ∀ s ∈ boundaryPiece F c ρ r, ∃ z ∈ Z, dist s z < 5 / 4 * ell := by
  obtain ⟨t, hts, tfin, cover⟩ :=
    finite_cover_balls_of_compact (boundaryPiece_compact F c ρ r) (show (0 : ℝ) < ell / 4 by linarith)
  obtain ⟨Z, hZT, sep, near⟩ := exists_separated_net (fun y : Cell d => y) hell tfin.toFinset
  refine ⟨Z, fun z hz => hts ((Set.Finite.mem_toFinset tfin).mp (hZT hz)), ?_, ?_⟩
  · intro y hy z hz ne
    exact sep hy hz ne
  · intro s hs
    obtain ⟨u, hu, hsu⟩ := Set.mem_iUnion₂.mp (cover hs)
    obtain ⟨z, hz, huz⟩ := near u ((Set.Finite.mem_toFinset tfin).mpr hu)
    refine ⟨z, hz, ?_⟩
    have h1 : dist s u < ell / 4 := hsu
    have h2 : dist u z < ell := huz
    linarith [dist_triangle s u z]

end Net

end ORRW.Theorem11.Coupling
