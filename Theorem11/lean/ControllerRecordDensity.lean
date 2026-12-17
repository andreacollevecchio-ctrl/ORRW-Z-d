import ControllerWindowPredicates
import FreshRetryWindows

/-!
# Task 65. Relaxed density of a live controller record on uncovered tiles

Pure record combinatorics, no probability.  For a record `rec` whose failing fast windows are all
covered by a list `L` (that is, `¬ fastFail C rec`), a window of `H ≥ 15 h'` ticks that is tiled by
`H / h'` complete fast windows, each starting in `B(u, R)` and outside the covered starts, has at least
`0.7 H` relaxed ticks.

* `relaxed_sum_eq_rc`                     : the real sum of `FailsAt` is the natural count `rc`.
* `exists_cover_of_not_fastFail`          : `¬ fastFail` gives the admissible cover list `L`.
* `relaxed_density_of_uncovered_tiles`    : the density statement.

No hypothesis is a probability estimate.  The hypothesis `tiles` is the geometric condition that the
tile starts lie in `B(u,R)` and outside the balls of the cover; the application must establish this condition for the chosen cover.
-/

open scoped Classical
namespace ORRW.Theorem11.Coupling
open ORRW.ChildRestriction ORRW.ControllerWindowPredicates

variable {G I : Type*} [NormedAddCommGroup G]

theorem relaxed_sum_eq_rc (C : Conc G) (rec : List (St G I)) (a h : ℕ) :
    (∑ i ∈ Finset.Ico a (a + h), (if Relaxed C rec i then (1 : ℝ) else 0)) =
      (rc (fun t => Relaxed C rec t) a h : ℝ) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp [rc]

theorem exists_cover_of_not_fastFail (C : Conc G) (rec : List (St G I)) (h : ¬ fastFail C rec) :
    ∃ L : Finset G, (↑L : Set G) ⊆ C.S.lat ∧ L.card ≤ C.S.k₁ ∧
      ∀ s, FailStart C rec s → Covered C rec L s := by
  unfold fastFail at h
  exact Classical.not_not.mp h

/-- **Density on uncovered tiles.**  If every failing completed fast window is covered by `L`, and
`s, s + h', …` are the starts of `H / h'` complete fast windows lying in `B(u,R)` and outside the covered
starts, then at least `7/10` of the ticks of `[s, s + H)` are relaxed (when `15 h' ≤ H`, `p ≥ 3/4`). -/
theorem relaxed_density_of_uncovered_tiles (C : Conc G) (rec : List (St G I)) (L : Finset G)
    (hp : (3 / 4 : ℝ) ≤ C.S.p) (hh : 0 < C.S.h')
    (hcover : ∀ s, FailStart C rec s → Covered C rec L s)
    (s H : ℕ) (hH : 15 * C.S.h' ≤ H)
    (tiles : ∀ j, j < H / C.S.h' →
      s + j * C.S.h' + C.S.h' ≤ rec.length ∧ StartIn C rec (s + j * C.S.h') ∧
        ¬ Covered C rec L (s + j * C.S.h')) :
    (7 : ℝ) / 10 * H ≤ rc (fun t => Relaxed C rec t) s H := by
  apply window_ready_count (fun t => Relaxed C rec t) s C.S.h' H hh hH
  intro j hj
  obtain ⟨hlen, hstart, hnc⟩ := tiles j hj
  have nf : ¬ FailsAt C rec C.S.p (s + j * C.S.h') C.S.h' := fun hf =>
    hnc (hcover _ ⟨hlen, hstart, hf⟩)
  unfold FailsAt at nf
  rw [not_lt, relaxed_sum_eq_rc] at nf
  have hh' : (0 : ℝ) ≤ C.S.h' := Nat.cast_nonneg _
  have key : (3 : ℝ) * C.S.h' ≤
      4 * (rc (fun t => Relaxed C rec t) (s + j * C.S.h') C.S.h' : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp) hh']
  exact_mod_cast key

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms relaxed_density_of_uncovered_tiles
#print axioms exists_cover_of_not_fastFail
end ORRW.Theorem11.Coupling
