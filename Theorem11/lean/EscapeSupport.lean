/-
  Task 72, part 1.  The Brownian escape-support predicate of Lemma `flux`.

  Checked in the cumulative escape selection build. See README.md.

  Manuscript: `ORRW.tex`, Lemma `flux` ("Starting anywhere in `B(z̄_i, 3l)`, Brownian motion of covariance
  rate `Q` has the specified event with probability at least `w̄_i`"), cases 1 (coarse) and 2 (fine), and
  "Entrance and escape estimates for the trials" ("For coarse trials require `u_i ∈ B_{1.8R}`").

  The predicate is the input of the observed weighted-list trials (`Ready`, then `ListTrials`).  It is stated
  * for EVERY `OccupationBrownian d Ξ` (every covariance with spectrum in `[0.9, 1.1]`, every probability
    space), which is the class of comparison motions produced by `StoppedOccupationComparison`;
  * for EVERY start `y` in the closed ball `B(z, 3l)` (the inner hit of a trial lands within `3l` of `z̄`);
  * at the integer times `0, 1, …, t`, the times at which `tracksUntil` compares walk and Brownian motion.
    The manuscript's continuous-time event implies this one, and the trial continuation uses only
    integer ticks.
  The coarse deterministic time `t ≤ 3R²` may depend on the Brownian motion (on its covariance) but not on
  the start `y ∈ B(z,3l)`.  All positions are absolute; `c` is the parent centre.

  Declarations:
  * `coarseEscapeEvent`, `fineEscapeEvent`: the Brownian events of Lemma `flux`, cases 1 and 2.
  * `CoarseSupport`, `FineSupport`: probability at least `w` of the event, uniformly as above, plus
    `0 ≤ w` and, for the coarse scale, the location `dist u c ≤ 1.8R` of the assigned centre.
  * `FineEscapeParams`: the constants `D₁`, `M₁`, `T₁` of case 2 (fixed before `R`).
  * `Family.escapeSupport`: the predicate in the exact type
    `Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop` of `trialInputs_of_weighted_estimates`.
  * `coarseSupport_mono`, `fineSupport_mono`, `Family.escapeSupport_mono`: smaller nonnegative weights are
    supported (the `supports_lower` field of `Flux`).
-/
import CatalogueWeightBudget

open Set MeasureTheory ProbabilityTheory
open scoped Classical

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.PathMaximum
open ORRW.Theorem11.Occupation

section Events

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- **Coarse escape event** (Lemma `flux`, case 1), started at `y`: through the deterministic time `t`
the path stays in `B(c, 1.85R)` at distance more than `8l` from every flag of `F`, and during its last
`R²/25` units it stays in `B(c, 0.8R)`. -/
def coarseEscapeEvent {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (c : Cell d) (R : ℕ)
    (F : Finset U) (ell : ℝ) (t : ℕ) (y : Cell d) (b : Ξ) : Prop :=
  (∀ j : ℕ, j ≤ t → ‖y + B.path (j : ℝ) b - c‖ ≤ 1.85 * R ∧
      ∀ u ∈ F, 8 * ell < dist (y + B.path (j : ℝ) b) u.val) ∧
    ∀ j : ℕ, j ≤ t → (t : ℝ) ≤ j + (R : ℝ) ^ 2 / 25 → ‖y + B.path (j : ℝ) b - c‖ ≤ 0.8 * R

/-- **Fine escape event** (Lemma `flux`, case 2), started at `y`: through `t = T₁ l²` the path stays in
`B(z, M₁ l)` at distance more than `8l` from every flag, and it ends at distance at least `2 D₁ l` from
every flag. -/
def fineEscapeEvent {U : Finset (Cell d)} (B : OccupationBrownian d Ξ) (F : Finset U) (ell : ℝ)
    (z : Cell d) (D₁ M₁ : ℝ) (t : ℕ) (y : Cell d) (b : Ξ) : Prop :=
  (∀ j : ℕ, j ≤ t → dist (y + B.path (j : ℝ) b) z ≤ M₁ * ell ∧
      ∀ u ∈ F, 8 * ell < dist (y + B.path (j : ℝ) b) u.val) ∧
    ∀ u ∈ F, 2 * D₁ * ell ≤ dist (y + B.path (t : ℝ) b) u.val

end Events

section Support

variable {d : ℕ}

/-- **Coarse escape support.**  The assigned centre `u` lies in `B(c, 1.8R)`, and for every comparison
Brownian motion there is a deterministic time `R²/25 ≤ t ≤ 3R²` such that from every start in `B(z, 3l)` the
coarse escape event has probability at least `w`. -/
def CoarseSupport {U : Finset (Cell d)} (c : Cell d) (R : ℕ) (F : Finset U) (ell : ℝ)
    (u z : Cell d) (w : ℝ) : Prop :=
  0 ≤ w ∧ dist u c ≤ 1.8 * R ∧
    ∀ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
      ∃ t : ℕ, (R : ℝ) ^ 2 / 25 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 * (R : ℝ) ^ 2 ∧
        ∀ y ∈ Metric.closedBall z (3 * ell),
          w ≤ B.law.real {b | coarseEscapeEvent B c R F ell t y b}

/-- The constants of Lemma `flux`, case 2.  They depend only on the cover size `m`, on `D₁` and on the
fixed graph, and are fixed before `R`. -/
structure FineEscapeParams where
  D₁ : ℝ
  M₁ : ℝ
  T₁ : ℕ
  D₁_one : 1 ≤ D₁
  M₁_pos : 0 < M₁

/-- **Fine escape support.**  For every comparison Brownian motion, from every start in `B(z, 3l)`,
the fine escape event through `T₁ l²` has probability at least `w`.  Here `l = ellN` is the integer
fine scale. -/
def FineSupport {U : Finset (Cell d)} (par : FineEscapeParams) (F : Finset U) (ellN : ℕ)
    (z : Cell d) (w : ℝ) : Prop :=
  0 ≤ w ∧
    ∀ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
      ∀ y ∈ Metric.closedBall z (3 * (ellN : ℝ)),
        w ≤ B.law.real {b | fineEscapeEvent B F (ellN : ℝ) z par.D₁ par.M₁ (par.T₁ * ellN ^ 2) y b}

theorem coarseSupport_mono {U : Finset (Cell d)} {c : Cell d} {R : ℕ} {F : Finset U} {ell : ℝ}
    {u z : Cell d} {w w' : ℝ} (h : CoarseSupport c R F ell u z w) (h0 : 0 ≤ w') (hle : w' ≤ w) :
    CoarseSupport c R F ell u z w' := by
  obtain ⟨_, loc, prob⟩ := h
  refine ⟨h0, loc, ?_⟩
  intro Ξ mΞ B
  obtain ⟨t, hmin, ht, hy⟩ := prob Ξ mΞ B
  exact ⟨t, hmin, ht, fun y hy' => hle.trans (hy y hy')⟩

theorem fineSupport_mono {U : Finset (Cell d)} {par : FineEscapeParams} {F : Finset U} {ellN : ℕ}
    {z : Cell d} {w w' : ℝ} (h : FineSupport par F ellN z w) (h0 : 0 ≤ w') (hle : w' ≤ w) :
    FineSupport par F ellN z w' := by
  obtain ⟨_, prob⟩ := h
  exact ⟨h0, fun Ξ mΞ B y hy => hle.trans (prob Ξ mΞ B y hy)⟩

end Support

namespace OuterEntrance.Family

variable {d : ℕ} (f : Family d)

/-- **The escape-support predicate of the catalogue** in the exact type of the `supports` argument of
`Family.trialInputs_of_weighted_estimates` and of `Ready`: tag `none` is the coarse scale
`l = R / Q`, tag `some _` the fine scale `l = r_R`; `F` is the trigger's final flag set; `j` the
assigned (nearest) flagged centre; `z` the tangent point; `w` the weight. -/
def escapeSupport (R : ℕ) (c : Cell d) (par : FineEscapeParams) {U : Finset (Cell d)}
    (a : Option f.g.Tag) (F : Finset U) (j : U) (z : Cell d) (w : ℝ) : Prop :=
  match a with
  | none => CoarseSupport c R F (f.scale R none : ℝ) j.val z w
  | some b => FineSupport par F (f.scale R (some b)) z w

theorem escapeSupport_mono (R : ℕ) (c : Cell d) (par : FineEscapeParams) {U : Finset (Cell d)}
    (a : Option f.g.Tag) (F : Finset U) (j : U) (z : Cell d) {w w' : ℝ}
    (h : f.escapeSupport R c par a F j z w) (h0 : 0 ≤ w') (hle : w' ≤ w) :
    f.escapeSupport R c par a F j z w' := by
  cases a with
  | none => exact coarseSupport_mono h h0 hle
  | some b => exact fineSupport_mono h h0 hle

end OuterEntrance.Family

end ORRW.Theorem11.Coupling
