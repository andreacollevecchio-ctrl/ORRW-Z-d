/-
  Task 71, part 4.  The canonical blocks as the input of `lemma35`, and the export at the fine clock.

  UNCHECKED: this file has not been compiled by its author (no built mathlib was available).

  * `occupationConclusion_of_blocks`: `lemma35` with the canonical pieces `blkPieces` in place of
    `piecesOfPath` (a compatible version of `occupationConclusion_of_inputs`; the remaining inputs have
    the same form as the fields of `LogOccupationInputs`).
  * `poleTrials`: `blockTrials` for poles in the inner ball, any given trials elsewhere (the `blocks`
    argument of `lemma35` is indexed by all points).
  * `occupationConclusion_of_block_trials`: the `blocks` argument and the first two conjuncts of
    `geometry` are supplied by `blockTrials` and `blk_geometry`.  What remains: the comparison `cmp`, the
    excursion data `exc`, `N`, `visits`, `paid`, `parentCap`, and the reset count
    `#{j < n : blkReset p w j} ≤ N w + 1`.
  * `OuterEntrance.block_trials_at_fine_clock`: the same for the actual stopped policy path, the
    filtration `policyHist` and the clock `OuterEntrance.clock`; conclusion
    `μ.real (candidateBad P F) ≤ R^{-A}`, the conclusion of `candidateBad_of_inputs`.
-/
import BlockDriftTrials
import OuterRingScales
import SelectedCatalogue

open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

section Consumer

variable {d : ℕ} {Ω Hist Ξ : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace Ξ]

/-- **`lemma35` with the canonical observable pieces.** -/
theorem occupationConclusion_of_blocks (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hist : ℕ → Ω → Hist) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ)
    (B : OccupationBrownian d Ξ) (S : BlockSetup d) (A C₀ α β κ lam Ke Kb poleExponent : ℝ)
    (poles : Finset (EuclideanSpace ℝ (Fin d)))
    (Sc : LemmaScalars S.r S.R S.t S.ξ S.L S.D S.a A C₀ α β κ lam Ke Kb poleExponent poles)
    (cmp : StoppedOccupationComparison μ hist Y T S.region S.r S.R B)
    (exc : OccupationTrials μ hist Y T S.region S.r S.R B κ)
    (blocks : EuclideanSpace ℝ (Fin d) → OccupationTrials μ hist Y T S.region S.r S.R B κ)
    (N : Ω → ℕ) (visits : ℕ → Ω → ℝ)
    (paid : ∀ n w, n < N w →
      (S.R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
        (∑ j ∈ Finset.range n, visits j w) + 2 * (S.R : ℝ) ^ 2)
    (parentCap : ∀ n w, n < N w →
      (∑ j ∈ Finset.range n, visits j w) ≤ (S.R : ℝ) ^ 2 * (C₀ * Real.log S.R))
    (reset : EuclideanSpace ℝ (Fin d) → Ω → ℕ → Prop)
    (geometry : ∀ p ∈ poles, ∀ n w, n < (blkPieces S Y T p Sc.a0 Sc.hab w).count →
      let φ := fun j => Real.log (Real.sqrt ((S.D * S.r) ^ 2 +
        dist ((blkPieces S Y T p Sc.a0 Sc.hab w).centre j) p ^ 2))
      φ n - φ 0 ≤ α * Real.log S.R ∧
      (∀ j < n, (blocks p).score j w ≤ φ (j + 1) - φ j + if reset p w j then β else 0) ∧
      ((Finset.range n).filter (reset p w)).card ≤ N w + 1) :
    OccupationConclusion μ hist Y
      (occBadSet ⟨S.t, S.ξ, S.L, S.D, lemmaClog S.a Kb, S.r, S.R⟩ S.centres Y T)
      ((S.R : ℝ) ^ (-A)) :=
  lemma35 μ hist Y T B S.r S.R S.t S.ξ S.L S.D S.a A C₀ α β κ lam Ke Kb poleExponent S.centres poles
    Sc.Rtwo Sc.logOne Sc.scale Sc.inner Sc.outer Sc.tp Sc.a0 Sc.C0 Sc.β0 Sc.kp Sc.lp Sc.ls Sc.margin
    Sc.ep Sc.bp Sc.ce Sc.cb Sc.card Sc.net cmp exc blocks N
    (fun p w => blkPieces S Y T p Sc.a0 Sc.hab w) visits paid parentCap reset geometry

end Consumer

section PoleTrials

variable {d : ℕ} {Ω Hist Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- The block trials at a pole of the inner ball; the given trials elsewhere. -/
noncomputable def poleTrials (hd4 : 4 ≤ d) (hall : ∀ A : Set Ω, MeasurableSet A)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : ℕ → Ω → Hist)
    (B : OccupationBrownian d Ξ) (S : BlockSetup d) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (T : Ω → ℕ) {Jn m0 : ℕ} {J ρJ ζ₀ κ : ℝ}
    (hd : HistData hist Y T) (hyp : BlockDriftHyp S Jn m0 J ρJ ζ₀ κ)
    (stepIn : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j + 1)) ≤ J)
    (cmp : StoppedOccupationComparison μ hist Y T S.region S.r S.R B)
    (other : OccupationTrials μ hist Y T S.region S.r S.R B κ) (p : EuclideanSpace ℝ (Fin d)) :
    OccupationTrials μ hist Y T S.region S.r S.R B κ :=
  if hp : ‖p‖ ≤ (S.t - S.ξ / 2) * S.R then
    blockTrials hd4 hall μ hist B S Y T p hd hyp stepIn hp cmp
  else other

theorem poleTrials_score (hd4 : 4 ≤ d) (hall : ∀ A : Set Ω, MeasurableSet A)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : ℕ → Ω → Hist)
    (B : OccupationBrownian d Ξ) (S : BlockSetup d) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (T : Ω → ℕ) {Jn m0 : ℕ} {J ρJ ζ₀ κ : ℝ}
    (hd : HistData hist Y T) (hyp : BlockDriftHyp S Jn m0 J ρJ ζ₀ κ)
    (stepIn : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j + 1)) ≤ J)
    (cmp : StoppedOccupationComparison μ hist Y T S.region S.r S.R B)
    (other : OccupationTrials μ hist Y T S.region S.r S.R B κ) (p : EuclideanSpace ℝ (Fin d))
    (hp : ‖p‖ ≤ (S.t - S.ξ / 2) * S.R) (j : ℕ) (w : Ω) :
    (poleTrials hd4 hall μ hist B S Y T hd hyp stepIn cmp other p).score j w =
      blkScore S Y T p j w := by
  have e : poleTrials hd4 hall μ hist B S Y T hd hyp stepIn cmp other p =
      blockTrials hd4 hall μ hist B S Y T p hd hyp stepIn hp cmp := by
    unfold poleTrials
    exact dif_pos hp
  exact congrArg (fun tr : OccupationTrials μ hist Y T S.region S.r S.R B κ => tr.score j w) e

end PoleTrials

section Assembled

variable {d : ℕ} {Ω Hist Ξ : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace Ξ]

/-- **The occupation conclusion from the canonical block trials.**  The `blocks` input of `lemma35` and
the radial score inequalities are proved; the comparison, the excursion data and the reset count remain
hypotheses. -/
theorem occupationConclusion_of_block_trials (hd4 : 4 ≤ d) (hall : ∀ A : Set Ω, MeasurableSet A)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : ℕ → Ω → Hist)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (B : OccupationBrownian d Ξ)
    (S : BlockSetup d) (A C₀ α β κ lam Ke Kb poleExponent : ℝ)
    (poles : Finset (EuclideanSpace ℝ (Fin d)))
    (Sc : LemmaScalars S.r S.R S.t S.ξ S.L S.D S.a A C₀ α β κ lam Ke Kb poleExponent poles)
    {Jn m0 : ℕ} {J ρJ ζ₀ : ℝ} (hd : HistData hist Y T) (hyp : BlockDriftHyp S Jn m0 J ρJ ζ₀ κ)
    (stepIn : ∀ w j, j < T w → ‖Y w j‖ ≤ ρJ → dist (Y w j) (Y w (j + 1)) ≤ J)
    (farStay : ∀ w j, j + 1 < T w → ρJ < ‖Y w j‖ → S.t * S.R < ‖Y w (j + 1)‖)
    (hcen : ∀ u ∈ S.centres, ‖u‖ + S.L * S.r + J ≤ S.t * S.R)
    (hJξ : J ≤ S.ξ * S.R / 6) (hξ : 0 < S.ξ)
    (hpoles : ∀ p ∈ poles, ‖p‖ ≤ (S.t - S.ξ / 2) * S.R)
    (hα : Real.log 5 + 1 ≤ α) (hβ : 2 + Real.log 5 - Real.log (S.ξ / 3) ≤ β)
    (cmp : StoppedOccupationComparison μ hist Y T S.region S.r S.R B)
    (exc : OccupationTrials μ hist Y T S.region S.r S.R B κ)
    (N : Ω → ℕ) (visits : ℕ → Ω → ℝ)
    (paid : ∀ n w, n < N w →
      (S.R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
        (∑ j ∈ Finset.range n, visits j w) + 2 * (S.R : ℝ) ^ 2)
    (parentCap : ∀ n w, n < N w →
      (∑ j ∈ Finset.range n, visits j w) ≤ (S.R : ℝ) ^ 2 * (C₀ * Real.log S.R))
    (resets : ∀ p ∈ poles, ∀ n w, n < blkCount S Y T p w →
      ((Finset.range n).filter (blkReset S Y T p w)).card ≤ N w + 1) :
    OccupationConclusion μ hist Y
      (occBadSet ⟨S.t, S.ξ, S.L, S.D, lemmaClog S.a Kb, S.r, S.R⟩ S.centres Y T)
      ((S.R : ℝ) ^ (-A)) := by
  have hR : (0 : ℝ) < S.R := by
    have h2 : (2 : ℝ) ≤ S.R := by exact_mod_cast Sc.Rtwo
    linarith [h2]
  refine occupationConclusion_of_blocks μ hist Y T B S A C₀ α β κ lam Ke Kb poleExponent poles Sc
    cmp exc (poleTrials hd4 hall μ hist B S Y T hd hyp stepIn cmp exc) N visits paid parentCap
    (fun p => blkReset S Y T p) ?_
  intro p hp n w hn φ
  obtain ⟨g1, g2⟩ := blk_geometry S Y T p Sc.a0 Sc.hab Sc.scale.1 Sc.scale.2 hξ Sc.outer hR
    Sc.logOne stepIn farStay hcen hJξ (hpoles p hp) hα hβ n w hn
  refine ⟨g1, ?_, resets p hp n w hn⟩
  intro j hj
  rw [poleTrials_score hd4 hall μ hist B S Y T hd hyp stepIn cmp exc p (hpoles p hp) j w]
  exact g2 j hj

end Assembled

/-! ## The actual stopped policy path at the fine clock -/

namespace OuterEntrance

variable {d : ℕ} {I L : Type*}

/-- The block data of a fine candidate: its centres and scales, and the block parameter `a`. -/
def blockSetup (F : FineData d) (a : ℝ) : BlockSetup d :=
  ⟨F.centres, F.sc.t, F.sc.ξ, F.sc.L, F.sc.D, a, F.sc.r, F.sc.R⟩

/-- **One ordinary tick of the policy path inside `B_{ρ_J}`.** -/
theorem policyPath_stepIn {T : Table (Cell d) I L} {i : I} {R N : ℕ} {c : Cell d}
    {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d) {J ρJ : ℝ} (hJ : 0 ≤ J)
    (step : ∀ (row : Rows I L) z, dist (tick T row z).1 z.1 ≤ J)
    (inside : ρJ + 2 * J ≤ 4 * (R : ℝ)) :
    ∀ (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) (j : ℕ), j < clock P F w →
      ‖policyPath T i R N c C P w j‖ ≤ ρJ →
      dist (policyPath T i R N c C P w j) (policyPath T i R N c C P w (j + 1)) ≤ J := by
  intro w j _ hn
  have hin : ρJ + J + J ≤ 4 * (R : ℝ) := by linarith [inside]
  have hfit : ‖policyPath T i R N c C P w j‖ + ((1 : ℕ) : ℝ) * J ≤ ρJ + J := by
    rw [Nat.cast_one, one_mul]
    linarith [hn]
  have h := path_move P w j 1 J (ρJ + J) hJ step hin hfit 1 le_rfl
  rw [Nat.cast_one, one_mul] at h
  rw [dist_comm]
  exact h

/-- **The canonical block starts are stopping times of `policyHist` at the fine clock.** -/
theorem block_starts_stopping {T : Table (Cell d) I L} {i : I} {R N : ℕ} {c : Cell d}
    {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d) (a : ℝ) (p : Cell d)
    (ha : 0 ≤ a) (hab : 1 ≤ a * (F.sc.D * F.sc.r) ^ 2) (j : ℕ) :
    occupationStop (fun s w => policyHist R w s)
      (blkStart (blockSetup F a) (policyPath T i R N c C P) (clock P F) p j) :=
  blkStart_stop (blockSetup F a) (policyPath T i R N c C P) (clock P F) p (histData P F) ha hab j

/-- **The block trials at the fine clock.**  For the actual stopped policy path, the filtration
`policyHist` and the clock `OuterEntrance.clock`, the canonical observable blocks supply the `blocks`
input and the radial score inequalities of Lemma `log`.  With the narrow-region comparison
(`comparison_uniform_ring`), the excursion data and the reset count, the candidate's bad event has
probability at most `R^{-A}`. -/
theorem block_trials_at_fine_clock [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] {Ξ : Type*} [MeasurableSpace Ξ]
    {T : Table (Cell d) I L} {i : I} {R N : ℕ} {c : Cell d} {C : Conc (Cell d)}
    (P : CoverPolicy T i R N c C) (F : FineData d)
    (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) [IsProbabilityMeasure μ]
    (B : OccupationBrownian d Ξ) (a A C₀ α β κ lam Ke Kb poleExponent : ℝ)
    (poles : Finset (Cell d)) (eq : F.sc.Clog = lemmaClog a Kb)
    (Sc : LemmaScalars F.sc.r F.sc.R F.sc.t F.sc.ξ F.sc.L F.sc.D a A C₀ α β κ lam Ke Kb
      poleExponent poles)
    (hd4 : 4 ≤ d) {Jn m0 : ℕ} {J ρJ ζ₀ : ℝ}
    (hyp : BlockDriftHyp (blockSetup F a) Jn m0 J ρJ ζ₀ κ)
    (step : ∀ (row : Rows I L) z, dist (tick T row z).1 z.1 ≤ J)
    (inside : ρJ + 2 * J ≤ 4 * (R : ℝ))
    (farStay : ∀ (w : Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) (j : ℕ),
      j + 1 < clock P F w → ρJ < ‖policyPath T i R N c C P w j‖ →
      F.sc.t * F.sc.R < ‖policyPath T i R N c C P w (j + 1)‖)
    (hcen : ∀ u ∈ F.centres, ‖u‖ + F.sc.L * F.sc.r + J ≤ F.sc.t * F.sc.R)
    (hJξ : J ≤ F.sc.ξ * F.sc.R / 6) (hξ : 0 < F.sc.ξ)
    (hpoles : ∀ p ∈ poles, ‖p‖ ≤ (F.sc.t - F.sc.ξ / 2) * F.sc.R)
    (hα : Real.log 5 + 1 ≤ α) (hβ : 2 + Real.log 5 - Real.log (F.sc.ξ / 3) ≤ β)
    (cmp : StoppedOccupationComparison μ (fun s w => policyHist R w s)
      (policyPath T i R N c C P) (clock P F)
      (excRegion F.centres F.sc.t F.sc.ξ F.sc.r F.sc.R) F.sc.r F.sc.R B)
    (exc : OccupationTrials μ (fun s w => policyHist R w s) (policyPath T i R N c C P)
      (clock P F) (excRegion F.centres F.sc.t F.sc.ξ F.sc.r F.sc.R) F.sc.r F.sc.R B κ)
    (Nn : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
    (visits : ℕ → (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℝ)
    (paid : ∀ n w, n < Nn w →
      (F.sc.R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
        (∑ j ∈ Finset.range n, visits j w) + 2 * (F.sc.R : ℝ) ^ 2)
    (parentCap : ∀ n w, n < Nn w →
      (∑ j ∈ Finset.range n, visits j w) ≤ (F.sc.R : ℝ) ^ 2 * (C₀ * Real.log F.sc.R))
    (resets : ∀ p ∈ poles, ∀ n w,
      n < blkCount (blockSetup F a) (policyPath T i R N c C P) (clock P F) p w →
      ((Finset.range n).filter
        (blkReset (blockSetup F a) (policyPath T i R N c C P) (clock P F) p w)).card ≤ Nn w + 1) :
    μ.real (candidateBad P F) ≤ (F.sc.R : ℝ) ^ (-A) := by
  have stepIn := policyPath_stepIn P F hyp.J0 step inside
  have hb : μ.real (occBadSet ⟨F.sc.t, F.sc.ξ, F.sc.L, F.sc.D, lemmaClog a Kb, F.sc.r, F.sc.R⟩
      F.centres (policyPath T i R N c C P) (clock P F)) ≤ (F.sc.R : ℝ) ^ (-A) :=
    (occupationConclusion_of_block_trials hd4 (policyWord_measurableSet _) μ
      (fun s w => policyHist R w s) (policyPath T i R N c C P) (clock P F) B (blockSetup F a)
      A C₀ α β κ lam Ke Kb poleExponent poles Sc (histData P F) hyp stepIn farStay hcen hJξ hξ
      hpoles hα hβ cmp exc Nn visits paid parentCap resets).weighted
  rw [← eq] at hb
  exact hb

end OuterEntrance

end ORRW.Theorem11.Coupling
