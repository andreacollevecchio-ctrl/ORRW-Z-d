/-
  Task 73, part 2.  The quantifier order of `Family.escapeSupport` and the rate-fixed support predicate.

  Integrated locally with the Gaussian endpoint estimates and directed entrance.

  `Family.escapeSupport` asks for the escape probability bound for EVERY `OccupationBrownian`, i.e. for every
  covariance with spectrum in `[0.9, 1.1]` simultaneously, with weights and tangent points chosen first.
  The manuscript fixes `Q` (the covariance of Lemma `bm` for the actual walk) and constructs
  `a_z = l^{-d} max_n ∫_{B(z,2l)} g_{z,n}` for that `Q`; only the constants are uniform in `Q`.
  The trials consume the bound only for the comparison motion of `ComparisonData`, whose rate is the
  deterministic `horizonForm T ν G.root N` (see `StoppedCouplingAtType`).

  This file gives the predicate the manuscript supports:
  * `CoarseSupportAt`, `FineSupportAt`, `Family.escapeSupportAt q`: the same events and bounds, for every
    Brownian motion whose rate is the fixed quadratic form `q`.
  * `coarseSupport_at`, `fineSupport_at`, `Family.escapeSupport_at`: the uniform predicate implies the
    rate-fixed one, which weakens an existing support certificate. Consumers require a separate argument.
  * `*_at_mono`: monotonicity in the weight (the `mono` input of `flux_of_tangentNet`).
  * `TangentNet.mapSupport`: a tangent net transfers along any implication of support predicates.
-/
import EscapeFirstHit

open MeasureTheory
open scoped Classical NNReal

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.PathMaximum ORRW.Theorem11.Occupation

section At

variable {d : ℕ}

/-- **Coarse escape support for the fixed rate `q`.** -/
def CoarseSupportAt (q : Cell d → ℝ≥0) {U : Finset (Cell d)} (c : Cell d) (R : ℕ) (F : Finset U)
    (ell : ℝ) (u z : Cell d) (w : ℝ) : Prop :=
  0 ≤ w ∧ dist u c ≤ 1.8 * R ∧
    ∀ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ), B.rate = q →
      ∃ t : ℕ, (R : ℝ) ^ 2 / 25 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 * (R : ℝ) ^ 2 ∧
        ∀ y ∈ Metric.closedBall z (3 * ell),
          w ≤ B.law.real {b | coarseEscapeEvent B c R F ell t y b}

/-- **Fine escape support for the fixed rate `q`.** -/
def FineSupportAt (q : Cell d → ℝ≥0) {U : Finset (Cell d)} (par : FineEscapeParams) (F : Finset U)
    (ellN : ℕ) (z : Cell d) (w : ℝ) : Prop :=
  0 ≤ w ∧
    ∀ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ), B.rate = q →
      ∀ y ∈ Metric.closedBall z (3 * (ellN : ℝ)),
        w ≤ B.law.real {b | fineEscapeEvent B F (ellN : ℝ) z par.D₁ par.M₁ (par.T₁ * ellN ^ 2) y b}

theorem coarseSupport_at (q : Cell d → ℝ≥0) {U : Finset (Cell d)} {c : Cell d} {R : ℕ}
    {F : Finset U} {ell : ℝ} {u z : Cell d} {w : ℝ} (h : CoarseSupport c R F ell u z w) :
    CoarseSupportAt q c R F ell u z w := by
  obtain ⟨h0, loc, prob⟩ := h
  exact ⟨h0, loc, fun Ξ mΞ B _ => prob Ξ mΞ B⟩

theorem fineSupport_at (q : Cell d → ℝ≥0) {U : Finset (Cell d)} {par : FineEscapeParams}
    {F : Finset U} {ellN : ℕ} {z : Cell d} {w : ℝ} (h : FineSupport par F ellN z w) :
    FineSupportAt q par F ellN z w := by
  obtain ⟨h0, prob⟩ := h
  exact ⟨h0, fun Ξ mΞ B _ => prob Ξ mΞ B⟩

theorem coarseSupportAt_mono {q : Cell d → ℝ≥0} {U : Finset (Cell d)} {c : Cell d} {R : ℕ}
    {F : Finset U} {ell : ℝ} {u z : Cell d} {w w' : ℝ} (h : CoarseSupportAt q c R F ell u z w)
    (h0 : 0 ≤ w') (hle : w' ≤ w) : CoarseSupportAt q c R F ell u z w' := by
  obtain ⟨_, loc, prob⟩ := h
  refine ⟨h0, loc, fun Ξ mΞ B hq => ?_⟩
  obtain ⟨t, hmin, ht, hy⟩ := prob Ξ mΞ B hq
  exact ⟨t, hmin, ht, fun y hy' => hle.trans (hy y hy')⟩

theorem fineSupportAt_mono {q : Cell d → ℝ≥0} {U : Finset (Cell d)} {par : FineEscapeParams}
    {F : Finset U} {ellN : ℕ} {z : Cell d} {w w' : ℝ} (h : FineSupportAt q par F ellN z w)
    (h0 : 0 ≤ w') (hle : w' ≤ w) : FineSupportAt q par F ellN z w' := by
  obtain ⟨_, prob⟩ := h
  exact ⟨h0, fun Ξ mΞ B hq y hy => hle.trans (prob Ξ mΞ B hq y hy)⟩

/-- A tangent net transfers along any implication of support predicates. -/
def TangentNet.mapSupport {U : Finset (Cell d)} {F : Finset U} {ell c₀ Amax : ℝ} {k : ℕ}
    {S S' : U → Cell d → ℝ → Prop} (imp : ∀ j z w, S j z w → S' j z w)
    (N : TangentNet F ell c₀ Amax k S) : TangentNet F ell c₀ Amax k S' :=
  { N with supported := fun z hz => imp _ _ _ (N.supported z hz) }

end At

namespace OuterEntrance.Family

variable {d : ℕ} (f : Family d)

/-- **The rate-fixed escape-support predicate of the catalogue.** -/
def escapeSupportAt (q : Cell d → ℝ≥0) (R : ℕ) (c : Cell d) (par : FineEscapeParams)
    {U : Finset (Cell d)} (a : Option f.g.Tag) (F : Finset U) (j : U) (z : Cell d) (w : ℝ) : Prop :=
  match a with
  | none => CoarseSupportAt q c R F (f.scale R none : ℝ) j.val z w
  | some b => FineSupportAt q par F (f.scale R (some b)) z w

theorem escapeSupport_at (q : Cell d → ℝ≥0) (R : ℕ) (c : Cell d) (par : FineEscapeParams)
    {U : Finset (Cell d)} (a : Option f.g.Tag) (F : Finset U) (j : U) (z : Cell d) {w : ℝ}
    (h : f.escapeSupport R c par a F j z w) : f.escapeSupportAt q R c par a F j z w := by
  cases a with
  | none => exact coarseSupport_at q h
  | some b => exact fineSupport_at q h

theorem escapeSupportAt_mono (q : Cell d → ℝ≥0) (R : ℕ) (c : Cell d) (par : FineEscapeParams)
    {U : Finset (Cell d)} (a : Option f.g.Tag) (F : Finset U) (j : U) (z : Cell d) {w w' : ℝ}
    (h : f.escapeSupportAt q R c par a F j z w) (h0 : 0 ≤ w') (hle : w' ≤ w) :
    f.escapeSupportAt q R c par a F j z w' := by
  cases a with
  | none => exact coarseSupportAt_mono h h0 hle
  | some b => exact fineSupportAt_mono h h0 hle

end OuterEntrance.Family

end ORRW.Theorem11.Coupling
