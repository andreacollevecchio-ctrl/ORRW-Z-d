import WeightedTrials
import StoppedAnnulusComparison
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ENat.Basic

/-!
# Continuation after the first inner hit of the marked walk (Task 13)

Manuscript: paragraphs "Transfer of the entrance probability" and "The continuation from the inner
hit" of `ORRW.tex` (Section "Entrance and escape estimates for the trials").

## Layer 1 (abstract transfers; unchanged from the earlier draft)
`coupling_lower`, the margins `walk_norm_le`, `avoid_margin`, `start_margin`, the visit count
`visits_ge`, `coarse_weight` (weight `a/2`), `leg1_weight`, `class_bound`, `fine_weight`
(weight `p_δ a / 4`).  Brownian events and the coupling with its failure sets are INPUTS.

## Layer 2 (this revision): the actual marked walk after its first inner hit
* `histAtom τ v`: the atom of the history observed through the stopping tick `τ`.
* `run_split`: the actual marked walk after tick `k` is the restart from the state
  `run T s (take k rows)` (position, type and marks) driven by the unread block.
* `cond_suffix_real`, `atom_lower`, `cond_event_real`: at every positive-mass atom the unread
  block has the original i.i.d. law (`stoppedSuffixLaw`), hence any lower bound for the law of the
  restarted walk transfers to the conditional law given the observed history.
* `coarse_continuation_atom`, `fine_leg1_atom`, `fine_class_atom`, `fine_continuation_atom`: the
  coarse weight `a/2` and the fine weight `p_δ a / 4` conditionally on the history through the
  inner hit (resp. through the end of the first fine leg).
* `mix_atoms`, `InnerHit.success_moment`, `momentBounds_of_innerHit`: mixing over the atoms of
  the history through the hit inside an atom of the trial-start history gives the success half of
  `ObservedWeightedTrials.momentBounds` (the input `ListTrials.moments` of
  `ControllerTriggers.lean`).

## Inputs that remain (nothing is proved about them here)
* the coupling of the restarted MARKED walk with Brownian motion, with failure sets `F`, `O`
  (hypotheses `walk`, `bm`, `trk`, `hosc`, `hfail`): the stopped comparison at relaxed marks;
* the Brownian escape probabilities `hP` (`≥ a_i` coarse, `≥ a_i` first leg, `≥ p_δ` wide tube);
* the hole-hit bound `hhole` and the early-exit bound `hearly`;
* the entrance hypothesis `entrance` of `momentBounds_of_innerHit`: for each live trial-start atom
  the duration moment `E[dur/ℓ²] ≤ Cθ` and the inner-hit probability `≥ cθ`.
-/

open MeasureTheory Set
open scoped Classical

namespace ORRW.InnerHitContinuation

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Coupling

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

private theorem real_preimage_eq {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {π : Measure X} {P : Measure S} {f : X → S} (mp : MeasurePreserving f π P)
    {A : Set S} (hA : MeasurableSet A) : π.real (f ⁻¹' A) = P.real A := by
  change (π (f ⁻¹' A)).toReal = (P A).toReal
  rw [← mp.map_eq, Measure.map_apply mp.measurable hA]

/-- Transfer of a Brownian event `S` through a coupling with failure sets `F` (comparison) and
`O` (Brownian oscillation): `P S - (π F + P O) ≤ ν Succ`. -/
theorem coupling_lower {ν : Measure Ω} {P : Measure Ξ} {π : Measure (Ω × Ξ)}
    [IsProbabilityMeasure π]
    (walk : MeasurePreserving Prod.fst π ν) (bm : MeasurePreserving Prod.snd π P)
    (Succ : Set Ω) (mSucc : MeasurableSet Succ) (S O : Set Ξ) (mS : MeasurableSet S)
    (mO : MeasurableSet O) (F : Set (Ω × Ξ))
    (key : ∀ p : Ω × Ξ, p ∉ F → p.2 ∉ O → p.2 ∈ S → p.1 ∈ Succ) :
    P.real S - (π.real F + P.real O) ≤ ν.real Succ := by
  have pre : π.real (Prod.fst ⁻¹' Succ) = ν.real Succ := real_preimage_eq walk mSucc
  have preS : π.real (Prod.snd ⁻¹' S) = P.real S := real_preimage_eq bm mS
  have preO : π.real (Prod.snd ⁻¹' O) = P.real O := real_preimage_eq bm mO
  have sub : Prod.snd ⁻¹' S ⊆ Prod.fst ⁻¹' Succ ∪ (F ∪ Prod.snd ⁻¹' O) := by
    intro p hp
    by_cases hF : p ∈ F
    · exact Or.inr (Or.inl hF)
    · by_cases hO : p.2 ∈ O
      · exact Or.inr (Or.inr hO)
      · exact Or.inl (key p hF hO hp)
  have h1 : π.real (Prod.snd ⁻¹' S) ≤
      π.real (Prod.fst ⁻¹' Succ) + (π.real F + π.real (Prod.snd ⁻¹' O)) :=
    (measureReal_mono sub).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  rw [pre, preS, preO] at h1
  linarith

end Coupling

section Margins

variable {d : ℕ}

theorem walk_norm_le {w b : Ed d} {err M : ℝ} (h : dist w b ≤ err) (hb : ‖b‖ + err ≤ M) :
    ‖w‖ ≤ M := by
  have h1 : ‖w‖ ≤ ‖b‖ + ‖w - b‖ := by
    calc ‖w‖ = ‖b + (w - b)‖ := by simp
      _ ≤ _ := norm_add_le _ _
  rw [dist_eq_norm] at h
  linarith

/-- If the Brownian point is farther than `c` from `h₀` and the walk is within `err`, the walk is
farther than `c - err`. -/
theorem avoid_margin {w b h₀ : Ed d} {err c : ℝ} (h : dist w b ≤ err) (hc : c < dist b h₀) :
    c - err < dist w h₀ := by
  have h1 : dist b h₀ ≤ dist b w + dist w h₀ := dist_triangle _ _ _
  rw [dist_comm b w] at h1
  linarith

/-- The actual site is within `ℓ + 3ℓ/4 + ℓ^{-2}/2 < 3ℓ` of `z̄` for `ℓ ≥ 1`. -/
theorem start_margin (l : ℝ) (hl : 1 ≤ l) : l + 3 * l / 4 + 1 / (2 * l ^ 2) < 3 * l := by
  have h : 1 / (2 * l ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- Avoidance of a union of balls of radius `r` about the centres `H`. -/
def avoidsAt (H : Set (Ed d)) (r : ℝ) (y : Ed d) : Prop := ∀ h ∈ H, r < dist y h

end Margins

section Visits

/-- **Integer visit count.**  If `T ⊆ [0,t]` has measure at least `m` and every `s ∈ T` lying in
`[j-1,j]`, `1 ≤ j ≤ ⌊t⌋`, forces tick `j` to be good, then at least `m - 1` of the ticks
`1..⌊t⌋` are good. -/
theorem visits_ge (t m : ℝ) (ht : 1 ≤ t) (T : Set ℝ) (hT : T ⊆ Set.Icc 0 t)
    (hm : ENNReal.ofReal m ≤ volume T) (good : ℕ → Prop)
    (hgood : ∀ s ∈ T, ∀ j : ℕ, 1 ≤ j → j ≤ ⌊t⌋₊ → s ∈ Set.Icc ((j : ℝ) - 1) j → good j) :
    m - 1 ≤ (((Finset.Icc 1 ⌊t⌋₊).filter good).card : ℝ) := by
  set n := ⌊t⌋₊
  set G := (Finset.Icc 1 n).filter good
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using ht)
  have hnt : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
  have htn : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hcover : T ⊆ (⋃ j ∈ G, Set.Icc ((j : ℝ) - 1) j) ∪ Set.Ioc (n : ℝ) t := by
    intro s hs
    have hs' := hT hs
    by_cases hsn : s ≤ n
    · left
      rw [Set.mem_iUnion₂]
      have hce : (⌈s⌉₊ : ℝ) < s + 1 := Nat.ceil_lt_add_one hs'.1
      have hle : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
      have hcn : ⌈s⌉₊ ≤ n := Nat.ceil_le.2 hsn
      have hj1 : 1 ≤ max 1 ⌈s⌉₊ := le_max_left _ _
      have hjn : max 1 ⌈s⌉₊ ≤ n := max_le hn1 hcn
      have hint : s ∈ Set.Icc (((max 1 ⌈s⌉₊ : ℕ) : ℝ) - 1) ((max 1 ⌈s⌉₊ : ℕ) : ℝ) := by
        constructor
        · rcases max_choice 1 ⌈s⌉₊ with h | h
          · rw [h]; simpa using hs'.1
          · rw [h]; linarith
        · calc s ≤ (⌈s⌉₊ : ℝ) := hle
            _ ≤ ((max 1 ⌈s⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
      exact ⟨max 1 ⌈s⌉₊, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj1, hjn⟩,
        hgood s hs _ hj1 hjn hint⟩, hint⟩
    · right
      exact ⟨not_le.1 hsn, hs'.2⟩
  have h1 : volume T ≤ ∑ j ∈ G, volume (Set.Icc ((j : ℝ) - 1) j) + volume (Set.Ioc (n : ℝ) t) :=
    (measure_mono hcover).trans
      ((measure_union_le _ _).trans (add_le_add_right (measure_biUnion_finset_le _ _) _))
  have h2 : ∀ j ∈ G, volume (Set.Icc ((j : ℝ) - 1) (j : ℝ)) = 1 := by
    intro j _
    rw [Real.volume_Icc]; simp
  have h3 : volume (Set.Ioc (n : ℝ) t) ≤ 1 := by
    rw [Real.volume_Ioc]
    calc ENNReal.ofReal (t - n) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 := ENNReal.ofReal_one
  have h4 : ENNReal.ofReal m ≤ (G.card : ENNReal) + 1 := by
    calc ENNReal.ofReal m ≤ volume T := hm
      _ ≤ _ := h1
      _ ≤ ∑ j ∈ G, (1 : ENNReal) + 1 := by
          gcongr with j hj
          · exact (h2 j hj).le
      _ = (G.card : ENNReal) + 1 := by simp
  have h5 : (G.card : ENNReal) + 1 = ENNReal.ofReal ((G.card : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]; simp
  rw [h5, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  linarith

end Visits

section Coarse

variable {d : ℕ} {Ω Ξ : Type*}

/-- Coarse walk event: through tick `n = ⌊t⌋` (or until interruption) the walk stays in
`B_{1.9R}` and outside `U_5`; if it is not interrupted it makes `≥ R²/25 - 2` visits to `B_R`.
Interruption has priority: every clause uses `(j : ℕ∞) < intr v`. -/
def CoarseWalk (Y : Ω → ℕ → Ed d) (intr : Ω → ℕ∞) (H : Set (Ed d)) (l R : ℝ) (n : ℕ) (v : Ω) :
    Prop :=
  (∀ j ≤ n, (j : ℕ∞) < intr v → ‖Y v j‖ ≤ 1.9 * R ∧ avoidsAt H (5 * l) (Y v j)) ∧
  ((n : ℕ∞) < intr v →
    R ^ 2 / 25 - 2 ≤ (((Finset.Icc 1 n).filter (fun j => ‖Y v j‖ ≤ R)).card : ℝ))

/-- Coarse Brownian event: stay in `B_{1.85R} \ U_8` on `[0,t]`, and spend time `≥ R²/25` in
`B_{.8R}`. -/
def CoarseBM (bp : Ξ → ℝ → Ed d) (H : Set (Ed d)) (l R t : ℝ) (w : Ξ) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) t, ‖bp w s‖ ≤ 1.85 * R ∧ avoidsAt H (8 * l) (bp w s)) ∧
  ENNReal.ofReal (R ^ 2 / 25) ≤ volume {s : ℝ | s ∈ Set.Icc (0 : ℝ) t ∧ ‖bp w s‖ ≤ 0.8 * R}

/-- Pathwise transfer from the coarse Brownian event to the coarse walk event. -/
theorem coarse_key (Y : Ω → ℕ → Ed d) (intr : Ω → ℕ∞) (bp : Ξ → ℝ → Ed d) (H : Set (Ed d))
    (l R t err osc : ℝ) (hl : 0 ≤ l) (ht : 1 ≤ t) (v : Ω) (w : Ξ)
    (hmar1 : 1.85 * R + err ≤ 1.9 * R) (herr : err ≤ l) (hmar2 : 0.8 * R + osc + err ≤ R)
    (trk : ∀ j ≤ ⌊t⌋₊, (j : ℕ∞) < intr v → dist (Y v j) (bp w j) ≤ err)
    (hosc : ∀ (j : ℕ) (s : ℝ), (j : ℝ) - 1 ≤ s → s ≤ j → dist (bp w s) (bp w j) ≤ osc)
    (hB : CoarseBM bp H l R t w) : CoarseWalk Y intr H l R ⌊t⌋₊ v := by
  have hjt : ∀ j : ℕ, j ≤ ⌊t⌋₊ → (j : ℝ) ∈ Set.Icc (0 : ℝ) t := by
    intro j hj
    refine ⟨Nat.cast_nonneg _, ?_⟩
    calc (j : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hj
      _ ≤ t := Nat.floor_le (by linarith)
  refine ⟨?_, ?_⟩
  · intro j hj hjint
    have h1 := (hB.1 (j : ℝ) (hjt j hj))
    have htk := trk j hj hjint
    refine ⟨walk_norm_le htk (by linarith [h1.1]), ?_⟩
    intro h hh
    have := avoid_margin htk (h1.2 h hh)
    linarith
  · intro hn
    have hnat : ∀ j : ℕ, j ≤ ⌊t⌋₊ → (j : ℕ∞) < intr v := fun j hj =>
      lt_of_le_of_lt (by exact_mod_cast hj) hn
    have key := visits_ge t (R ^ 2 / 25) ht
      {s : ℝ | s ∈ Set.Icc (0 : ℝ) t ∧ ‖bp w s‖ ≤ 0.8 * R} (fun s hs => hs.1) hB.2
      (fun j => ‖Y v j‖ ≤ R) (by
        intro s hs j _ hj hsj
        have htk := trk j hj (hnat j hj)
        have h1 : ‖bp w j‖ ≤ ‖bp w s‖ + osc := by
          have := hosc j s hsj.1 hsj.2
          rw [dist_comm] at this
          exact walk_norm_le this (le_refl _)
        exact walk_norm_le htk (by linarith [hs.2]))
    linarith

variable [MeasurableSpace Ω] [MeasurableSpace Ξ] [Countable Ω] [MeasurableSingletonClass Ω]

/-- **Coarse weight.**  If the Brownian escape event has probability at least `a` and the
comparison and oscillation failures cost at most `a/2`, the coarse walk event has conditional
probability at least `a/2`. -/
theorem coarse_weight (ν : Measure Ω) (P : Measure Ξ) (π : Measure (Ω × Ξ))
    [IsProbabilityMeasure π] (walk : MeasurePreserving Prod.fst π ν)
    (bm : MeasurePreserving Prod.snd π P)
    (Y : Ω → ℕ → Ed d) (intr : Ω → ℕ∞) (bp : Ξ → ℝ → Ed d) (H : Set (Ed d))
    (l R t err osc a : ℝ) (hl : 0 ≤ l) (ht : 1 ≤ t)
    (hmar1 : 1.85 * R + err ≤ 1.9 * R) (herr : err ≤ l) (hmar2 : 0.8 * R + osc + err ≤ R)
    (F : Set (Ω × Ξ)) (O : Set Ξ) (mO : MeasurableSet O)
    (mB : MeasurableSet {w | CoarseBM bp H l R t w})
    (trk : ∀ p : Ω × Ξ, p ∉ F → ∀ j ≤ ⌊t⌋₊, (j : ℕ∞) < intr p.1 →
      dist (Y p.1 j) (bp p.2 j) ≤ err)
    (hosc : ∀ w ∉ O, ∀ (j : ℕ) (s : ℝ), (j : ℝ) - 1 ≤ s → s ≤ j →
      dist (bp w s) (bp w j) ≤ osc)
    (hP : a ≤ P.real {w | CoarseBM bp H l R t w})
    (hfail : π.real F + P.real O ≤ a / 2) :
    a / 2 ≤ ν.real {v | CoarseWalk Y intr H l R ⌊t⌋₊ v} := by
  have mS : MeasurableSet {v | CoarseWalk Y intr H l R ⌊t⌋₊ v} :=
    (Set.to_countable _).measurableSet
  have := coupling_lower walk bm {v | CoarseWalk Y intr H l R ⌊t⌋₊ v} mS
    {w | CoarseBM bp H l R t w} O mB mO F
    (fun p hF hO hS => coarse_key Y intr bp H l R t err osc hl ht p.1 p.2 hmar1 herr hmar2
      (trk p hF) (hosc p.2 hO) hS)
  linarith

end Coarse

section FineLeg1

variable {d : ℕ} {Ω Ξ : Type*}

/-- First fine leg ends in interruption before a return to `U_5`. -/
def Gint (Y : Ω → ℕ → Ed d) (intr : Ω → ℕ∞) (H : Set (Ed d)) (l : ℝ) (n1 : ℕ) (v : Ω) : Prop :=
  intr v ≤ n1 ∧ ∀ j ≤ n1, (j : ℕ∞) < intr v → avoidsAt H (5 * l) (Y v j)

/-- First fine leg ends, uninterrupted, outside `U_{D₁}`, inside `B_{(t-ξ)R}`, having avoided
`U_5`. -/
def Gend (Y : Ω → ℕ → Ed d) (intr : Ω → ℕ∞) (H : Set (Ed d)) (l R t ξ D₁ : ℝ) (n1 : ℕ)
    (v : Ω) : Prop :=
  (n1 : ℕ∞) < intr v ∧ (∀ j ≤ n1, avoidsAt H (5 * l) (Y v j)) ∧
    ‖Y v n1‖ ≤ (t - ξ) * R ∧ avoidsAt H (D₁ * l) (Y v n1)

/-- First-leg Brownian event: avoid `U_8` for `[0, n1]`, end inside `B_{(t-ξ)R - err}` and at
distance `≥ 2 D₁ ℓ` from every centre. -/
def Leg1BM (bp : Ξ → ℝ → Ed d) (H : Set (Ed d)) (l R t ξ D₁ err : ℝ) (n1 : ℕ) (w : Ξ) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) n1, avoidsAt H (8 * l) (bp w s)) ∧
    ‖bp w n1‖ + err ≤ (t - ξ) * R ∧ ∀ h ∈ H, 2 * D₁ * l ≤ dist (bp w n1) h

/-- Disjointness of the two outcomes: interruption has priority (`intr ≤ n1` versus
`n1 < intr`). -/
theorem Gint_Gend_disjoint (Y : Ω → ℕ → Ed d) (intr : Ω → ℕ∞) (H : Set (Ed d))
    (l R t ξ D₁ : ℝ) (n1 : ℕ) (v : Ω) :
    ¬ (Gint Y intr H l n1 v ∧ Gend Y intr H l R t ξ D₁ n1 v) := by
  rintro ⟨h1, h2⟩
  exact absurd h1.1 (not_le.2 h2.1)

/-- Pathwise transfer for the first fine leg. -/
theorem leg1_key (Y : Ω → ℕ → Ed d) (intr : Ω → ℕ∞) (bp : Ξ → ℝ → Ed d) (H : Set (Ed d))
    (l R t ξ D₁ err : ℝ) (n1 : ℕ) (herr : err ≤ l) (hD : 1 < D₁) (hl0 : 0 < l)
    (v : Ω) (w : Ξ)
    (trk : ∀ j ≤ n1, (j : ℕ∞) < intr v → dist (Y v j) (bp w j) ≤ err)
    (hB : Leg1BM bp H l R t ξ D₁ err n1 w) :
    Gint Y intr H l n1 v ∨ Gend Y intr H l R t ξ D₁ n1 v := by
  have hav : ∀ j ≤ n1, (j : ℕ∞) < intr v → avoidsAt H (5 * l) (Y v j) := by
    intro j hj hjint h hh
    have hjs : (j : ℝ) ∈ Set.Icc (0 : ℝ) n1 :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast hj⟩
    have := avoid_margin (trk j hj hjint) (hB.1 (j : ℝ) hjs h hh)
    linarith
  by_cases hint : intr v ≤ n1
  · exact Or.inl ⟨hint, hav⟩
  · right
    have hn : (n1 : ℕ∞) < intr v := not_le.1 hint
    have htk := trk n1 le_rfl hn
    refine ⟨hn, fun j hj => hav j hj (lt_of_le_of_lt (by exact_mod_cast hj) hn), ?_, ?_⟩
    · exact walk_norm_le htk hB.2.1
    · intro h hh
      have := avoid_margin htk (show D₁ * l + err < dist (bp w n1) h by
        have := hB.2.2 h hh
        nlinarith)
      -- `D₁ ℓ + err - err = D₁ ℓ`
      linarith

variable [MeasurableSpace Ω] [MeasurableSpace Ξ] [Countable Ω] [MeasurableSingletonClass Ω]

/-- **First-leg weight.**  A Brownian event of probability `≥ a` with comparison failure `≤ a/2`
gives probability `≥ a/2` for "interruption, or good leg end". -/
theorem leg1_weight (ν : Measure Ω) (P : Measure Ξ) (π : Measure (Ω × Ξ))
    [IsProbabilityMeasure π] (walk : MeasurePreserving Prod.fst π ν)
    (bm : MeasurePreserving Prod.snd π P)
    (Y : Ω → ℕ → Ed d) (intr : Ω → ℕ∞) (bp : Ξ → ℝ → Ed d) (H : Set (Ed d))
    (l R t ξ D₁ err a : ℝ) (n1 : ℕ) (herr : err ≤ l) (hD : 1 < D₁) (hl0 : 0 < l)
    (F : Set (Ω × Ξ)) (mB : MeasurableSet {w | Leg1BM bp H l R t ξ D₁ err n1 w})
    (trk : ∀ p : Ω × Ξ, p ∉ F → ∀ j ≤ n1, (j : ℕ∞) < intr p.1 →
      dist (Y p.1 j) (bp p.2 j) ≤ err)
    (hP : a ≤ P.real {w | Leg1BM bp H l R t ξ D₁ err n1 w})
    (hfail : π.real F ≤ a / 2) :
    a / 2 ≤ ν.real {v | Gint Y intr H l n1 v ∨ Gend Y intr H l R t ξ D₁ n1 v} := by
  have mS : MeasurableSet {v | Gint Y intr H l n1 v ∨ Gend Y intr H l R t ξ D₁ n1 v} :=
    (Set.to_countable _).measurableSet
  have := coupling_lower walk bm _ mS {w | Leg1BM bp H l R t ξ D₁ err n1 w} (∅ : Set Ξ) mB
    MeasurableSet.empty F
    (fun p hF _ hS => leg1_key Y intr bp H l R t ξ D₁ err n1 herr hD hl0 p.1 p.2
      (trk p hF) hS)
  simp at this
  linarith

end FineLeg1

section Mixing

variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]

/-- Mixing over the observed classes `C i` (end of the first leg): if every class satisfies the
conditional bound `q ν(C i) ≤ ν(C i ∩ W)`, then so does their union. -/
theorem mix_lower (ν : Measure Ω) (C : ι → Set Ω) (mC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Function.onFun Disjoint C)) (W : Set Ω) (mW : MeasurableSet W)
    (q : ENNReal) (h : ∀ i, q * ν (C i) ≤ ν (C i ∩ W)) :
    q * ν (⋃ i, C i) ≤ ν ((⋃ i, C i) ∩ W) := by
  have hd2 : Pairwise (Function.onFun Disjoint fun i => C i ∩ W) := fun i j hij =>
    (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  rw [measure_iUnion hdisj mC, Set.iUnion_inter, measure_iUnion hd2 (fun i => (mC i).inter mW),
    ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum h

end Mixing

section Fine

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- **Conditional bound at one end-of-first-leg class.**  With the wide tube of probability `p_δ`,
comparison failure `e₂`, hole-hit cost `H₀ + e₁` (where `H₀ < p_δ/4` is the `C J_*(e^{-cD₁} +
D₁⁻¹)` term and `e₁` the `o(1)` errors) and early-exit cost `e₃`, with `e₁+e₂+e₃ ≤ p_δ/4`: the
conditional probability of the final event `W` is at least `p_δ/2`. -/
theorem class_bound (νo : Measure Ω) [IsProbabilityMeasure νo] (P : Measure Ξ)
    (π : Measure (Ω × Ξ)) [IsProbabilityMeasure π] (walk : MeasurePreserving Prod.fst π νo)
    (bm : MeasurePreserving Prod.snd π P) (Tube Hole Early W : Set Ω)
    (mTube : MeasurableSet Tube) (TB O : Set Ξ) (mTB : MeasurableSet TB) (mO : MeasurableSet O)
    (F : Set (Ω × Ξ)) (pδ H₀ e₁ e₂ e₃ : ℝ)
    (hP : pδ ≤ P.real TB) (hfail : π.real F + P.real O ≤ e₂)
    (key : ∀ p : Ω × Ξ, p ∉ F → p.2 ∉ O → p.2 ∈ TB → p.1 ∈ Tube)
    (hhole : νo.real Hole ≤ H₀ + e₁) (hearly : νo.real Early ≤ e₃)
    (hW : Tube ⊆ W ∪ (Hole ∪ Early))
    (hH₀ : H₀ < pδ / 4) (he : e₁ + e₂ + e₃ ≤ pδ / 4) :
    pδ / 2 ≤ νo.real W := by
  have h1 := coupling_lower walk bm Tube mTube TB O mTB mO F key
  have h2 : νo.real Tube ≤ νo.real W + (νo.real Hole + νo.real Early) :=
    (measureReal_mono hW).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  linarith

/-- **Fine weight `p_δ a / 4`.**  Conditioning at the end of the first leg (classes `C i`,
conditional laws `νo i`): the final event `W` contains interruption (`Gi ⊆ W`, interruption has
priority) and has conditional probability `≥ p_δ/2` on every good class; the first leg has
probability `≥ a/2` of `Gi ∪ ⋃ C i`. Then `ν W ≥ (p_δ/2)(a/2) = p_δ a/4`. -/
theorem fine_weight {ι : Type*} [Countable ι] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (C : ι → Set Ω) (mC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Function.onFun Disjoint C)) (νo : ι → Measure Ω)
    [∀ i, IsProbabilityMeasure (νo i)]
    (hcond : ∀ i A, MeasurableSet A → ν (C i ∩ A) = ν (C i) * νo i A)
    (Gi W : Set Ω) (mW : MeasurableSet W) (hdisjG : Disjoint Gi (⋃ i, C i)) (hGiW : Gi ⊆ W)
    (pδ a : ℝ) (hp0 : 0 ≤ pδ) (hp1 : pδ ≤ 1) (ha : a / 2 ≤ ν.real (Gi ∪ ⋃ i, C i))
    (hcls : ∀ i, pδ / 2 ≤ (νo i).real W) :
    pδ / 2 * (a / 2) ≤ ν.real W := by
  have mGe : MeasurableSet (⋃ i, C i) := MeasurableSet.iUnion mC
  have hq0 : 0 ≤ pδ / 2 := by linarith
  have h : ∀ i, ENNReal.ofReal (pδ / 2) * ν (C i) ≤ ν (C i ∩ W) := by
    intro i
    rw [hcond i W mW, mul_comm]
    exact mul_le_mul_left' (ENNReal.ofReal_le_of_le_toReal (hcls i)) _
  have hm := mix_lower ν C mC hdisj W mW (ENNReal.ofReal (pδ / 2)) h
  have hm' : pδ / 2 * ν.real (⋃ i, C i) ≤ ν.real ((⋃ i, C i) ∩ W) := by
    have := ENNReal.toReal_mono (measure_ne_top ν _) hm
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0] at this
  have hsub : Gi ∪ ((⋃ i, C i) ∩ W) ⊆ W := Set.union_subset hGiW Set.inter_subset_right
  have hdis2 : Disjoint Gi ((⋃ i, C i) ∩ W) := hdisjG.mono_right Set.inter_subset_left
  have h1 : ν.real Gi + ν.real ((⋃ i, C i) ∩ W) ≤ ν.real W := by
    rw [← measureReal_union hdis2 (mGe.inter mW)]
    exact measureReal_mono hsub
  have h2 : ν.real (Gi ∪ ⋃ i, C i) = ν.real Gi + ν.real (⋃ i, C i) :=
    measureReal_union hdisjG mGe
  have hx0 : 0 ≤ ν.real Gi := measureReal_nonneg
  have hy0 : 0 ≤ ν.real (⋃ i, C i) := measureReal_nonneg
  have h3 : pδ / 2 * ν.real Gi ≤ ν.real Gi := by nlinarith
  have h4 : pδ / 2 * (a / 2) ≤ pδ / 2 * (ν.real Gi + ν.real (⋃ i, C i)) :=
    mul_le_mul_of_nonneg_left (by linarith) hq0
  nlinarith

end Fine

section Ties

/-- A return to `U_5` counts only if it is strictly before the interruption. -/
def returnsBefore (hit intr : ℕ∞) : Prop := hit < intr

/-- Ties between interruption and a return to `U_5` count as interruption. -/
theorem tie_not_return (t : ℕ∞) : ¬ returnsBefore t t := lt_irrefl t

theorem not_return_iff (hit intr : ℕ∞) : ¬ returnsBefore hit intr ↔ intr ≤ hit := not_lt

/-- The two fine legs fit in `4R²` ticks: a first leg of at most `R²` ticks, then `R²` ticks to
zero and `R²` around zero (`T₁ r² = o(R²)`). -/
theorem legs_fit (n₁ R2 : ℕ) (h : n₁ ≤ R2) : n₁ + (R2 + R2) ≤ 4 * R2 := by omega

end Ties

/-! ## Layer 2: conditioning on the history observed through a stopping tick -/

section Conditioning

open ProbabilityTheory
open ORRW.Theorem11.Coupling ORRW.Theorem11.Occupation ORRW.Theorem11.ProposalArrays

section Generic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A positive-mass class bound for the conditional law gives the same bound for the measure
itself: `q μ(C) ≤ μ(C ∩ W)`; trivially true on null classes. -/
theorem class_lower (μ : Measure Ω) [IsFiniteMeasure μ] {C : Set Ω} (mC : MeasurableSet C)
    (W : Set Ω) (q : ℝ) (h : μ C ≠ 0 → q ≤ (cond μ C).real W) :
    ENNReal.ofReal q * μ C ≤ μ (C ∩ W) := by
  by_cases hC : μ C = 0
  · simp [hC]
  · haveI : IsProbabilityMeasure (cond μ C) := cond_isProbabilityMeasure hC
    have h1 : ENNReal.ofReal q ≤ cond μ C W := ENNReal.ofReal_le_of_le_toReal (h hC)
    have h2 : μ C * cond μ C W = μ (C ∩ W) := by
      rw [cond_apply mC, ← mul_assoc, ENNReal.mul_inv_cancel hC (measure_ne_top _ _), one_mul]
    rw [← h2, mul_comm]
    exact mul_le_mul_left' h1 _

/-- Passing from `μ` to its restriction-and-normalisation to a larger set `E ⊇ C`. -/
theorem cond_class_of_sub (μ : Measure Ω) [IsFiniteMeasure μ] {E C : Set Ω}
    (mE : MeasurableSet E) (hsub : C ⊆ E) (W : Set Ω) (q : ENNReal)
    (h : q * μ C ≤ μ (C ∩ W)) :
    q * cond μ E C ≤ cond μ E (C ∩ W) := by
  have e1 : E ∩ C = C := Set.inter_eq_right.2 hsub
  have e2 : E ∩ (C ∩ W) = C ∩ W := Set.inter_eq_right.2 (Set.inter_subset_left.trans hsub)
  rw [cond_apply mE, cond_apply mE, e1, e2, mul_left_comm]
  exact mul_le_mul_left' h _

/-- Monotonicity of a conditional law on its own support. -/
theorem cond_real_mono_on (μ : Measure Ω) [IsFiniteMeasure μ] {C S W : Set Ω}
    (mC : MeasurableSet C) (_hC : μ C ≠ 0) (h : C ∩ S ⊆ W) :
    (cond μ C).real S ≤ (cond μ C).real W := by
  have e : (cond μ C).real (C ∩ S) = (cond μ C).real S := by
    change ((cond μ C) (C ∩ S)).toReal = ((cond μ C) S).toReal
    rw [cond_inter_self mC S μ]
  rw [← e]
  exact measureReal_mono h

/-- **Mixing over observed classes inside an observed atom.**  If every positive-mass class `C i`
inside the atom `E` has conditional probability at least `q` of `W`, then so does their union,
conditionally on `E`. -/
theorem mix_atoms {ι : Type*} [Countable ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Set Ω} (mE : MeasurableSet E) (_hE : μ E ≠ 0) (C : ι → Set Ω)
    (mC : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (Function.onFun Disjoint C))
    (hsub : ∀ i, C i ⊆ E) (W : Set Ω) (mW : MeasurableSet W) (q : ℝ) (hq0 : 0 ≤ q)
    (hcls : ∀ i, μ (C i) ≠ 0 → q ≤ (cond μ (C i)).real W) :
    q * (cond μ E).real (⋃ i, C i) ≤ (cond μ E).real ((⋃ i, C i) ∩ W) := by
  have h2 : ∀ i, ENNReal.ofReal q * cond μ E (C i) ≤ cond μ E (C i ∩ W) := fun i =>
    cond_class_of_sub μ mE (hsub i) W (ENNReal.ofReal q)
      (class_lower μ (mC i) W q (hcls i))
  have hm := mix_lower (cond μ E) C mC hdisj W mW (ENNReal.ofReal q) h2
  have := ENNReal.toReal_mono (measure_ne_top _ _) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0] at this
  exact this

end Generic

section Atoms

variable {A : Type*} {N : ℕ}

/-- The atom of the history observed through the stopping tick `τ`: the proposal words that agree
with `v` on the rows read before `τ v` (and have the same stopping tick). -/
def histAtom (τ : (Fin N → A) → ℕ) (v : Fin N → A) : Set (Fin N → A) :=
  stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ v}

theorem mem_histAtom_self (τ : (Fin N → A) → ℕ) (v : Fin N → A) : v ∈ histAtom τ v :=
  Set.mem_preimage.2 (Set.mem_singleton _)

theorem take_eq_of_prefix {u v : Fin N → A} {k : ℕ} (h : sameProposalPrefix u v k) :
    (List.ofFn u).take k = (List.ofFn v).take k := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hik : i < min k N := by simpa using hi
    simpa only [List.getElem_take, List.getElem_ofFn] using
      h ⟨i, hik.trans_le (min_le_right _ _)⟩ (hik.trans_le (min_le_left _ _))

/-- Two words in the same atom of a stopped history agree on every row read before the tick. -/
theorem prefix_of_hist {τ : (Fin N → A) → ℕ} (stop : ProposalStoppingRule τ)
    (hle : ∀ v, τ v ≤ N) {v w : Fin N → A} (h : w ∈ histAtom τ v) :
    sameProposalPrefix w v (τ v) := by
  have hk : τ v ≤ N := hle v
  have mem : w ∈ stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ v} := h
  rw [stoppedHistoryAtom τ stop v hk] at mem
  have vEq : proposalPrefix (τ v) hk w = proposalPrefix (τ v) hk v := mem
  intro i hi
  exact congrFun vEq ⟨i.val, hi⟩

theorem run_append {G I L : Type*} [AddCommGroup G] (T : Table G I L) (s : G × I × Marks G I)
    (l₁ l₂ : List (Rows I L)) : run T s (l₁ ++ l₂) = run T (run T s l₁) l₂ := by
  simp [run, List.foldl_append]

/-- **The actual marked walk after tick `k` is the restart from its current state.**  Driving the
walk from `s` by the first `k + j` rows is the same as driving it from the state
`run T s (take k rows)`, which carries the current position, type and marks, by the next `j` rows,
i.e. by the unread block `proposalSuffix k m`. -/
theorem run_split {G I L : Type*} [AddCommGroup G] (T : Table G I L) (s : G × I × Marks G I)
    (w : Fin N → Rows I L) (k m j : ℕ) (fit : k + m ≤ N) (hj : j ≤ m) :
    run T s ((List.ofFn w).take (k + j)) =
      run T (run T s ((List.ofFn w).take k)) ((List.ofFn (proposalSuffix k m fit w)).take j) := by
  have key : ((List.ofFn w).drop k).take j = (List.ofFn (proposalSuffix k m fit w)).take j := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro i hi hi'
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      rfl
  rw [List.take_add, run_append, key]

/-- Position process of the marked walk restarted from the state `s` and driven by a block. -/
noncomputable def markedPosition {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (s : G × I × Marks G I) {m : ℕ} (u : Fin m → Rows I L) (j : ℕ) : G :=
  (run T s ((List.ofFn u).take j)).1

/-- The later positions of the actual walk are the positions of the restarted walk. -/
theorem position_after {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (s : G × I × Marks G I) (w : Fin N → Rows I L) (k m j : ℕ) (fit : k + m ≤ N) (hj : j ≤ m) :
    (run T s ((List.ofFn w).take (k + j))).1 =
      markedPosition T (run T s ((List.ofFn w).take k)) (proposalSuffix k m fit w) j := by
  rw [run_split T s w k m j fit hj]
  rfl

end Atoms

section Suffix

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- At every positive-mass atom the unread block has the original law: a block event has the same
conditional probability given the observed history as its unconditional probability. -/
theorem cond_suffix_real (ν : Measure A) [IsProbabilityMeasure ν] {N m : ℕ}
    (τ : (Fin N → A) → ℕ) (stop : ProposalStoppingRule τ) (w₀ : Fin N → A)
    (fit : τ w₀ + m ≤ N) (hpos : (iid ν N) (histAtom τ w₀) ≠ 0) (S : Set (Fin m → A)) :
    (cond (iid ν N) (histAtom τ w₀)).real (proposalSuffix (τ w₀) m fit ⁻¹' S) =
      (iid ν m).real S := by
  have mp := stoppedSuffixLaw ν τ stop w₀ fit hpos
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have e := mp.measure_preimage hS.nullMeasurableSet
  exact congrArg ENNReal.toReal e

/-- A lower bound for the law of the restarted walk is a lower bound for its conditional law
given the history observed through `τ`, with the current position and marks retained. -/
theorem atom_lower (ν : Measure A) [IsProbabilityMeasure ν] {N m : ℕ}
    (τ : (Fin N → A) → ℕ) (stop : ProposalStoppingRule τ) (w₀ : Fin N → A)
    (fit : τ w₀ + m ≤ N) (hpos : (iid ν N) (histAtom τ w₀) ≠ 0) (S : Set (Fin m → A)) (q : ℝ)
    (h : q ≤ (iid ν m).real S) :
    q ≤ (cond (iid ν N) (histAtom τ w₀)).real (proposalSuffix (τ w₀) m fit ⁻¹' S) := by
  rw [cond_suffix_real ν τ stop w₀ fit hpos S]
  exact h

/-- Same, for a full-word event that agrees with a block event on the atom. -/
theorem cond_event_real (ν : Measure A) [IsProbabilityMeasure ν] {N m : ℕ}
    (τ : (Fin N → A) → ℕ) (stop : ProposalStoppingRule τ) (w₀ : Fin N → A)
    (fit : τ w₀ + m ≤ N) (hpos : (iid ν N) (histAtom τ w₀) ≠ 0) (S : Set (Fin m → A))
    (W : Set (Fin N → A))
    (hW : histAtom τ w₀ ∩ W = histAtom τ w₀ ∩ proposalSuffix (τ w₀) m fit ⁻¹' S) :
    (cond (iid ν N) (histAtom τ w₀)).real W = (iid ν m).real S := by
  have mE : MeasurableSet (histAtom τ w₀) := (Set.to_countable _).measurableSet
  have e : cond (iid ν N) (histAtom τ w₀) W =
      cond (iid ν N) (histAtom τ w₀) (proposalSuffix (τ w₀) m fit ⁻¹' S) := by
    rw [cond_apply mE, cond_apply mE, hW]
  rw [← cond_suffix_real ν τ stop w₀ fit hpos S]
  exact congrArg ENNReal.toReal e

end Suffix

end Conditioning

/-! ## Layer 3: the inner hit inside a trial, and the conditional moments -/

section Trials

open ProbabilityTheory
open ORRW.Theorem11.Coupling ORRW.Theorem11.Occupation

variable {A J : Type*} {N L M : ℕ} {ell H reward : ℝ}

/-- Atoms of the history through a stopping tick `hit` that is not earlier than the `j`-th trial
start lie inside one atom of the history through that start. -/
theorem history_eq_of_hit (X : ObservedWeightedTrials A J N L M ell H reward) (j : ℕ)
    {hit : (Fin N → A) → ℕ} (stop : ProposalStoppingRule hit) (hle : ∀ v, hit v ≤ N)
    (after : ∀ v, X.start j v ≤ hit v) {v w : Fin N → A} (h : w ∈ histAtom hit v) :
    X.history j w = X.history j v := by
  have same : sameProposalPrefix w v (hit v) := prefix_of_hist stop hle h
  have early : sameProposalPrefix w v (X.start j v) := fun i hi => same i (hi.trans_le (after v))
  have startEq : X.start j w = X.start j v :=
    (X.clockRules j).1 v w (fun i hi => (early i hi).symm)
  change (X.start j w, (List.ofFn w).take (X.start j w)) =
    (X.start j v, (List.ofFn v).take (X.start j v))
  rw [startEq, take_eq_of_prefix early]

/-- The first inner hit of the trial that starts at the `j`-th search tick.  `hit` is a stopping
tick not earlier than the trial start (the tick of the first inner hit when `occurred` holds);
`occurred` ("the inner hit happens before interruption") is read off the history through `hit`;
`cont` is the continuation event after the hit (coarse or fine), and a hit followed by a good
continuation is a successful trial report. -/
structure InnerHit (X : ObservedWeightedTrials A J N L M ell H reward) (j : ℕ) where
  hit : (Fin N → A) → ℕ
  stop : ProposalStoppingRule hit
  le : ∀ v, hit v ≤ N
  after : ∀ v, X.start j v ≤ hit v
  occurred : Set (Fin N → A)
  occurred_det : ∀ v w, w ∈ histAtom hit v → (w ∈ occurred ↔ v ∈ occurred)
  cont : Set (Fin N → A)
  success_of : ∀ v, v ∈ occurred → v ∈ cont → (X.result j v).success = true

/-- **Success half of the conditional moment.**  Conditionally on an atom `E` of the history
through the trial start, if the continuation after every positive-mass hit atom inside `E` has
conditional probability at least `q`, then the trial succeeds with conditional probability at
least `q` times the conditional probability of the hit. -/
theorem InnerHit.success_moment [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : ObservedWeightedTrials A J N L M ell H reward} {j : ℕ} (D : InnerHit X j)
    (μ : Measure (Fin N → A)) [IsProbabilityMeasure μ] (u : Fin N → A)
    (E : Set (Fin N → A)) (hEdef : ∀ v, v ∈ E ↔ X.history j v = X.history j u)
    (hE : μ E ≠ 0) (q : ℝ) (hq : 0 ≤ q)
    (cls : ∀ v, X.history j v = X.history j u → v ∈ D.occurred →
      μ (histAtom D.hit v) ≠ 0 → q ≤ (cond μ (histAtom D.hit v)).real D.cont) :
    q * (cond μ E).real D.occurred ≤ ∫ v, X.success j v ∂cond μ E := by
  have mE : MeasurableSet E := (Set.to_countable E).measurableSet
  let S : Set (Fin N → A) := {v | (X.result j v).success = true}
  have mS : MeasurableSet S := (Set.to_countable S).measurableSet
  let Cl : ℕ × List A → Set (Fin N → A) := fun h =>
    stoppedProposalHistory D.hit ⁻¹' {h} ∩ (E ∩ D.occurred)
  have mC : ∀ h, MeasurableSet (Cl h) := fun h => (Set.to_countable _).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint Cl) := by
    intro h h' hne
    refine Set.disjoint_left.2 fun v hv hv' => hne ?_
    have e1 : stoppedProposalHistory D.hit v = h := hv.1
    have e2 : stoppedProposalHistory D.hit v = h' := hv'.1
    exact e1.symm.trans e2
  have hsub : ∀ h, Cl h ⊆ E := fun h v hv => hv.2.1
  have hU : (⋃ h, Cl h) = E ∩ D.occurred := by
    ext v
    constructor
    · intro hv
      obtain ⟨h, hh⟩ := Set.mem_iUnion.1 hv
      exact hh.2
    · intro hv
      exact Set.mem_iUnion.2
        ⟨stoppedProposalHistory D.hit v, Set.mem_preimage.2 (Set.mem_singleton _), hv⟩
  have hcls : ∀ h, μ (Cl h) ≠ 0 → q ≤ (cond μ (Cl h)).real S := by
    intro h hpos
    obtain ⟨v₀, hv₀⟩ : (Cl h).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      exact hpos (by rw [hne, measure_empty])
    have hv₀E : v₀ ∈ E := hv₀.2.1
    have hv₀O : v₀ ∈ D.occurred := hv₀.2.2
    have e0 : stoppedProposalHistory D.hit v₀ = h := hv₀.1
    have hClEq : Cl h = histAtom D.hit v₀ := by
      ext w
      constructor
      · intro hw
        have e1 : stoppedProposalHistory D.hit w = h := hw.1
        exact Set.mem_preimage.2 (Set.mem_singleton_iff.2 (e1.trans e0.symm))
      · intro hw
        have e1 : stoppedProposalHistory D.hit w = stoppedProposalHistory D.hit v₀ := hw
        have hwE : w ∈ E := (hEdef w).2
          ((history_eq_of_hit X j D.stop D.le D.after hw).trans ((hEdef v₀).1 hv₀E))
        have hwO : w ∈ D.occurred := (D.occurred_det v₀ w hw).2 hv₀O
        exact ⟨Set.mem_preimage.2 (Set.mem_singleton_iff.2 (e1.trans e0)), hwE, hwO⟩
    have hpos' : μ (histAtom D.hit v₀) ≠ 0 := by
      rw [← hClEq]
      exact hpos
    rw [hClEq]
    refine (cls v₀ ((hEdef v₀).1 hv₀E) hv₀O hpos').trans
      (cond_real_mono_on μ (Set.to_countable _).measurableSet hpos' ?_)
    intro w hw
    exact D.success_of w ((D.occurred_det v₀ w hw.1).2 hv₀O) hw.2
  have hmix := mix_atoms μ mE hE Cl mC hdisj hsub S mS q hq hcls
  rw [hU] at hmix
  haveI : IsProbabilityMeasure (cond μ E) := cond_isProbabilityMeasure hE
  have hEO : (cond μ E).real (E ∩ D.occurred) = (cond μ E).real D.occurred := by
    change ((cond μ E) (E ∩ D.occurred)).toReal = ((cond μ E) D.occurred).toReal
    rw [cond_inter_self mE D.occurred μ]
  have hle : (cond μ E).real ((E ∩ D.occurred) ∩ S) ≤ (cond μ E).real S :=
    measureReal_mono Set.inter_subset_right
  have hs : ∀ v, X.success j v = S.indicator (1 : (Fin N → A) → ℝ) v := by
    intro v
    by_cases h : (X.result j v).success = true
    · have hv : v ∈ S := h
      rw [Set.indicator_of_mem hv]
      change (if (X.result j v).success = true then (1 : ℝ) else 0) = 1
      rw [if_pos h]
    · have hv : v ∉ S := h
      rw [Set.indicator_of_not_mem hv]
      change (if (X.result j v).success = true then (1 : ℝ) else 0) = 0
      rw [if_neg h]
  have hint : ∫ v, X.success j v ∂cond μ E = (cond μ E).real S :=
    (integral_congr_ae (ae_of_all _ hs)).trans (integral_indicator_one mS)
  rw [hEO] at hmix
  rw [hint]
  exact hmix.trans hle

/-- **The conditional-moment input from the continuation estimate.**  Suppose, for every live
trial start, that the entrance and short-motion estimates give a parameter `θ` with
`E[duration/ℓ²] ≤ C θ` and inner-hit probability at least `c θ` (`entrance`), and that the
continuation after every inner-hit history inside the trial-start atom succeeds with conditional
probability at least the ball weight (`continuation`: coarse `a_i/2`, fine `p_δ a_i/4`).  Then the
observed trials satisfy `momentBounds` with the same `C`, `c`: this is the field `moments` of
`ControllerTriggers.ListTrials` for `weight = factor * roundedWeight`. -/
theorem momentBounds_of_innerHit [Fintype J] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (X : ObservedWeightedTrials A J N L M ell H reward)
    (μ : Measure (Fin N → A)) [IsProbabilityMeasure μ] (weight : J → ℝ) (C c : ℝ)
    (w0 : ∀ i, 0 ≤ weight i) (data : ∀ j, InnerHit X j)
    (entrance : ∀ j < Fintype.card J * L, ∀ u, X.start j u < X.kill u →
      μ (X.history j ⁻¹' {X.history j u}) ≠ 0 →
      ∃ θ ≥ 0, (∫ v, X.duration j v / ell ^ 2 ∂cond μ (X.history j ⁻¹' {X.history j u})) ≤ C * θ ∧
        c * θ ≤ (cond μ (X.history j ⁻¹' {X.history j u})).real (data j).occurred)
    (continuation : ∀ j < Fintype.card J * L, ∀ u, X.start j u < X.kill u →
      ∀ v, X.history j v = X.history j u → v ∈ (data j).occurred →
        μ (histAtom (data j).hit v) ≠ 0 →
        ballWeight weight (X.label u (X.start j u)) ≤
          (cond μ (histAtom (data j).hit v)).real (data j).cont) :
    X.momentBounds μ weight C c := by
  unfold ObservedWeightedTrials.momentBounds
  intro j hj u live
  dsimp only
  intro hE
  obtain ⟨θ, hθ, hdur, hent⟩ := entrance j hj u live hE
  have hq : 0 ≤ ballWeight weight (X.label u (X.start j u)) := by
    cases X.label u (X.start j u) with
    | none => simp [ballWeight]
    | some i => simpa [ballWeight] using w0 i
  refine ⟨θ, hθ, hdur, ?_⟩
  have hsucc := (data j).success_moment μ u (X.history j ⁻¹' {X.history j u})
    (fun v => Iff.rfl) hE (ballWeight weight (X.label u (X.start j u))) hq
    (continuation j hj u live)
  calc c * θ * ballWeight weight (X.label u (X.start j u))
      = ballWeight weight (X.label u (X.start j u)) * (c * θ) := by ring
    _ ≤ ballWeight weight (X.label u (X.start j u)) *
        (cond μ (X.history j ⁻¹' {X.history j u})).real (data j).occurred :=
        mul_le_mul_of_nonneg_left hent hq
    _ ≤ _ := hsucc

end Trials

/-! ## Layer 4: coarse and fine continuation weights conditionally on the observed history -/

section Continuation

open ProbabilityTheory
open ORRW.Theorem11.Coupling ORRW.Theorem11.Occupation

variable {d : ℕ} {A Ξ : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace Ξ]

/-- **Coarse weight `a/2` given the history through the inner hit.**  The coupling is of the block
law `iid ν m` (the restarted marked walk from the state at the hit) with Brownian motion; by
`stoppedSuffixLaw` the same bound holds conditionally on the observed history. -/
theorem coarse_continuation_atom (ν : Measure A) [IsProbabilityMeasure ν] {N m : ℕ}
    (τ : (Fin N → A) → ℕ) (stop : ProposalStoppingRule τ) (w₀ : Fin N → A)
    (fit : τ w₀ + m ≤ N) (hpos : (iid ν N) (histAtom τ w₀) ≠ 0)
    (P : Measure Ξ) (π : Measure ((Fin m → A) × Ξ)) [IsProbabilityMeasure π]
    (walk : MeasurePreserving Prod.fst π (iid ν m)) (bm : MeasurePreserving Prod.snd π P)
    (Y : (Fin m → A) → ℕ → Ed d) (intr : (Fin m → A) → ℕ∞) (bp : Ξ → ℝ → Ed d)
    (Hc : Set (Ed d)) (l R t err osc a : ℝ) (hl : 0 ≤ l) (ht : 1 ≤ t)
    (hmar1 : 1.85 * R + err ≤ 1.9 * R) (herr : err ≤ l) (hmar2 : 0.8 * R + osc + err ≤ R)
    (F : Set ((Fin m → A) × Ξ)) (O : Set Ξ) (mO : MeasurableSet O)
    (mB : MeasurableSet {w | CoarseBM bp Hc l R t w})
    (trk : ∀ p : (Fin m → A) × Ξ, p ∉ F → ∀ j ≤ ⌊t⌋₊, (j : ℕ∞) < intr p.1 →
      dist (Y p.1 j) (bp p.2 j) ≤ err)
    (hosc : ∀ w ∉ O, ∀ (j : ℕ) (s : ℝ), (j : ℝ) - 1 ≤ s → s ≤ j →
      dist (bp w s) (bp w j) ≤ osc)
    (hP : a ≤ P.real {w | CoarseBM bp Hc l R t w})
    (hfail : π.real F + P.real O ≤ a / 2) :
    a / 2 ≤ (cond (iid ν N) (histAtom τ w₀)).real
      (proposalSuffix (τ w₀) m fit ⁻¹' {v | CoarseWalk Y intr Hc l R ⌊t⌋₊ v}) :=
  atom_lower ν τ stop w₀ fit hpos _ (a / 2)
    (coarse_weight (iid ν m) P π walk bm Y intr bp Hc l R t err osc a hl ht hmar1 herr hmar2
      F O mO mB trk hosc hP hfail)

/-- **First fine leg given the history through the inner hit** (weight `a/2`): interruption before
a return to `U_5`, or a good leg end. -/
theorem fine_leg1_atom (ν : Measure A) [IsProbabilityMeasure ν] {N n1 : ℕ}
    (τ : (Fin N → A) → ℕ) (stop : ProposalStoppingRule τ) (w₀ : Fin N → A)
    (fit : τ w₀ + n1 ≤ N) (hpos : (iid ν N) (histAtom τ w₀) ≠ 0)
    (P : Measure Ξ) (π : Measure ((Fin n1 → A) × Ξ)) [IsProbabilityMeasure π]
    (walk : MeasurePreserving Prod.fst π (iid ν n1)) (bm : MeasurePreserving Prod.snd π P)
    (Y : (Fin n1 → A) → ℕ → Ed d) (intr : (Fin n1 → A) → ℕ∞) (bp : Ξ → ℝ → Ed d)
    (Hc : Set (Ed d)) (l R t ξ D₁ err a : ℝ) (herr : err ≤ l) (hD : 1 < D₁) (hl0 : 0 < l)
    (F : Set ((Fin n1 → A) × Ξ)) (mB : MeasurableSet {w | Leg1BM bp Hc l R t ξ D₁ err n1 w})
    (trk : ∀ p : (Fin n1 → A) × Ξ, p ∉ F → ∀ j ≤ n1, (j : ℕ∞) < intr p.1 →
      dist (Y p.1 j) (bp p.2 j) ≤ err)
    (hP : a ≤ P.real {w | Leg1BM bp Hc l R t ξ D₁ err n1 w})
    (hfail : π.real F ≤ a / 2) :
    a / 2 ≤ (cond (iid ν N) (histAtom τ w₀)).real
      (proposalSuffix (τ w₀) n1 fit ⁻¹'
        {v | Gint Y intr Hc l n1 v ∨ Gend Y intr Hc l R t ξ D₁ n1 v}) :=
  atom_lower ν τ stop w₀ fit hpos _ (a / 2)
    (leg1_weight (iid ν n1) P π walk bm Y intr bp Hc l R t ξ D₁ err a n1 herr hD hl0 F mB trk hP
      hfail)

/-- **Second fine leg given the history through the end of the first leg** (weight `p_δ/2`):
the wide tube, the hole-hit cost and the early-exit cost, for the restarted marked walk. -/
theorem fine_class_atom (ν : Measure A) [IsProbabilityMeasure ν] {N m : ℕ}
    (τ : (Fin N → A) → ℕ) (stop : ProposalStoppingRule τ) (w₀ : Fin N → A)
    (fit : τ w₀ + m ≤ N) (hpos : (iid ν N) (histAtom τ w₀) ≠ 0)
    (P : Measure Ξ) (π : Measure ((Fin m → A) × Ξ)) [IsProbabilityMeasure π]
    (walk : MeasurePreserving Prod.fst π (iid ν m)) (bm : MeasurePreserving Prod.snd π P)
    (Tube Hole Early W : Set (Fin m → A)) (mTube : MeasurableSet Tube) (TB O : Set Ξ)
    (mTB : MeasurableSet TB) (mO : MeasurableSet O) (F : Set ((Fin m → A) × Ξ))
    (pδ H₀ e₁ e₂ e₃ : ℝ) (hP : pδ ≤ P.real TB) (hfail : π.real F + P.real O ≤ e₂)
    (key : ∀ p : (Fin m → A) × Ξ, p ∉ F → p.2 ∉ O → p.2 ∈ TB → p.1 ∈ Tube)
    (hhole : (iid ν m).real Hole ≤ H₀ + e₁) (hearly : (iid ν m).real Early ≤ e₃)
    (hW : Tube ⊆ W ∪ (Hole ∪ Early)) (hH₀ : H₀ < pδ / 4) (he : e₁ + e₂ + e₃ ≤ pδ / 4) :
    pδ / 2 ≤ (cond (iid ν N) (histAtom τ w₀)).real (proposalSuffix (τ w₀) m fit ⁻¹' W) :=
  atom_lower ν τ stop w₀ fit hpos _ (pδ / 2)
    (class_bound (iid ν m) P π walk bm Tube Hole Early W mTube TB O mTB mO F pδ H₀ e₁ e₂ e₃ hP
      hfail key hhole hearly hW hH₀ he)

/-- **Fine weight `p_δ a / 4` given the history through the inner hit.**  `E` is an atom of that
history; `C i` are the atoms of the history through the end of the first leg that lie in `E` and
satisfy the good-end alternative; `Gi` is the event of interruption before a return; `W` is the
event of interruption or of earning the visits.  The first leg has conditional probability at
least `a/2` (`fine_leg1_atom`) and each class at least `p_δ/2` (`fine_class_atom` with
`cond_event_real`). -/
theorem fine_continuation_atom {ι : Type*} [Countable ι] {N : ℕ}
    (μ : Measure (Fin N → A)) [IsProbabilityMeasure μ] {E : Set (Fin N → A)} (hE : μ E ≠ 0)
    (C : ι → Set (Fin N → A)) (hdisj : Pairwise (Function.onFun Disjoint C))
    (hsub : ∀ i, C i ⊆ E) (Gi W : Set (Fin N → A)) (hdisjG : Disjoint Gi (⋃ i, C i))
    (hGiW : Gi ⊆ W) (pδ a : ℝ) (hp0 : 0 ≤ pδ) (hp1 : pδ ≤ 1)
    (hleg : a / 2 ≤ (cond μ E).real (Gi ∪ ⋃ i, C i))
    (hcls : ∀ i, μ (C i) ≠ 0 → pδ / 2 ≤ (cond μ (C i)).real W) :
    pδ / 2 * (a / 2) ≤ (cond μ E).real W := by
  have mE : MeasurableSet E := (Set.to_countable E).measurableSet
  have mW : MeasurableSet W := (Set.to_countable W).measurableSet
  have mC : ∀ i, MeasurableSet (C i) := fun i => (Set.to_countable _).measurableSet
  have mU : MeasurableSet (⋃ i, C i) := MeasurableSet.iUnion mC
  haveI : IsProbabilityMeasure (cond μ E) := cond_isProbabilityMeasure hE
  have hm := mix_atoms μ mE hE C mC hdisj hsub W mW (pδ / 2) (by linarith) hcls
  have hsub' : Gi ∪ ((⋃ i, C i) ∩ W) ⊆ W := Set.union_subset hGiW Set.inter_subset_right
  have hdis2 : Disjoint Gi ((⋃ i, C i) ∩ W) := hdisjG.mono_right Set.inter_subset_left
  have h1 : (cond μ E).real Gi + (cond μ E).real ((⋃ i, C i) ∩ W) ≤ (cond μ E).real W := by
    rw [← measureReal_union hdis2 (mU.inter mW)]
    exact measureReal_mono hsub'
  have h2 : (cond μ E).real (Gi ∪ ⋃ i, C i) =
      (cond μ E).real Gi + (cond μ E).real (⋃ i, C i) := measureReal_union hdisjG mU
  have hx0 : 0 ≤ (cond μ E).real Gi := measureReal_nonneg
  rw [h2] at hleg
  have h3 : pδ / 2 * (cond μ E).real Gi ≤ (cond μ E).real Gi := by nlinarith
  have h4 : pδ / 2 * (a / 2) ≤
      pδ / 2 * ((cond μ E).real Gi + (cond μ E).real (⋃ i, C i)) :=
    mul_le_mul_of_nonneg_left hleg (by linarith)
  nlinarith

end Continuation

#print axioms ORRW.InnerHitContinuation.coupling_lower
#print axioms ORRW.InnerHitContinuation.visits_ge
#print axioms ORRW.InnerHitContinuation.coarse_weight
#print axioms ORRW.InnerHitContinuation.leg1_weight
#print axioms ORRW.InnerHitContinuation.class_bound
#print axioms ORRW.InnerHitContinuation.fine_weight
#print axioms ORRW.InnerHitContinuation.mix_atoms
#print axioms ORRW.InnerHitContinuation.run_split
#print axioms ORRW.InnerHitContinuation.position_after
#print axioms ORRW.InnerHitContinuation.cond_suffix_real
#print axioms ORRW.InnerHitContinuation.coarse_continuation_atom
#print axioms ORRW.InnerHitContinuation.fine_leg1_atom
#print axioms ORRW.InnerHitContinuation.fine_class_atom
#print axioms ORRW.InnerHitContinuation.fine_continuation_atom
#print axioms ORRW.InnerHitContinuation.InnerHit.success_moment
#print axioms ORRW.InnerHitContinuation.momentBounds_of_innerHit

end ORRW.InnerHitContinuation
