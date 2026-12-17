import TangentGeometry
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation

namespace Tangent
variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]

/-- Discrete robust tube, with an open parent ball and an excluded final tick. -/
structure Shadow (region : Set (Cell d)) (holes : Set (Cell d)) (ell R err reward : ℝ)
    (Z : ℕ → Cell d) (m : ℕ) : Prop where
  clear : ∀ k < m, ∀ y, dist y (Z k) ≤ err → y ∈ region ∧ avoidsAt holes (5*ell) y
  count : reward ≤ (((Finset.range m).filter (fun k => ‖Z k‖+err < R)).card:ℝ)

theorem shadow_transfer {region : Set (Cell d)} {holes : Set (Cell d)}
    {ell R reward : ℝ} {m s len : ℕ} (fit : len ≤ m)
    (β : OccupationBrownian d Ξ) (Y : Ω → ℕ → Cell d) (T : Ω → ℕ) (v : Ω) (w : Ξ)
    (track : tracksUntil β Y T region s m v w)
    (good : Shadow region holes ell R ((m:ℝ)^(0.492:ℝ)) reward
      (fun k => Y v s + β.path k w) len) :
    (∀ k < len, s+k < T v → avoidsAt holes (5*ell) (Y v (s+k))) ∧
      (s+len ≤ T v → reward ≤ (((Finset.range len).filter
        (fun k => ‖Y v (s+k)‖ < R)).card:ℝ)) := by
  have ok (k : ℕ) (hk : k < len) (alive : s+k < T v) :
      Y v (s+k) ∈ region ∧ avoidsAt holes (5*ell) (Y v (s+k)) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      exact good.clear k hk _ (track k (hk.le.trans fit) alive.le
        (fun i hi => (ih i hi (hi.trans hk) (by omega)).1))
  refine ⟨fun k h a => (ok k h a).2,?_⟩
  intro live
  apply good.count.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro k hk
  obtain ⟨mem,margin⟩ := Finset.mem_filter.mp hk
  have small := Finset.mem_range.mp mem
  have close := track k (small.le.trans fit) (by omega)
    (fun i hi => (ok i (hi.trans small) (by omega)).1)
  exact Finset.mem_filter.mpr ⟨mem,(walk_norm_le close le_rfl).trans_lt margin⟩

omit [MeasurableSpace Ξ] in
theorem coarse_shadow {R ell t err osc reward : ℝ} {holes : Set (Cell d)}
    {region : Set (Cell d)} (β : Ξ → ℝ → Cell d) (w : Ξ)
    (ht : 1 ≤ t) (hp : 0 < ell) (he : err ≤ ell)
    (mar : 1.85*R+err ≤ 1.9*R) (interior : 0.8*R+osc+err < R)
    (price : reward ≤ R^2/25-2)
    (inside : ∀ y, ‖y‖ ≤ 1.9*R → avoidsAt holes (5*ell) y → y ∈ region)
    (event : CoarseBM β holes ell R t w)
    (oscill : ∀ j : ℕ, ∀ s : ℝ, (j:ℝ)-1 ≤ s → s ≤ j → dist (β w s) (β w j) ≤ osc) :
    Shadow region holes ell R err reward (fun j => β w j) ⌊t⌋₊ := by
  constructor
  · intro k hk y close
    have seg := event.1 k ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr hk.le).trans
      (Nat.floor_le (by linarith))⟩
    have clear : avoidsAt holes (5*ell) y := by
      intro z hz
      linarith [avoid_margin close (seg.2 z hz)]
    exact ⟨inside y (walk_norm_le close (by linarith [seg.1])) clear,clear⟩
  · let pay := fun j : ℕ => ‖β w j‖ + err < R
    have h := visits_ge t (R^2/25) ht
      {s | s ∈ Set.Icc (0:ℝ) t ∧ ‖β w s‖ ≤ 0.8*R} (fun _ hs => hs.1) event.2 pay (by
        intro s hs j _ _ q
        have c := oscill j s q.1 q.2
        rw [dist_comm] at c
        have a := walk_norm_le c le_rfl
        unfold pay
        linarith [hs.2])
    let paid := (Finset.range ⌊t⌋₊).filter pay
    have sub : (Finset.Icc 1 ⌊t⌋₊).filter pay ⊆ insert ⌊t⌋₊ paid := by
      intro k hk
      obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hk
      rcases (Finset.mem_Icc.mp mem).2.lt_or_eq with lt|eq
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,yes⟩)
      · exact Finset.mem_insert.mpr (Or.inl eq)
    have card : (((Finset.Icc 1 ⌊t⌋₊).filter pay).card:ℝ) ≤ paid.card + (1:ℝ) :=
      by exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
    change reward ≤ (paid.card:ℝ)
    linarith
end Tangent
end ORRW.Theorem11.Coupling.OuterEntrance

