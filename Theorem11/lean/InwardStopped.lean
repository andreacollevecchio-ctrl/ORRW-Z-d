/-
  Task 76, part 2.  The discrete stopped expectation, by finite-time induction.


  Let `X_i = x + B_i` (integer ticks), `A` a measurable set and `F` continuous with values in
  `[0,1]` such that `F y ≤ E F(y + (B_{n+1} - B_n))` for every `y ∈ A` and every `n`.
  With `alive n = {∀ i < n, X_i ∈ A}` and `stop i = alive i ∩ {X_i ∉ A}`:

      F x ≤ ∫_{alive m} F(X_m) + Σ_{i<m} ∫_{stop i} F(X_i)        (`ihit_stopped_lower`).

  No optional stopping theorem is used.  The induction step (`ihit_key_step`) is
  `∫_{alive (n+1)} F(X_n) ≤ ∫_{alive (n+1)} F(X_{n+1})`: `alive (n+1)` depends only on the
  past path `(B_0, …, B_n)`, which is independent of `B_{n+1} - B_n` (`indep_past_block`);
  Tonelli on the product law and the one-step hypothesis at `y = X_n ∈ A` give the bound.
  Everything is in `ℝ≥0∞`, so no integrability side conditions arise in the induction.
-/
import InwardSubharmonic

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation

section Stopped

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- No exit from `A` before tick `n`. -/
def ihitAlive (B : OccupationBrownian d Ξ) (x : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : Set Ξ :=
  {b | ∀ i < n, x + B.path (i : ℝ) b ∈ A}

/-- First exit from `A` exactly at tick `i`. -/
def ihitStop (B : OccupationBrownian d Ξ) (x : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) (i : ℕ) : Set Ξ :=
  ihitAlive B x A i ∩ {b | x + B.path (i : ℝ) b ∉ A}

theorem measurableSet_ihitAlive (B : OccupationBrownian d Ξ) (x : EuclideanSpace ℝ (Fin d))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (ihitAlive B x A n) := by
  unfold ihitAlive
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (measurable_const.add (B.measurablePath _)) hA

theorem measurableSet_ihitStop (B : OccupationBrownian d Ξ) (x : EuclideanSpace ℝ (Fin d))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (i : ℕ) :
    MeasurableSet (ihitStop B x A i) :=
  (measurableSet_ihitAlive B x hA i).inter
    ((measurable_const.add (B.measurablePath _)) hA).compl

theorem ihitAlive_zero (B : OccupationBrownian d Ξ) (x : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : ihitAlive B x A 0 = univ := by
  ext b
  simp only [ihitAlive, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  intro i hi
  exact absurd hi (Nat.not_lt_zero i)

/-- `alive n` splits into `alive (n+1)` and `stop n`. -/
theorem ihitAlive_split (B : OccupationBrownian d Ξ) (x : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    ihitAlive B x A n = ihitAlive B x A (n + 1) ∪ ihitStop B x A n ∧
      Disjoint (ihitAlive B x A (n + 1)) (ihitStop B x A n) := by
  constructor
  · ext b
    constructor
    · intro h
      by_cases hn : x + B.path (n : ℝ) b ∈ A
      · refine Or.inl ?_
        intro i hi
        rcases Nat.lt_or_ge i n with lt | ge
        · exact h i lt
        · have eq : i = n := by omega
          rw [eq]
          exact hn
      · exact Or.inr ⟨h, hn⟩
    · rintro (h | ⟨h, _⟩)
      · intro i hi
        exact h i (Nat.lt_succ_of_lt hi)
      · exact h
  · rw [Set.disjoint_left]
    intro b h1 h2
    exact h2.2 (h1 n (Nat.lt_succ_self n))

set_option maxHeartbeats 1000000 in
/-- **The induction step.** -/
theorem ihit_key_step (B : OccupationBrownian d Ξ) (x : EuclideanSpace ℝ (Fin d))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (hF : Continuous F) (F0 : ∀ y, 0 ≤ F y)
    (F1 : ∀ y, F y ≤ 1)
    (sub : ∀ n, ∀ y ∈ A, F y ≤ ∫ b, F (y + (B.path ((n + 1 : ℕ) : ℝ) b - B.path (n : ℝ) b)) ∂B.law)
    (n : ℕ) :
    ∫⁻ b in ihitAlive B x A (n + 1), ENNReal.ofReal (F (x + B.path (n : ℝ) b)) ∂B.law ≤
      ∫⁻ b in ihitAlive B x A (n + 1), ENNReal.ofReal (F (x + B.path ((n + 1 : ℕ) : ℝ) b)) ∂B.law := by
  haveI := B.probability
  let P : Ξ → (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) := fun b j => B.path ((j.val : ℕ) : ℝ) b
  let W : Ξ → EuclideanSpace ℝ (Fin d) := fun b => B.path ((n + 1 : ℕ) : ℝ) b - B.path (n : ℝ) b
  have hP : Measurable P := measurable_pi_lambda _ fun _ => B.measurablePath _
  have hW : Measurable W := (B.measurablePath _).sub (B.measurablePath _)
  have hind : IndepFun P W B.law :=
    (indep_past_block B n 1).comp measurable_id (measurable_pi_apply (Fin.last 1))
  have hG : MeasurableSet {p : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ∀ j, x + p j ∈ A} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => (measurable_const.add (measurable_pi_apply j)) hA
  have hset : ihitAlive B x A (n + 1) =
      P ⁻¹' {p : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ∀ j, x + p j ∈ A} := by
    ext b
    constructor
    · intro h j
      exact h j.val j.isLt
    · intro h i hi
      exact h ⟨i, hi⟩
  have eX : ∀ b, x + B.path ((n + 1 : ℕ) : ℝ) b = x + P b (Fin.last n) + W b := by
    intro b
    show x + B.path ((n + 1 : ℕ) : ℝ) b =
      x + B.path (n : ℝ) b + (B.path ((n + 1 : ℕ) : ℝ) b - B.path (n : ℝ) b)
    abel
  have mf1 : Measurable (fun p : Fin (n + 1) → EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (F (x + p (Fin.last n)))) :=
    ENNReal.measurable_ofReal.comp (hF.measurable.comp (measurable_const.add (measurable_pi_apply _)))
  have mf2 : Measurable (fun q : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (F (x + q.1 (Fin.last n) + q.2))) :=
    ENNReal.measurable_ofReal.comp (hF.measurable.comp
      ((measurable_const.add ((measurable_pi_apply _).comp measurable_fst)).add measurable_snd))
  have lhs : ∫⁻ b in P ⁻¹' {p : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ∀ j, x + p j ∈ A},
      ENNReal.ofReal (F (x + B.path (n : ℝ) b)) ∂B.law =
      ∫⁻ p in {p : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ∀ j, x + p j ∈ A},
        ENNReal.ofReal (F (x + p (Fin.last n))) ∂(B.law.map P) :=
    (setLIntegral_map hG mf1 hP).symm
  have hs : (fun b => (P b, W b)) ⁻¹'
      ({p : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ∀ j, x + p j ∈ A} ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin d)))) =
      P ⁻¹' {p : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ∀ j, x + p j ∈ A} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
  have rhs : ∫⁻ b in P ⁻¹' {p : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ∀ j, x + p j ∈ A},
      ENNReal.ofReal (F (x + B.path ((n + 1 : ℕ) : ℝ) b)) ∂B.law =
      ∫⁻ q in {p : Fin (n + 1) → EuclideanSpace ℝ (Fin d) | ∀ j, x + p j ∈ A} ×ˢ
          (univ : Set (EuclideanSpace ℝ (Fin d))),
        ENNReal.ofReal (F (x + q.1 (Fin.last n) + q.2)) ∂(B.law.map (fun b => (P b, W b))) := by
    rw [setLIntegral_map (hG.prod MeasurableSet.univ) mf2 (hP.prodMk hW), hs]
    congr 1
    funext b
    show ENNReal.ofReal (F (x + B.path ((n + 1 : ℕ) : ℝ) b)) =
      ENNReal.ofReal (F (x + P b (Fin.last n) + W b))
    rw [eX b]
  have hmap : B.law.map (fun b => (P b, W b)) = (B.law.map P).prod (B.law.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable hW.aemeasurable).1 hind
  rw [hset, lhs, rhs, hmap, setLIntegral_prod _ mf2.aemeasurable, Measure.restrict_univ]
  refine lintegral_mono_ae ((ae_restrict_mem hG).mono fun p hp => ?_)
  show ENNReal.ofReal (F (x + p (Fin.last n))) ≤
    ∫⁻ w, ENNReal.ofReal (F (x + p (Fin.last n) + w)) ∂(B.law.map W)
  have hy : x + p (Fin.last n) ∈ A := hp (Fin.last n)
  have iW : Integrable (fun b => F (x + p (Fin.last n) + W b)) B.law :=
    Integrable.of_mem_Icc 0 1 (hF.measurable.comp (measurable_const.add hW)).aemeasurable
      (ae_of_all _ fun b => ⟨F0 _, F1 _⟩)
  have mw : Measurable (fun w => ENNReal.ofReal (F (x + p (Fin.last n) + w))) :=
    ENNReal.measurable_ofReal.comp (hF.measurable.comp (measurable_const.add measurable_id))
  rw [lintegral_map mw hW, ← ofReal_integral_eq_lintegral_ofReal iW (ae_of_all _ fun b => F0 _)]
  exact ENNReal.ofReal_le_ofReal (sub n _ hy)

/-- **Stopped expectation by finite-time induction.** -/
theorem ihit_stopped_lower (B : OccupationBrownian d Ξ) (x : EuclideanSpace ℝ (Fin d))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (hF : Continuous F) (F0 : ∀ y, 0 ≤ F y)
    (F1 : ∀ y, F y ≤ 1)
    (sub : ∀ n, ∀ y ∈ A, F y ≤ ∫ b, F (y + (B.path ((n + 1 : ℕ) : ℝ) b - B.path (n : ℝ) b)) ∂B.law)
    (m : ℕ) :
    ENNReal.ofReal (F x) ≤
      ∫⁻ b in ihitAlive B x A m, ENNReal.ofReal (F (x + B.path (m : ℝ) b)) ∂B.law +
        ∑ i ∈ Finset.range m,
          ∫⁻ b in ihitStop B x A i, ENNReal.ofReal (F (x + B.path (i : ℝ) b)) ∂B.law := by
  haveI := B.probability
  induction m with
  | zero =>
    rw [ihitAlive_zero, Measure.restrict_univ, Finset.range_zero, Finset.sum_empty, add_zero]
    have e : ∀ b, x + B.path ((0 : ℕ) : ℝ) b = x := fun b => by
      rw [Nat.cast_zero, B.zero, add_zero]
    simp only [e, lintegral_const, measure_univ, mul_one, le_refl]
  | succ n ih =>
    obtain ⟨split, disj⟩ := ihitAlive_split B x A n
    have hsplit : ∫⁻ b in ihitAlive B x A n, ENNReal.ofReal (F (x + B.path (n : ℝ) b)) ∂B.law =
        ∫⁻ b in ihitAlive B x A (n + 1), ENNReal.ofReal (F (x + B.path (n : ℝ) b)) ∂B.law +
          ∫⁻ b in ihitStop B x A n, ENNReal.ofReal (F (x + B.path (n : ℝ) b)) ∂B.law := by
      rw [split]
      exact lintegral_union (measurableSet_ihitStop B x hA n) disj
    have step := ihit_key_step B x hA F hF F0 F1 sub n
    calc ENNReal.ofReal (F x)
        ≤ ∫⁻ b in ihitAlive B x A n, ENNReal.ofReal (F (x + B.path (n : ℝ) b)) ∂B.law +
          ∑ i ∈ Finset.range n,
            ∫⁻ b in ihitStop B x A i, ENNReal.ofReal (F (x + B.path (i : ℝ) b)) ∂B.law := ih
      _ = ∫⁻ b in ihitAlive B x A (n + 1), ENNReal.ofReal (F (x + B.path (n : ℝ) b)) ∂B.law +
          (∫⁻ b in ihitStop B x A n, ENNReal.ofReal (F (x + B.path (n : ℝ) b)) ∂B.law +
          ∑ i ∈ Finset.range n,
            ∫⁻ b in ihitStop B x A i, ENNReal.ofReal (F (x + B.path (i : ℝ) b)) ∂B.law) := by
          rw [hsplit, add_assoc]
      _ ≤ ∫⁻ b in ihitAlive B x A (n + 1),
            ENNReal.ofReal (F (x + B.path ((n + 1 : ℕ) : ℝ) b)) ∂B.law +
          (∫⁻ b in ihitStop B x A n, ENNReal.ofReal (F (x + B.path (n : ℝ) b)) ∂B.law +
          ∑ i ∈ Finset.range n,
            ∫⁻ b in ihitStop B x A i, ENNReal.ofReal (F (x + B.path (i : ℝ) b)) ∂B.law) :=
          add_le_add_right step _
      _ = ∫⁻ b in ihitAlive B x A (n + 1),
            ENNReal.ofReal (F (x + B.path ((n + 1 : ℕ) : ℝ) b)) ∂B.law +
          ∑ i ∈ Finset.range (n + 1),
            ∫⁻ b in ihitStop B x A i, ENNReal.ofReal (F (x + B.path (i : ℝ) b)) ∂B.law := by
          rw [Finset.sum_range_succ]
          ring

end Stopped

end ORRW.Theorem11.Coupling
