import KilledEndpoint
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
local notation "V" => EuclideanSpace ℝ (Fin d)

noncomputable def endCost (d m : ℕ) (ρ : ℝ) :=
  Real.exp (1 / 2) * (ρ ^ 2 / (0.9 * (m : ℝ))) ^ ((d : ℝ) / 2)

noncomputable def exitCost (d m : ℕ) (s : ℝ) :=
  (2 * d : ℝ) * Real.exp (-((5 / (11 * d)) * (s ^ 2 / m)))

theorem split_exit (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    {a l : ℕ} (ha : 1 ≤ a) (hl : 1 ≤ l) {s ρ : ℝ} (hs : 0 < s) (hr : 0 < ρ) (x : V) :
    B.law.real {b | ‖B.path ((a+l : ℕ) : ℝ) b - x‖ ≤ ρ} ≤
    B.law.real {b | ‖B.path ((a+l : ℕ) : ℝ) b - x‖ ≤ ρ ∧
      ∀ j ≤ a+l, ‖B.path (j : ℝ) b‖ ≤ 2*s} +
      (endCost d l ρ * exitCost d a s + endCost d a ρ * exitCost d l s) := by
  haveI := B.probability
  let Z := fun b (i : Fin (a+1)) => B.path (i.val : ℝ) b
  let W := fun b (i : Fin (l+1)) => B.path ((a+i.val : ℕ) : ℝ) b - B.path (a : ℝ) b
  have mz : Measurable Z := measurable_pi_lambda _ fun _ => B.measurablePath _
  have mw : Measurable W := measurable_pi_lambda _ fun _ =>
    (B.measurablePath _).sub (B.measurablePath _)
  have hi : IndepFun Z W B.law := indep_past_block B a l
  have zl : 0 ≤ endCost d l ρ := by unfold endCost; positivity
  have za : 0 ≤ endCost d a ρ := by unfold endCost; positivity
  have e₁ := bad_block_endpoint B.law Z W _ mz mw (measurable_pi_apply (Fin.last l)) hi
    s ρ _ zl (by
      intro y
      have h := smallBall (shiftBM B a) l hl hr y
      simp only [shiftBM_path] at h
      exact h) x
  have e₂ := bad_block_endpoint B.law W Z _ mw mz (measurable_pi_apply (Fin.last a)) hi.symm
    s ρ _ za (smallBall B a ha hr) x
  have t₁ : B.law.real {b | ∀ i, ‖Z b i‖ ≤ s}ᶜ ≤ exitCost d a s := by
    apply le_trans (measureReal_mono _) (good_event_compl_le B hd a s hs)
    exact fun b h g => h (fun i => g i.val (by omega))
  have t₂ : B.law.real {b | ∀ i, ‖W b i‖ ≤ s}ᶜ ≤ exitCost d l s := by
    apply le_trans (measureReal_mono _) (block_max_good B hd a l hs)
    exact fun b h g => h (fun i => g i.val (by omega))
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add
      (e₁.trans (mul_le_mul_of_nonneg_left t₁ zl)) (e₂.trans (mul_le_mul_of_nonneg_left t₂ za))))))
  intro b hb
  have e : Z b (Fin.last a) + W b (Fin.last l) = B.path ((a+l : ℕ) : ℝ) b := by
    simp [Z, W]
  by_cases hz : ∀ i, ‖Z b i‖ ≤ s
  · by_cases hw : ∀ i, ‖W b i‖ ≤ s
    · refine Or.inl ⟨hb, ?_⟩
      intro j hj
      by_cases h : j ≤ a
      · exact (hz ⟨j, by omega⟩).trans (by linarith)
      · let k : Fin (l+1) := ⟨j-a, by omega⟩
        have ej : B.path (j : ℝ) b = Z b (Fin.last a) + W b k := by
          simp [Z, W, k, Nat.add_sub_of_le (le_of_not_ge h)]
          rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        rw [ej, two_mul]
        exact (norm_add_le _ _).trans (add_le_add (hz _) (hw _))
    · exact Or.inr (Or.inr ⟨hw, by rw [add_comm, e]; exact hb⟩)
  · exact Or.inr (Or.inl ⟨hz, by rw [e]; exact hb⟩)

end ORRW.Theorem11.Coupling
