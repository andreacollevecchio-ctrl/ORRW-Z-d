import PolicyConditionalAttempt

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

/-- At the controller scales, the coefficient of log m includes the whole far part
of the retained marking. It is independent of m, R and the observed policy word. -/
theorem policy_retry_scale_weight {d R m : ℕ} (hd : 1 ≤ d) (hR : 2 ≤ R) (hm : 4 ≤ m)
    (fine : rScale d (R:ℝ) ^ 2 ≤ m) (Cv Kc K : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) :
    2 + Kc*Real.log R + (visitCap Cv R:ℝ)/((R:ℝ)/200)^2 + (K+1)*Real.log m ≤
      (2+(Kc+40000*(Cv+1))/eta d+(K+1))*Real.log m := by
  have epos := eta_pos hd
  have R2 : (2:ℝ) ≤ R := by exact_mod_cast hR
  have Rpos : (0:ℝ) < R := by linarith
  have l2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  norm_num at l2
  have l4 : 1 ≤ Real.log (4:ℝ) := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith
  have lm : 1 ≤ Real.log (m:ℝ) := l4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
  have rf : rScale d (R:ℝ) ≤ m := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans fine
  have frac : (R:ℝ)^eta d ≤ (m:ℝ) :=
    (Nat.le_ceil _).trans (show (rScale d (R:ℝ) : ℝ) ≤ m by exact_mod_cast rf)
  have logs := Real.log_le_log (Real.rpow_pos_of_pos Rpos _) frac
  rw [Real.log_rpow Rpos] at logs
  have cap := visitCap_add_one_le_excursion_budget hCv hR
  have far : (visitCap Cv R:ℝ)/((R:ℝ)/200)^2 ≤ 40000*(Cv+1)*Real.log R := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [cap]
  have weight := mul_le_mul_of_nonneg_left logs (show 0 ≤ Kc+40000*(Cv+1) by linarith)
  have bound : (Kc+40000*(Cv+1))*Real.log R ≤ (Kc+40000*(Cv+1))/eta d*Real.log m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ epos]
    linarith only [weight]
  linarith only [lm,far,bound]

/-- A positive cutoff interval at one for a fixed trial exponent and fixed costs. -/
theorem policy_retry_cutoff (W α : ℝ) (hW : 0 ≤ W) (hα : 0 < α) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ a : ℝ, a₁ ≤ a → (1-a)*W ≤ α := by
  let ε := min (1/2:ℝ) (α/(W+1))
  have denom : 0 < W+1 := by linarith
  have pos : 0 < ε := lt_min (by norm_num) (div_pos hα denom)
  have eps := (le_div_iff₀ denom).mp (min_le_right (1/2:ℝ) (α/(W+1)))
  refine ⟨1-ε,by linarith [show ε ≤ 1/2 from min_le_left _ _],by linarith,?_⟩
  intro a ha
  have cost := mul_le_mul_of_nonneg_right (by linarith : 1-a ≤ ε) hW
  dsimp only [ε] at *
  linarith only [eps,pos,cost]

variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

/-- One cutoff and one forcing constant work for every live observed retry at these scales.
The parent-ball confinement, the two readiness tests and the previous Green estimate are inputs. -/
theorem policy_retry_one_attempt (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (J : ℝ) (hnJ : 0 ≤ J) (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ J)
    (h : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (Cv Kc K Cg α : ℝ) (hCv : 0 ≤ Cv) (hKc : 0 ≤ Kc) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) (hα : 0 < α) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ (i : I) (R N m : ℕ) (c : Cell d) (count : ℕ) (lat : Set (Cell d)),
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (P : CoverPolicy T i R N c C) (p : List (Rows I L))
      (start kill : (Fin m → Rows I L) → ℕ) (w : Fin m → Rows I L),
    let s := (policyAt P p).1
    let q := (List.ofFn w).take (start w)
    let x := policyAt P (p++q)
    let law := words (tickLaw I L a ha) m
    let atom := stoppedProposalHistory start ⁻¹' {stoppedProposalHistory start w}
    let force := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    2 ≤ R → 4 ≤ m → rScale d (R:ℝ)^2 ≤ m → GreenBound T a ha Cg (m-1) →
    ProposalStoppingRule start → (∀ v, start v ≤ m) → (∀ v, kill v ≤ m) → start w < kill w →
    (∀ v t, t < kill v → (run T s ((List.ofFn v).take t)).1 ∈ Metric.ball c R) →
    Relaxed C (x.2++[x.1]) x.2.length → (¬ cpConc C x.2) → spliceReady T s.2.1 m K q →
    law atom ≠ 0 → 0 < force ∧ force * Real.exp (-(α*Real.log m)) ≤
      (ProbabilityTheory.cond law atom).real (successfulAttempt T s G.label h start kill) := by
  let Z := (3*(1+J)^2)^h
  let B := 2+(Kc+40000*(Cv+1))/eta d+(K+1)
  have Z0 : 0 ≤ Z := by dsimp [Z]; positivity
  have B0 : 0 ≤ B := by dsimp [B]; have := eta_pos hd; positivity
  obtain ⟨a₁,half,lt,cut⟩ := policy_retry_cutoff (2*Cg*Z*B) α (by positivity) hα
  refine ⟨a₁,half,lt,?_⟩
  intro a ha ha₁ i R N m c count lat C P p start kill w s q x law atom force hR hm fine Gr stop hs hk live stay rel cap fresh mass
  have Rpos : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  have weak : (2:ℝ≥0∞)⁻¹ ≤ a := by
    apply (ENNReal.toReal_le_toReal (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top ha)).mp
    simpa using half.trans ha₁
  have powBound := policy_retry_scale_weight hd hR hm fine Cv Kc K hCv hKc
  have aone : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have pref : 0 ≤ 2*(1-a.toReal)*Cg*Z := by have := sub_nonneg.mpr aone; positivity
  have product := mul_le_mul_of_nonneg_left powBound pref
  have rhs := mul_le_mul_of_nonneg_right (cut a.toReal ha₁)
    (Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega)))
  apply policy_attempt_of_relaxed G noLoop a ha weak holdHalf J hnJ step i R N c C P p h m height
    start kill stop hs hk w live (Metric.ball c (R:ℝ)) (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))) (Subset.rfl) ((R:ℝ)/200) K Cg α
    (by positivity) (by change (R:ℝ)/200 < 1/100*(R:ℝ); linarith) hCg Gr stay rel cap fresh ?_ mass
  change 2*(1-a.toReal)*Cg*(Z*(2+Kc*Real.log R+(visitCap Cv R:ℝ)/((R:ℝ)/200)^2+(K+1)*Real.log m)) ≤ _
  calc
    _ ≤ (2*(1-a.toReal)*Cg*Z)*(B*Real.log m) := by simpa only [mul_assoc] using product
    _ = (1-a.toReal)*(2*Cg*Z*B)*Real.log m := by ring
    _ ≤ _ := rhs

end ORRW.Theorem11.Coupling
