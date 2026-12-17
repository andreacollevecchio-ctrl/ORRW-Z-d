import ChronologicalOccupation
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
namespace OuterEntrance
variable {d : ℕ}

/-- Choose poles inside the tested ball. This avoids a loss in the entrance
margin when the smoothing radius is large. -/
theorem interior_poles (R : ℕ) (hR : (5:ℝ) ≤ R) (u b : ℝ)
    (hu : 0 ≤ u) (hi : u ≤ 2*R) (hb : 1 ≤ b) :
    ∃ S : Finset (Cell d), (S.card:ℝ) ≤ (R:ℝ)^((2*d:ℕ):ℝ) ∧
      (∀ p ∈ S, ‖p‖ ≤ u) ∧ ∀ z : Cell d, ‖z‖ ≤ u → ∃ p ∈ S, dist z p ≤ b := by
  let ok := fun S : Finset (Cell d) => (∀ p ∈ S, ‖p‖ ≤ u) ∧
    (↑S : Set (Cell d)).Pairwise (fun p q => b ≤ dist p q)
  have bound (S) (h : ok S) : S.card ≤ R^(2*d) := by
    have count := packing_count S 0 u b (by linarith) hu
      (fun _ ha _ hb hne => h.2 ha hb hne)
      (fun p hp => by rw [dist_zero_right]; exact h.1 p hp)
    have two : 2*u/b ≤ 2*u := div_le_self (by linarith) hb
    have pow : 1+2*u/b ≤ (R:ℝ)^2 := by nlinarith
    have result := count.trans (pow_le_pow_left₀ (by positivity) pow d)
    rw [← pow_mul] at result
    exact_mod_cast result
  let sizes := (Finset.range (R^(2*d)+1)).filter (fun n => ∃ S, ok S ∧ S.card = n)
  have mem (S) (h : ok S) : S.card ∈ sizes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound S h)),S,h,rfl⟩
  have ne : sizes.Nonempty := ⟨_,mem ∅ (by simp [ok])⟩
  obtain ⟨S,h,eq⟩ := (Finset.mem_filter.mp (sizes.max'_mem ne)).2
  refine ⟨S,by rw [Real.rpow_natCast]; exact_mod_cast bound S h,h.1,?_⟩
  intro z hz
  by_contra! far
  have new : z ∉ S := fun hs => by have := far z hs; rw [dist_self] at this; linarith
  have more : ok (insert z S) := by
    constructor
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact hz
      · exact h.1 p hp
    · intro p hp q hq diff
      rcases Finset.mem_insert.mp hp with a|a <;> rcases Finset.mem_insert.mp hq with b|b
      · exact (diff (a.trans b.symm)).elim
      · rw [a]; exact (far _ b).le
      · rw [b,dist_comm]; exact (far _ a).le
      · exact h.2 a b diff
  have mx : (insert z S).card ≤ sizes.max' ne := Finset.le_max' sizes _ (mem _ more)
  rw [Finset.card_insert_of_not_mem new,← eq] at mx
  omega

/-- Coefficients are fixed before the parent scale, policy, and sampled word. -/
noncomputable def resetCost (ξ : ℝ) := 2+Real.log (18/ξ)
noncomputable def trialLambda (κ : ℝ) := min 1 κ / 8
noncomputable def excursionCost (Cv A κ : ℝ) :=
  (trialLambda κ * (Cv+1+2) + (A+1)) / (trialLambda κ * κ/2)
noncomputable def blockCost (d : ℕ) (Cv A κ ξ : ℝ) :=
  (trialLambda κ * (6 + resetCost ξ * (excursionCost Cv A κ + 2)) +
    (A + ((2*d:ℕ):ℝ) + 1)) / (trialLambda κ * κ/2)

set_option maxHeartbeats 800000 in
theorem calibrated_poles (F : FineData d) (a A Cv κ : ℝ) (ha : 0 ≤ a)
    (hA : 0 ≤ A) (hv : 0 ≤ Cv) (hk : 0 < κ)
    (large : (5:ℝ) ≤ F.sc.R) (lg : 1 ≤ Real.log F.sc.R)
    (scale : 1 ≤ F.sc.D*F.sc.r ∧ F.sc.D*F.sc.r ≤ F.sc.R)
    (inner : 0 ≤ F.sc.t-F.sc.ξ/2) (outer : F.sc.t ≤ 2)
    (hx : 0 < F.sc.ξ) (hx1 : F.sc.ξ ≤ 1) (hab : 1 ≤ a*(F.sc.D*F.sc.r)^2) :
    ∃ poles : Finset (Cell d), (∀ p ∈ poles, ‖p‖ ≤ (F.sc.t-F.sc.ξ/2)*F.sc.R) ∧
      LemmaScalars F.sc.r F.sc.R F.sc.t F.sc.ξ F.sc.L F.sc.D a A (Cv+1) 6
        (resetCost F.sc.ξ) κ (trialLambda κ) (excursionCost Cv A κ)
        (blockCost d Cv A κ F.sc.ξ) ((2*d:ℕ):ℝ) poles := by
  obtain ⟨S,card,near,net⟩ := interior_poles (d:=d) F.sc.R large
    ((F.sc.t-F.sc.ξ/2)*F.sc.R) _ (mul_nonneg inner (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) scale.1
  have cost : 0 ≤ resetCost F.sc.ξ := add_nonneg (by norm_num)
    (Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith)))
  have lp : 0 < trialLambda κ := by unfold trialLambda; positivity
  have den := (show 0 < trialLambda κ * κ/2 by positivity)
  have ep : 0 ≤ excursionCost Cv A κ := by unfold excursionCost; positivity
  have bp : 0 ≤ blockCost d Cv A κ F.sc.ξ := by unfold blockCost; positivity
  have two : 2 ≤ F.sc.R := by exact_mod_cast (show (2:ℝ) ≤ F.sc.R by linarith)
  refine ⟨S,near,two,lg,scale,inner,outer,by linarith,ha,hab,by linarith,cost,hk,lp,
    ?_,?_,ep,bp,?_,?_,card,net⟩
  · unfold trialLambda
    linarith [min_le_left (1:ℝ) κ]
  · unfold trialLambda
    linarith [min_le_right (1:ℝ) κ]
  · unfold excursionCost
    rw [mul_div_cancel₀ _ den.ne']
  · unfold blockCost
    rw [mul_div_cancel₀ _ den.ne']

end OuterEntrance
end ORRW.Theorem11.Coupling
