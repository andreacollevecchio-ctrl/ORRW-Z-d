import EntranceWeightedComparison

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.JumpClock.Interleaving
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L
local notation "Stream" => ℕ → Rows I L

/-- Before the first interior departure two simulations using the same exterior stream
have identical chronological histories and identical remaining exterior rows. -/
private theorem exterior_agree {X : Type*} (g : ∀ n, Set (Unit × (Fin n → X)))
    (u v o : ℕ → X) (t : ℕ)
    (pre : ∀ s < t, ((), hist g s ((),u,o)) ∉ g s) :
    hist g t ((),u,o) = hist g t ((),v,o) ∧
      (state g t ((),u,o)).2.2.2 = (state g t ((),v,o)).2.2.2 := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    obtain ⟨hh,ho⟩ := ih (fun s hs => pre s (by omega))
    let su := state g t ((),u,o)
    let sv := state g t ((),v,o)
    have hu : su ∉ {z : ORRW.Theorem11.JumpClock.Interleaving.St Unit X t | (z.1,z.2.1) ∈ g t} := pre t (by omega)
    have hv : sv ∉ {z : ORRW.Theorem11.JumpClock.Interleaving.St Unit X t | (z.1,z.2.1) ∈ g t} := by
      change ((),hist g t ((),v,o)) ∉ g t
      rw [← hh]
      exact pre t (by omega)
    change (step g t su).2.1 = (step g t sv).2.1 ∧ (step g t su).2.2.2 = (step g t sv).2.2.2
    simp only [step, Set.piecewise_eq_of_not_mem _ _ _ hu, Set.piecewise_eq_of_not_mem _ _ _ hv,stepOut]
    change su.2.1 = sv.2.1 at hh
    change su.2.2.2 = sv.2.2.2 at ho
    rw [hh,ho]
    exact ⟨rfl,rfl⟩

/-- Membership in the stopped entrance event depends only on the exterior stream.
The first entrance is tested before reading its first interior proposal. -/
theorem entrance_exterior_transfer (T : Table (Cell d) I L) (i : I) (x : Cell d) (r : ℝ)
    (N : ℕ) (σ : (Fin N → Row) → ℕ) (stop : ProposalStoppingRule σ) (bound : ∀ w, σ w ≤ N+1)
    (u v o : Stream) :
    let g := chooseChildD T i (Metric.closedBall x r)
    hist g N ((),u,o) ∈ enterSet T i x σ r → hist g N ((),v,o) ∈ enterSet T i x σ r := by
  intro g
  let w := hist g N ((),u,o)
  let w' := hist g N ((),v,o)
  intro h
  have existsT : ∃ t, t < σ w ∧ ‖pos T i (List.ofFn w) t - x‖ ≤ r := h
  let t := Nat.find existsT
  obtain ⟨live,hit⟩ := Nat.find_spec existsT
  change t < σ w at live
  change ‖pos T i (List.ofFn w) t - x‖ ≤ r at hit
  have tN : t ≤ N := by have := bound w; omega
  have pre : ∀ s < t, ((), hist g s ((),u,o)) ∉ g s := by
    intro s hs hmem
    have bad : ‖pos T i (List.ofFn w) s - x‖ ≤ r := by
      unfold pos
      rw [show (List.ofFn w).take s = _ from hist_takeD g ((),u,o) s N (by omega)]
      exact (Metric.mem_closedBall.mp hmem : dist _ x ≤ r)
    exact Nat.find_min existsT hs ⟨by omega,bad⟩
  have eq := (exterior_agree g u v o t pre).1
  have prefixes : List.ofFn (proposalPrefix t tN w) = List.ofFn (proposalPrefix t tN w') := by
    rw [prefixList,prefixList,hist_takeD g ((),u,o) t N tN,hist_takeD g ((),v,o) t N tN,eq]
  have same : ∀ j : Fin N, j.val < t → w j = w' j :=
    fun j hj => congrFun (List.ofFn_injective prefixes) ⟨j.val,hj⟩
  refine ⟨t, ?_, ?_⟩
  · exact lt_of_not_ge (fun hle => (not_le.mpr live) ((stop_le_iff stop same).2 hle))
  · rw [← pos_norm_observed T i x t w w' same]
    exact hit

variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Integrating the conditional policy bound over exactly the exterior streams on
which entrance occurs retains the entrance probability. -/
theorem entranceWeightedController_of_childEstimateAt (ν : Measure Row) [IsProbabilityMeasure ν]
    (T : Table (Cell d) I L) (i : I) (x : Cell d) (b N : ℕ) (C : Conc (Cell d)) (Pc : ℝ)
    (σ : (Fin N → Row) → ℕ) (stop : ProposalStoppingRule σ) (bound : ∀ w, σ w ≤ N+1)
    (est : ChildEstimateAt T i ν b N x C Pc) : EntranceWeightedController T i ν x b N C Pc σ := by
  let D := Metric.closedBall x (4*(b:ℝ))
  let g := chooseChildD T i D
  let H := fun z : Stream × Stream => hist g N ((),z)
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let F := {w | BeforeCapFail (flConc C (I := I)) (cpConc C) (childTrace D (freshRecord T i N w))}
  let E := enterSet T i x σ (4*(b:ℝ))
  let q := (b:ℝ)^(-Pc)
  have q0 : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have mp : MeasurePreserving H (P.prod P) (iid ν N) := hist_mpD ν T i D N
  have boundSec (o : Stream) : P {u : Stream | H (u,o) ∈ F ∩ E} ≤
      ENNReal.ofReal q * P {u : Stream | H (u,o) ∈ E} := by
    by_cases has : ∃ u : Stream, H (u,o) ∈ E
    · obtain ⟨u,hu⟩ := has
      have allE : {v : Stream | H (v,o) ∈ E} = univ :=
        Set.eq_univ_of_forall (fun v => entrance_exterior_transfer T i x _ N σ stop bound u v o hu)
      rw [allE,measure_univ,mul_one]
      exact (measure_mono (fun _ hw => hw.1 : {u : Stream | H (u,o) ∈ F ∩ E} ⊆
        {u : Stream | H (u,o) ∈ F})).trans (child_policy_section_le ν T i N D C q est o)
    · have empty : {u : Stream | H (u,o) ∈ F ∩ E} = ∅ :=
        Set.eq_empty_of_forall_not_mem (fun u hu => has ⟨u,hu.2⟩)
      rw [empty,measure_empty]
      exact zero_le _
  have prodEq (S : Set (Fin N → Row)) : (iid ν N) S = ∫⁻ o, P {u : Stream | H (u,o) ∈ S} ∂P := by
    have ms := (Set.to_countable S).measurableSet
    rw [← mp.measure_preimage ms.nullMeasurableSet,Measure.prod_apply_symm (mp.measurable ms)]
    rfl
  have mass : (iid ν N) (F ∩ E) ≤ ENNReal.ofReal q * (iid ν N) E := by
    rw [prodEq,prodEq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono boundSec
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) mass
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal q0] at h
  exact h

/-- Entrance failure with constant one from the unweighted policy estimates at both scales. -/
theorem entrance_failure_scale_of_child_policies_uniform {F : Type*} {T : Table (Cell d) I L} (G : Geometry F T)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (J : ℝ) (J0 : 0 ≤ J)
    (step : ∀ row z, ‖(tick T row z).1 - z.1‖ ≤ J)
    (Cv Pc P : ℝ) (hCv : 0 < Cv) (hP : P + 2*(d:ℝ) + 1 ≤ Pc) (hP1 : 2*(1000+(d:ℝ)) < P)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (h : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (B K α Kc A : ℝ) (hK : 0 ≤ K) (hα : α ≤ 0.0005)
    (hBc : Kc + 40000*Cv + 1 ≤ 2*B) (hA0 : 0 ≤ A) (hAC : A ≤ Cv) :
    ∀ᶠ b : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ Cg : ℝ, 0 ≤ Cg →
      2*(1-a.toReal)*Cg*(3*(1+J)^2)^h*(B+K+3) ≤ α → GreenBound T a ha Cg (b^2-1) →
      ∀ Cf : Cell d → Conc (Cell d), (∀ u, (Cf u).S.u = u) →
      (∀ u, (Cf u).S.R = (freshB (b^2) : ℝ)) → (∀ u, (Cf u).S.h = freshh (freshB (b^2))) →
      (∀ u, (Cf u).rho = 1/100) → (∀ u, (Cf u).K + 1 ≤ K) → (∀ u, (3/4:ℝ) ≤ (Cf u).S.p) →
      (∀ u, (Cf u).M = visitCap Cv (freshB (b^2))) →
      (∀ j : I, ∀ u ∈ reachableCentres T j (b^2),
        FreshChildEstimate T j (tickLaw I L a ha) (b^2) u (Cf u) Pc) →
      ∀ Cw : Cell d → Conc (Cell d), (∀ u, (Cw u).S.u = u) → (∀ u, (Cw u).S.R = (b:ℝ)) →
      (∀ u, (Cw u).S.h = freshh b) → (∀ u, (Cw u).rho = 1/100) → (∀ u, (Cw u).K ≤ Kc) →
      (∀ u, (3/4:ℝ) ≤ (Cw u).S.p) → (∀ u, (Cw u).M = visitCap Cv b) →
      ∀ n : ℕ,
      (∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
        ChildEstimateAt T i (tickLaw I L a ha) b (M + b^2) x (Cw x) Pc) →
      EntranceFailureFam T a ha A 1 (fun i x => recordedFailure T i x (greenCap A)) n b := by
  filter_upwards [entrance_failure_scale_uniform G e lat J J0 step Cv Pc P hCv hP hP1 noLoop holdHalf h
    height B K α Kc A hK hα hBc hA0 hAC] with b stage
  intro a ha weak Cg hCg small green Cf cu cR ch cρ cK cp cM fresh Cw wu wR wh wρ wK wp wM n child
  apply stage a ha weak Cg hCg small green Cf cu cR ch cρ cK cp cM fresh Cw wu wR wh wρ wK wp wM n
  intro i x M act hM
  apply entranceWeightedController_of_childEstimateAt
  · exact proposalSigma_stop _ _ _ _ _ _ _ _
  · intro w
    exact (proposalSigma_le _ _ _ _ _ _ _ w).trans (by omega)
  · exact child i x M hM

theorem entrance_failure_scale_of_child_policies {F : Type*} {T : Table (Cell d) I L} (G : Geometry F T)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (J : ℝ) (J0 : 0 ≤ J)
    (step : ∀ row z, ‖(tick T row z).1 - z.1‖ ≤ J)
    (Cv Pc P : ℝ) (hCv : 0 < Cv) (hP : P + 2*(d:ℝ) + 1 ≤ Pc) (hP1 : 2*(1000+(d:ℝ)) < P)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (h : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (B K Cg α Kc A : ℝ) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) (hα : α ≤ 0.0005)
    (small : 2*(1-a.toReal)*Cg*(3*(1+J)^2)^h*(B+K+3) ≤ α)
    (hBc : Kc + 40000*Cv + 1 ≤ 2*B) (hA0 : 0 ≤ A) (hAC : A ≤ Cv) :
    ∀ᶠ b : ℕ in atTop, GreenBound T a ha Cg (b^2-1) →
      ∀ Cf : Cell d → Conc (Cell d), (∀ u, (Cf u).S.u = u) →
      (∀ u, (Cf u).S.R = (freshB (b^2) : ℝ)) → (∀ u, (Cf u).S.h = freshh (freshB (b^2))) →
      (∀ u, (Cf u).rho = 1/100) → (∀ u, (Cf u).K + 1 ≤ K) → (∀ u, (3/4:ℝ) ≤ (Cf u).S.p) →
      (∀ u, (Cf u).M = visitCap Cv (freshB (b^2))) →
      (∀ j : I, ∀ u ∈ reachableCentres T j (b^2),
        FreshChildEstimate T j (tickLaw I L a ha) (b^2) u (Cf u) Pc) →
      ∀ Cw : Cell d → Conc (Cell d), (∀ u, (Cw u).S.u = u) → (∀ u, (Cw u).S.R = (b:ℝ)) →
      (∀ u, (Cw u).S.h = freshh b) → (∀ u, (Cw u).rho = 1/100) → (∀ u, (Cw u).K ≤ Kc) →
      (∀ u, (3/4:ℝ) ≤ (Cw u).S.p) → (∀ u, (Cw u).M = visitCap Cv b) →
      ∀ n : ℕ,
      (∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
        ChildEstimateAt T i (tickLaw I L a ha) b (M + b^2) x (Cw x) Pc) →
      EntranceFailureFam T a ha A 1 (fun i x => recordedFailure T i x (greenCap A)) n b := by
  filter_upwards [entrance_failure_scale_of_child_policies_uniform G e lat J J0 step Cv Pc P hCv hP hP1 noLoop holdHalf h
    height B K α Kc A hK hα hBc hA0 hAC] with b hb
  exact hb a ha weak Cg hCg small

#print axioms entrance_failure_scale_of_child_policies
#print axioms entrance_exterior_transfer
#print axioms entranceWeightedController_of_childEstimateAt
end ORRW.Theorem11.Coupling
