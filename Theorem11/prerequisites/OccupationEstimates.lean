import StoppedOccupation
import MarkedGreenVisits

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Classical

namespace ORRW.Theorem11.Occupation

/-- All retained ticks, including T when it belongs to the counted region. -/
noncomputable def retainedTicks {E : Type*} (Y : ℕ → E) (T : ℕ) (region : Set E) : Finset ℕ :=
  (Finset.range (T+1)).filter (fun j => Y j ∈ region)

private theorem mem_region_of_mem_retainedTicks {E : Type*} {Y : ℕ → E} {T j : ℕ}
    {region : Set E} (hj : j ∈ retainedTicks Y T region) : Y j ∈ region := by
  unfold retainedTicks at hj
  exact (Finset.mem_filter.mp hj).2

def outsideHoles {E : Type*} [PseudoMetricSpace E] (centres : Finset E) (radius : ℝ) : Set E :=
  {x | ∀ u ∈ centres, radius < dist x u}

/-- Running pieces for a fixed pole. Skipped hole ticks carry no mass. -/
structure RunningPieces {E : Type*} [PseudoMetricSpace E] (Y : ℕ → E) (ticks : Finset ℕ)
    (z : E) (b a : ℝ) where
  count : ℕ
  part : ℕ → Finset ℕ
  centre : ℕ → E
  last : Finset ℕ
  lastSize : last.card ≤ 1
  cover : ticks ⊆ last ∪ (Finset.range count).biUnion part
  duration : ∀ i < count, ((part i).card : ℝ) ≤ a*(b^2+dist (centre i) z^2)
  displacement : ∀ i < count, ∀ j ∈ part i, dist (centre i) (Y j) ≤
    Real.sqrt (b^2+dist (centre i) z^2)/4

/-- Deterministic cancellation of consecutive log radii; only excursion
restarts can incur the additional reset charge. -/
theorem logRadiusTelescope (Z φ : ℕ → ℝ) (cut : ℕ → Prop) (n k : ℕ) (b β : ℝ)
    (β0 : 0 ≤ β) (ends : φ n - φ 0 ≤ b)
    (step : ∀ j < n, Z j ≤ φ (j+1)-φ j + if cut j then β else 0)
    (resets : ((Finset.range n).filter cut).card ≤ k) :
    (∑ j ∈ Finset.range n, Z j) ≤ b + β*k := by
  classical
  have tel (l : ℕ) : (∑ j ∈ Finset.range l, (φ (j+1)-φ j)) = φ l-φ 0 := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ, ih]; ring
  have sum := Finset.sum_le_sum (fun j hj => step j (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib, tel, ← Finset.sum_filter] at sum
  simp only [Finset.sum_const, nsmul_eq_mul] at sum
  have rk : ((((Finset.range n).filter cut).card : ℕ) : ℝ) ≤ k := by exact_mod_cast resets
  linarith only [sum, ends, mul_le_mul_of_nonneg_left rk β0]

/-- The parent cap pays for successful excursions. The extra terminal
successes cost at most two units. -/
theorem excursionCapBudget (Z V : ℕ → ℝ) (n : ℕ) (area budget : ℝ) (area0 : 0 < area)
    (paid : area * (∑ j ∈ Finset.range n, Z j) ≤ (∑ j ∈ Finset.range n, V j) + 2*area)
    (cap : (∑ j ∈ Finset.range n, V j) ≤ area * budget) :
    (∑ j ∈ Finset.range n, Z j) ≤ budget+2 := by
  by_contra! over
  have strict := mul_lt_mul_of_pos_left over area0
  nlinarith only [paid, cap, strict]

/-- Constants for n = ceil(K log R) trials. The factor 2 in the radius
condition absorbs the common excursion error and the union over poles. -/
private theorem logTail (R κ lam K U p : ℝ) (rp : 0 < R) (lr : 0 ≤ Real.log R)
    (lp : 0 < lam) (kp : 0 < κ) (choose : lam*U+p ≤ (lam*κ/2)*K)
    (b : ℝ) (budget : b ≤ U * Real.log R) :
    Real.exp (lam*b-(lam*κ/2)*(⌈K*Real.log R⌉₊:ℕ)) ≤ R^(-p) := by
  rw [Real.rpow_def_of_pos rp]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left budget lp.le,
    mul_le_mul_of_nonneg_right choose lr,
    mul_le_mul_of_nonneg_left (Nat.le_ceil (K*Real.log R)) (show 0 ≤ lam*κ/2 by positivity)]

section Occupation

variable {d : ℕ} {Ω H Ξ : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Ξ]

/-- The common good event on the same law, including a uniform cutoff for
the window length in Lemma 3.4. -/
structure OccupationConclusion (μ : Measure Ω) (hist : ℕ → Ω → H)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (bad : Set Ω) (δ : ℝ) : Prop where
  weighted : μ.real bad ≤ δ
  joint : ∀ G A : ℝ, 0 ≤ G → ∀ᶠ h : ℕ in atTop,
    (∀ s w v, hist s w = hist s v → ∀ j ≤ s, Y w j = Y v j) →
    HistoryGreen μ hist Y (h+1) G →
    μ.real ({w | ∃ x, (h:ℝ)^(0.6:ℝ) < (cellVisits (Y w) x (h+1) : ℝ)} ∪ bad)
      ≤ (h:ℝ)^(-A) + δ
  jointMarked : ∀ K A : ℝ, 0 ≤ K → ∀ᶠ h : ℕ in atTop,
    (∀ s w v, hist s w = hist s v → ∀ j ≤ s, Y w j = Y v j) →
    HistoryGreen μ hist Y (h+1) (K*(h:ℝ)^(0.5:ℝ)) →
    μ.real ({w | ∃ x, (h:ℝ)^(0.6:ℝ) < (cellVisits (Y w) x (h+1) : ℝ)} ∪ bad)
      ≤ (h:ℝ)^(-A) + δ

theorem occupationConclusionOfBound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hist : ℕ → Ω → H) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (bad : Set Ω) (δ : ℝ)
    (weighted : μ.real bad ≤ δ) : OccupationConclusion μ hist Y bad δ := by
  refine ⟨weighted, ?_, ?_⟩
  · intro G A G0
    filter_upwards [lemma34 G A G0] with h hh
    intro seen green
    exact (measureReal_union_le _ _).trans (add_le_add (hh μ hist Y seen green) weighted)
  · intro K A K0
    filter_upwards [lemma34OfSqrtGreen K A K0] with h hh
    intro seen green
    exact (measureReal_union_le _ _).trans (add_le_add (hh μ hist Y seen green) weighted)

/-- The two trial cutoffs are fixed before choosing R. -/
theorem occupationCutoffs (A C₀ α β κ d : ℝ) (A0 : 0 ≤ A) (C0 : 0 ≤ C₀)
    (α0 : 0 ≤ α) (β0 : 0 ≤ β) (kp : 0 < κ) (d0 : 0 ≤ d) :
    ∃ lam Ke Kb : ℝ, 0 < lam ∧ 2*lam ≤ 1 ∧ 8*lam ≤ κ ∧ 0 ≤ Ke ∧ 0 ≤ Kb ∧
      lam*(C₀+2)+(A+1) ≤ (lam*κ/2)*Ke ∧ lam*(α+β*(Ke+2))+(A+d+1) ≤ (lam*κ/2)*Kb := by
  let lam := min (1/2:ℝ) (κ/8)
  have lp : 0 < lam := lt_min (by norm_num) (by positivity)
  let c := lam*κ/2
  have cp : 0 < c := by dsimp [c]; positivity
  let Ke := (lam*(C₀+2)+(A+1))/c
  let Kb := (lam*(α+β*(Ke+2))+(A+d+1))/c
  have ke : 0 ≤ Ke := by dsimp [Ke]; positivity
  refine ⟨lam,Ke,Kb,lp,?_,?_,ke,?_,?_,?_⟩
  · linarith only [show lam ≤ 1/2 from min_le_left _ _]
  · linarith only [show lam ≤ κ/8 from min_le_right _ _]
  · dsimp only [Kb]; positivity
  · change _ ≤ c*(_/c)
    field_simp
  · change _ ≤ c*(_/c)
    field_simp

/-- Finite-scale weighted occupation deduction of Lemma 3.5. All Brownian
tests are local to one start. The parent-cap and telescoping budgets are
deterministic on the indicated prefixes of actual excursions and blocks. -/
theorem lemma35 (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : ℕ → Ω → H)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (B : OccupationBrownian d Ξ)
    (r R : ℕ) (t ξ L D a A C₀ α β κ lam Ke Kb poleExponent : ℝ) (centres poles : Finset (EuclideanSpace ℝ (Fin d)))
    (Rtwo : 2 ≤ R) (logOne : 1 ≤ Real.log R) (scale : 1 ≤ D*r ∧ D*r ≤ R)
    (inner : 0 ≤ t-ξ/2) (outer : t ≤ 2) (tp : 0 ≤ t) (a0 : 0 ≤ a)
    (_C0 : 0 ≤ C₀) (β0 : 0 ≤ β) (kp : 0 < κ) (lp : 0 < lam) (ls : 2*lam ≤ 1) (margin : 8*lam ≤ κ)
    (ep : 0 ≤ Ke) (bp : 0 ≤ Kb)
    (ce : lam*(C₀+2)+(A+1) ≤ (lam*κ/2)*Ke)
    (cb : lam*(α+β*(Ke+2))+(A+poleExponent+1) ≤ (lam*κ/2)*Kb)
    (card : (poles.card : ℝ) ≤ (R:ℝ)^poleExponent)
    (net : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ (t-ξ/2)*R → ∃ p ∈ poles, dist z p ≤ D*r)
    (cmp : StoppedOccupationComparison μ hist Y T
      (Metric.closedBall 0 ((t+ξ)*R) ∩ outsideHoles centres (5*r)) r R B)
    (exc : OccupationTrials μ hist Y T
      (Metric.closedBall 0 ((t+ξ)*R) ∩ outsideHoles centres (5*r)) r R B κ)
    (blocks : EuclideanSpace ℝ (Fin d) → OccupationTrials μ hist Y T
      (Metric.closedBall 0 ((t+ξ)*R) ∩ outsideHoles centres (5*r)) r R B κ)
    (N : Ω → ℕ)
    (pieces : ∀ p w, RunningPieces (Y w)
      (retainedTicks (Y w) (T w) (Metric.closedBall 0 (t*R) ∩ outsideHoles centres (L*r))) p (D*r) a)
    (visits : ℕ → Ω → ℝ)
    (paid : ∀ n w, n < N w →
      (R:ℝ)^2*(∑ j ∈ Finset.range n, exc.score j w) ≤
        (∑ j ∈ Finset.range n, visits j w)+2*(R:ℝ)^2)
    (parentCap : ∀ n w, n < N w →
      (∑ j ∈ Finset.range n, visits j w) ≤ (R:ℝ)^2*(C₀*Real.log R))
    (reset : EuclideanSpace ℝ (Fin d) → Ω → ℕ → Prop)
    (geometry : ∀ p ∈ poles, ∀ n w, n < (pieces p w).count →
      let φ := fun j => Real.log (Real.sqrt ((D*r)^2+dist ((pieces p w).centre j) p^2))
      φ n-φ 0 ≤ α*Real.log R ∧
      (∀ j < n, (blocks p).score j w ≤ φ (j+1)-φ j + if reset p w j then β else 0) ∧
      ((Finset.range n).filter (reset p w)).card ≤ N w+1) :
    let ticks := fun w => retainedTicks (Y w) (T w)
      (Metric.closedBall 0 (t*R) ∩ outsideHoles centres (L*r))
    let Clog := 15*(1+(Kb+1)*(16*a/9))
    OccupationConclusion μ hist Y {w | (∃ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ (t-ξ/2)*R ∧
      Clog*Real.log R < weightedOccupation (Y w) (ticks w) (D*r) z) ∨
      Clog*(R:ℝ)^2*Real.log R < ((ticks w).card : ℝ)} ((R:ℝ)^(-A)) := by
  classical
  intro ticks Clog
  apply occupationConclusionOfBound
  let l := Real.log (R:ℝ)
  let ne := ⌈Ke*l⌉₊
  let nb := ⌈Kb*l⌉₊
  have Rpos : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have l1 : 1 ≤ l := logOne
  have l0 : 0 ≤ l := by linarith
  have cutoff (K : ℝ) (hK : 0 ≤ K) : ((⌈K*l⌉₊:ℕ):ℝ) ≤ (K+1)*l := by
    have h := Nat.ceil_lt_add_one (mul_nonneg hK l0)
    linarith
  have cap (n w) (live : n < N w) :
      (∑ j ∈ Finset.range n, exc.score j w) ≤ C₀*Real.log R+2 :=
    excursionCapBudget _ _ n ((R:ℝ)^2) _ (sq_pos_of_pos Rpos) (paid n w live) (parentCap n w live)
  have telescope (p) (hp : p ∈ poles) (n w) (live : n < (pieces p w).count) :
      (∑ j ∈ Finset.range n, (blocks p).score j w) ≤ α*l+β*(1+N w) := by
    obtain ⟨ends,step,resets⟩ := geometry p hp n w live
    have h := logRadiusTelescope (fun j => (blocks p).score j w)
      (fun j => Real.log (Real.sqrt ((D*r)^2+dist ((pieces p w).centre j) p^2))) (reset p w)
      n (N w+1) (α*l) β β0 ends step resets
    simpa [Nat.cast_add, add_comm] using h
  let F := {w | ne < N w}
  let V := fun p : EuclideanSpace ℝ (Fin d) => {w | w ∉ F ∧ nb < (pieces p w).count}
  have eprob : μ.real F ≤ (R:ℝ)^(-(A+1)) := by
    exact (measureReal_mono (μ := μ) (show F ⊆ {w | _} from fun w hw => cap ne w hw)).trans
      ((exc.tail cmp ne _ lam lp ls margin).trans
        (logTail _ _ _ _ _ _ Rpos l0 lp kp ce _ (by dsimp [l] at *; linarith only [l1])))
  have bprob (p) (hp : p ∈ poles) : μ.real (V p) ≤ (R:ℝ)^(-(A+poleExponent+1)) := by
    have sub : V p ⊆ {w | (∑ j ∈ Finset.range nb, (blocks p).score j w) ≤ α*l+β*(1+ne)} := by
      intro w hw
      have le : N w ≤ ne := Nat.le_of_not_gt hw.1
      exact (telescope p hp nb w hw.2).trans (by
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ β0
        exact add_le_add_left (by exact_mod_cast le) _)
    have bud : α*l+β*(1+ne) ≤ (α+β*(Ke+2))*l := by
      have h : (1+(ne:ℝ)) ≤ (Ke+2)*l := by linarith only [cutoff Ke ep,l1]
      nlinarith only [mul_le_mul_of_nonneg_left h β0]
    exact (measureReal_mono (μ := μ) sub).trans (((blocks p).tail cmp nb _ lam lp ls margin).trans
      (logTail _ _ _ _ _ _ Rpos l0 lp kp cb _ bud))
  let K := 1+(Kb+1)*(16*a/9)
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have smooth : 0 < D*r := lt_of_lt_of_le zero_lt_one scale.1
  have invsq : (D*r)⁻¹^2 ≤ 1 := by
    have inv : (D*r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ scale.1
    simpa using pow_le_pow_left₀ (inv_nonneg.mpr smooth.le) inv 2
  have subset : {w | (∃ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ (t-ξ/2)*R ∧
      Clog*l < weightedOccupation (Y w) (ticks w) (D*r) z) ∨
      Clog*(R:ℝ)^2*l < ((ticks w).card : ℝ)} ⊆ F ∪ ⋃ p ∈ poles, V p := by
    intro w hw
    refine Classical.byContradiction (fun outside => ?_)
    have nf : w ∉ F := fun h => outside (Or.inl h)
    have each (p) (hp : p ∈ poles) : (pieces p w).count ≤ nb := by
      apply Nat.le_of_not_gt
      intro over
      exact outside (Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, nf, over⟩⟩))
    have wp (p) (hp : p ∈ poles) : weightedOccupation (Y w) (ticks w) (D*r) p ≤ K*l := by
      let g := pieces p w
      have price := chargeCover (Y w) p (D*r) a smooth (ticks w) g.last g.count g.part g.centre
        g.cover g.lastSize g.duration g.displacement
      have cnt : (g.count:ℝ) ≤ (Kb+1)*l := (show (g.count:ℝ) ≤ nb by exact_mod_cast each p hp).trans (cutoff Kb bp)
      dsimp only [K]
      nlinarith only [price, invsq, l1, mul_le_mul_of_nonneg_right cnt (show 0 ≤ 16*a/9 by positivity)]
    have wz (z : EuclideanSpace ℝ (Fin d)) (hz : ‖z‖ ≤ (t-ξ/2)*R) : weightedOccupation (Y w) (ticks w) (D*r) z ≤ 3*(K*l) := by
      obtain ⟨p,hp,hz'⟩ := net z hz
      exact (roundOccupation (D*r) smooth (Y w) (ticks w) hz').trans
        (mul_le_mul_of_nonneg_left (wp p hp) (by norm_num))
    rcases hw with ⟨z,hz,bad⟩ | bad
    · change 15*K*l < _ at bad
      nlinarith only [bad, wz z hz, mul_nonneg K0 l0]
    · have bounds (j) (hj : j ∈ ticks w) : dist (Y w j) 0 ≤ t*R := by
        have inBall : Y w j ∈ Metric.closedBall 0 (t*R) := (mem_region_of_mem_retainedTicks hj).1
        exact Metric.mem_closedBall.mp inBall
      have total := ticksOfOccupation (D*r) (t*R) smooth (Y w) 0 (ticks w) bounds
      have o := wz 0 (by rw [norm_zero]; exact mul_nonneg inner Rpos.le)
      have d1 := pow_le_pow_left₀ smooth.le scale.2 2
      have d2 := pow_le_pow_left₀ (mul_nonneg tp Rpos.le) (mul_le_mul_of_nonneg_right outer Rpos.le) 2
      have den : (D*r)^2+(t*R)^2 ≤ 5*(R:ℝ)^2 := by nlinarith only [d1,d2]
      have w0 : 0 ≤ weightedOccupation (Y w) (ticks w) (D*r) 0 :=
        Finset.sum_nonneg (fun j _ => by dsimp [occupationKernel]; positivity)
      have h := mul_le_mul den o w0 (by positivity)
      change 15*K*(R:ℝ)^2*l < _ at bad
      nlinarith only [total, h, bad]
  have union := (measureReal_mono (μ := μ) subset).trans (measureReal_union_le _ _)
  have sum := (measureReal_biUnion_finset_le (μ := μ) poles V).trans (Finset.sum_le_sum bprob)
  have rhs : μ.real F + μ.real (⋃ p ∈ poles, V p) ≤
      (R:ℝ)^(-(A+1)) + (R:ℝ)^poleExponent*(R:ℝ)^(-(A+poleExponent+1)) := by
    refine add_le_add eprob (sum.trans ?_)
    simpa using mul_le_mul_of_nonneg_right card (Real.rpow_nonneg Rpos.le (-(A+poleExponent+1)))
  refine union.trans (rhs.trans ?_)
  rw [← Real.rpow_add Rpos, show poleExponent + -(A+poleExponent+1) = -(A+1) by ring,
    show -(A+1) = -A+(-1) by ring, Real.rpow_add Rpos, Real.rpow_neg_one]
  have two : (2:ℝ) ≤ R := by exact_mod_cast Rtwo
  have frac : (R:ℝ)⁻¹ + (R:ℝ)⁻¹ ≤ 1 := by
    rw [← two_mul, ← div_eq_mul_inv, div_le_one Rpos]
    exact two
  nlinarith only [mul_le_mul_of_nonneg_left frac (Real.rpow_nonneg Rpos.le (-A))]

end Occupation

#print axioms logRadiusTelescope
#print axioms lemma35
#print axioms occupationConclusionOfBound
#print axioms occupationCutoffs

end ORRW.Theorem11.Occupation
