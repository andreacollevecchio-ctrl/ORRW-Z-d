/-
  Task 70.  UNCHECKED: not compiled with Lean 4.19.0 (no built mathlib in this workspace).

  Windows at *historical* ring visits on the actual clock `OuterEntrance.clock`.

  A visit `a ≤ n` of the actual restricted policy walk to the hole ring (`Y w a` outside the closed
  `5 r` holes, norm at most `(t - ξ) R`), together with a complete window `a + ringWidth ≤ n + 1`, `n < clock`,
  receives, on the actual parent record `through P w (clock P F w)`:
    * if `‖Y w a‖ ≤ (t - 2ξ) R` (the fine domain `P`): the ordinary `h_r` test of the tracked lattice
      centre `x = absoluteCell P w a` (`fine_window`; `x` is outside the `r/10` holes since `Y w a` is
      outside the `5 r` holes);
    * otherwise (`(t - 2ξ) R < ‖Y w a‖ ≤ (t - ξ) R`, inside the band of half-width `5 ξ R`): the fast annulus
      test of the coarse scale (`band_window`, length `h'`).
  In both cases a relaxed tick `w' ∈ [a, a + ringWidth)` exists, at distance at most `ringWidth · J` from
  `Y w a`, whose relaxed potential bounds the centred distinct cells visited through `w'`.
  The last tested tick is `a + h - 1 ≤ n < clock`.
-/
import OuterClockClusterAndMass
import OuterHoleLastVisit

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d)
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "Y" => policyPath T i R N c C P

/-- The longest window used at a ring start: the ordinary fine window `h_r` or the fast annulus window. -/
noncomputable def ringWidth (F : FineData d) (c : Cell d) : ℕ :=
  max (hScale (F.sc.r : ℝ)) (F.test F.coarse c).S.h'

/-- While the policy follows ordinary ticks (it does so inside the `4R` ball), `m` ticks move the centred
walk by at most `m J`. -/
theorem path_move (w : Word) (a H : ℕ) (J radius : ℝ) (Jpos : 0 ≤ J)
    (step : ∀ (row : Rows I L) z, dist (tick T row z).1 z.1 ≤ J)
    (inside : radius + J ≤ 4 * (R : ℝ)) (fit : ‖Y w a‖ + H * J ≤ radius) :
    ∀ k, k ≤ H → dist (Y w (a + k)) (Y w a) ≤ k * J := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | kpos
    · simp
    · have stay : ∀ k' < k, ‖Y w (a + k')‖ ≤ radius := by
        intro k' hk'
        have d1 := ih k' hk' (by omega)
        have d2 := norm_sub_norm_le (Y w (a + k')) (Y w a)
        rw [← dist_eq_norm] at d2
        have d3 : (k' : ℝ) ≤ H := by exact_mod_cast (by omega : k' ≤ H)
        have d4 := mul_le_mul_of_nonneg_right d3 Jpos
        linarith
      have eqRun := policyPath_eq_run T i R N c C P J radius step inside w a k stay
      have runBound := run_dist T J step (((List.ofFn w).drop a).take k)
        (policyAt P ((List.ofFn w).take a)).1
      rw [eqRun]
      change dist ((run T (policyAt P ((List.ofFn w).take a)).1
        (((List.ofFn w).drop a).take k)).1 - c) ((policyAt P ((List.ofFn w).take a)).1.1 - c) ≤ _
      rw [dist_sub_right]
      exact runBound.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast List.length_take_le _ _) Jpos)

/-- A tick with a relaxed bound has its earlier recorded cells in the relaxation ball counted. -/
theorem absoluteCell_mem_cellsThrough (w : Word) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ clock P F w) :
    absoluteCell P w j ∈ cellsThrough (through P w (clock P F w)) k := by
  unfold cellsThrough
  rw [through_take P w hk]
  simp only [List.mem_toFinset, List.mem_map]
  exact ⟨_, List.mem_of_getElem? (through_get P w hjk), rfl⟩

/-- A relaxed tick of the parent record (any test `V`, any scale) bounds the potential, with the centred
pole `Y w w'`, of the distinct centred cells visited through `w'` within `ρ' ≤ ρ_V R_V` of the pole. -/
theorem centred_potential_of_relaxed (w : Word) (V : Conc (Cell d)) {w' : ℕ}
    (before : w' < clock P F w) (rel : Relaxed V (through P w (clock P F w)) w')
    {ρ' : ℝ} (hρ : ρ' ≤ V.rho * V.S.R) :
    ∑ u ∈ ((Finset.range (w' + 1)).image (Y w)).filter (fun u => dist u (Y w w') < ρ'),
      ((1 + dist u (Y w w')) ^ 2)⁻¹ ≤ V.K * Real.log V.S.R := by
  obtain ⟨z, hz, hpot⟩ := rel
  have hzeq : z = (policyAt P ((List.ofFn w).take w')).1 :=
    Option.some.inj (hz.symm.trans (through_get P w before.le))
  have pole : z.1 = Y w w' + c := by
    rw [hzeq]
    change absoluteCell P w w' = (absoluteCell P w w' - c) + c
    rw [sub_add_cancel]
  obtain ⟨S, hS⟩ : ∃ S : Finset (Cell d), S = ((Finset.range (w' + 1)).image (Y w)).filter
      (fun u => dist u (Y w w') < ρ') := ⟨_, rfl⟩
  rw [← hS]
  have inj : ∀ x ∈ S, ∀ y ∈ S, (fun u : Cell d => u + c) x = (fun u : Cell d => u + c) y → x = y :=
    fun x _ y _ h => add_right_cancel h
  have termEq : ∀ u : Cell d, ((1 + dist u (Y w w')) ^ 2)⁻¹ =
      ((1 + dist ((fun v : Cell d => v + c) u) z.1) ^ 2)⁻¹ := by
    intro u
    rw [pole]
    simp only [dist_add_right]
  have sub : S.image (fun u : Cell d => u + c) ⊆
      (cellsThrough (through P w (clock P F w)) w').filter
        (fun y => y ∈ Metric.ball z.1 (V.rho * V.S.R)) := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := Finset.mem_image.mp hy
    have hyu' : u + c = y := hyu
    rw [← hyu']
    rw [hS, Finset.mem_filter] at hu
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨j, hj, hjY⟩ := Finset.mem_image.mp hu1
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · have h1 := absoluteCell_mem_cellsThrough P F w (by omega : j ≤ w') before.le
      have h2 : u + c = absoluteCell P w j := by
        rw [← hjY]
        change absoluteCell P w j - c + c = absoluteCell P w j
        rw [sub_add_cancel]
      rw [h2]
      exact h1
    · rw [Metric.mem_ball, pole, dist_add_right]
      exact lt_of_lt_of_le hu2 hρ
  calc ∑ u ∈ S, ((1 + dist u (Y w w')) ^ 2)⁻¹
      = ∑ u ∈ S, ((1 + dist ((fun v : Cell d => v + c) u) z.1) ^ 2)⁻¹ :=
        Finset.sum_congr rfl (fun u _ => termEq u)
    _ = ∑ y ∈ S.image (fun u : Cell d => u + c), ((1 + dist y z.1) ^ 2)⁻¹ :=
        (Finset.sum_image (f := fun y : Cell d => ((1 + dist y z.1) ^ 2)⁻¹) inj).symm
    _ ≤ pot ((cellsThrough (through P w (clock P F w)) w').filter
          (fun y => y ∈ Metric.ball z.1 (V.rho * V.S.R))) z.1 :=
        (by
          unfold pot
          exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    _ ≤ V.K * Real.log V.S.R := hpot

/-- A positive-fraction window contains a ready tick. -/
theorem exists_ready_of_rc {ready : ℕ → Prop} {s h : ℕ} {p : ℝ} (hp : 0 < p) (hh : 0 < h)
    (hrc : p * h ≤ (rc ready s h : ℝ)) : ∃ j, s ≤ j ∧ j < s + h ∧ ready j := by
  by_contra noReady
  push_neg at noReady
  have zero : rc ready s h = 0 := by
    unfold rc
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg]
    exact noReady (s + k) (by omega) (by rw [Finset.mem_range] at hk; omega)
  rw [zero, Nat.cast_zero] at hrc
  have : 0 < p * (h : ℝ) := mul_pos hp (by exact_mod_cast hh)
  linarith

/-- **Window at a historical ring visit.**  See the file header.  All hypotheses are geometric or
rounding facts; the tests are the actual ones, certified on the actual record through the actual clock.
The relaxed tick lies in `[a, a + ringWidth)`, so its window is completed by tick `a + ringWidth - 1 ≤ n`. -/
theorem ring_window (w : Word) (n a : ℕ) (liveTick : n < clock P F w) (J : ℝ)
    (fits : a + ringWidth F c ≤ n + 1)
    (hInner : 0 < hScale (F.sc.r : ℝ)) (hOut : 0 < (F.test F.coarse c).S.h')
    (pr : (3 / 4 : ℝ) ≤ relaxedFraction F.sc.r) (ps : (3 / 4 : ℝ) ≤ relaxedFraction F.coarse)
    (rpos : 0 < (F.sc.r : ℝ)) (hrs : F.sc.r ≤ F.coarse) (_ξnn : 0 ≤ F.sc.ξ)
    (Jpos : 0 ≤ J) (step : ∀ (row : Rows I L) z, dist (tick T row z).1 z.1 ≤ J)
    (childFit : (hScale (F.sc.r : ℝ) : ℝ) * J + (F.sc.r : ℝ) / 100 ≤ 4 * F.sc.r)
    (parentFit : F.sc.t * (F.sc.R : ℝ) + J ≤ 4 * (R : ℝ))
    (windowFit : (ringWidth F c : ℝ) * J ≤ F.sc.ξ * F.sc.R)
    (lat : absoluteCell P w a ∈ F.lattice)
    (hole : Y w a ∈ outsideHoles F.centres (5 * F.sc.r))
    (upper : ‖Y w a‖ ≤ (F.sc.t - F.sc.ξ) * F.sc.R) :
    ∃ w', a ≤ w' ∧ w' < a + ringWidth F c ∧ dist (Y w w') (Y w a) ≤ (ringWidth F c : ℝ) * J ∧
      ∑ u ∈ ((Finset.range (w' + 1)).image (Y w)).filter
          (fun u => dist u (Y w w') < (F.sc.r : ℝ) / 100), ((1 + dist u (Y w w')) ^ 2)⁻¹ ≤
        max (F.K * Real.log (F.sc.r : ℝ)) (F.K * Real.log (F.coarse : ℝ)) := by
  have hle1 : hScale (F.sc.r : ℝ) ≤ ringWidth F c := Nat.le_max_left _ _
  have hle2 : (F.test F.coarse c).S.h' ≤ ringWidth F c := Nat.le_max_right _ _
  have move := path_move P w a (ringWidth F c) J (F.sc.t * F.sc.R) Jpos step parentFit
    (by nlinarith [upper, windowFit])
  have conf : ∀ k, k < ringWidth F c → ‖Y w (a + k)‖ ≤ F.sc.t * F.sc.R := by
    intro k hk
    have m1 := move k hk.le
    have m2 := norm_sub_norm_le (Y w (a + k)) (Y w a)
    rw [← dist_eq_norm] at m2
    have m3 : (k : ℝ) * J ≤ (ringWidth F c : ℝ) * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) Jpos
    nlinarith [m1, m2, m3, upper, windowFit]
  have tickDist : ∀ j, a ≤ j → j < a + ringWidth F c →
      dist (Y w j) (Y w a) ≤ (ringWidth F c : ℝ) * J := by
    intro j hj1 hj2
    have m1 := move (j - a) (by omega)
    have e : a + (j - a) = j := by omega
    rw [e] at m1
    have m3 : ((j - a : ℕ) : ℝ) * J ≤ (ringWidth F c : ℝ) * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j - a ≤ ringWidth F c)) Jpos
    linarith
  let x := absoluteCell P w a
  have loc : Y w a = x - c := rfl
  by_cases inner : ‖x - c‖ ≤ (F.sc.t - 2 * F.sc.ξ) * F.sc.R
  · let V := F.test F.sc.r x
    let h := hScale (F.sc.r : ℝ)
    have hleh : h ≤ ringWidth F c := hle1
    let n' := a + h - 1
    have hn : n' + 1 = a + h := by dsimp [n', h]; omega
    have an : a ≤ n' := by dsimp [h] at *; omega
    have nt : n' < clock P F w := by omega
    have hx : F.tracked c x := ⟨lat, inner⟩
    have far : ∀ u ∈ F.centres, (F.sc.r : ℝ) / 10 < dist (x - c) u := by
      intro u hu
      have bound := hole u hu
      rw [loc] at bound
      linarith
    have start : StartIn V (through P w n') a :=
      ⟨_, through_get P w an, Metric.mem_ball_self rpos⟩
    have close : ∀ z ∈ (through P w n').drop a, dist z.1 x ≤ (h : ℝ) * J := by
      intro z hz
      obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hz
      have index : (through P w n')[a + j]? = some z := by
        simpa only [List.getElem?_drop] using
          ((List.getElem?_eq_getElem hj).trans (congrArg some eq))
      rw [List.length_drop, through_length] at hj
      have ij : a + j ≤ n' := by omega
      have state := Option.some.inj (index.symm.trans (through_get P w ij))
      have eqRun := policyPath_eq_run T i R N c C P J (F.sc.t * F.sc.R) step parentFit w a j
        (fun k hk => conf k (by omega))
      change absoluteCell P w (a + j) - c = _ - c at eqRun
      have posEq := sub_left_inj.mp eqRun
      rw [state]
      change dist (absoluteCell P w (a + j)) x ≤ _
      rw [posEq]
      have runBound := ORRW.ChildRestriction.run_dist T J step
        (((List.ofFn w).drop a).take j) (policyAt P ((List.ofFn w).take a)).1
      exact runBound.trans (mul_le_mul_of_nonneg_right (by
        exact_mod_cast (List.length_take_le _ _).trans (by omega : j ≤ h)) Jpos)
    have win : ∀ z ∈ (through P w n').drop a, z.1 ∈ Metric.closedBall x (4 * F.sc.r) := by
      intro z hz
      rw [Metric.mem_closedBall]
      have := close z hz
      dsimp [h] at this
      linarith
    have near : ∀ z ∈ (through P w n').drop a,
        Metric.ball z.1 (V.rho * V.S.R) ⊆ Metric.closedBall x (4 * F.sc.r) := by
      intro z hz y hy
      change dist y z.1 < (1 / 100 : ℝ) * F.sc.r at hy
      have := close z hz
      dsimp [h] at this
      rw [Metric.mem_closedBall]
      linarith [dist_triangle y z.1 x]
    have pass := fine_window P F nt hx far hn.symm start win near
    obtain ⟨j, lo, hi, rj⟩ := exists_ready_of_rc (p := V.S.p)
      (lt_of_lt_of_le (by norm_num) pr) hInner pass
    have hi' : j < a + h := hi
    have jlt : j < clock P F w := by omega
    refine ⟨j, lo, by omega, tickDist j lo (by omega), ?_⟩
    have pot := centred_potential_of_relaxed P F w V jlt rj
      (ρ' := (F.sc.r : ℝ) / 100) (by
        change (F.sc.r : ℝ) / 100 ≤ (1 / 100 : ℝ) * F.sc.r
        linarith)
    exact pot.trans (le_max_left _ _)
  · have band : F.band c (5 * F.sc.ξ) x := by
      unfold FineData.band
      rw [abs_le]
      have nonneg : 0 ≤ (F.sc.R : ℝ) := Nat.cast_nonneg _
      rw [loc] at upper
      constructor <;> nlinarith [mul_nonneg _ξnn nonneg, lt_of_not_ge inner]
    have complete : a + (F.test F.coarse c).S.h' ≤ clock P F w := by omega
    have pass := band_window P F (b := a) (h := (F.test F.coarse c).S.h')
      (width := 5 * F.sc.ξ) (Or.inr ⟨rfl, rfl⟩) hOut complete band
    obtain ⟨j, lo, hi, rj⟩ := exists_ready_of_rc (p := (F.test F.coarse c).S.p)
      (lt_of_lt_of_le (by norm_num) ps) hOut pass
    have jlt : j < clock P F w := by omega
    refine ⟨j, lo, by omega, tickDist j lo (by omega), ?_⟩
    have pot := centred_potential_of_relaxed P F w (F.test F.coarse c) jlt rj
      (ρ' := (F.sc.r : ℝ) / 100) (by
        change (F.sc.r : ℝ) / 100 ≤ (1 / 100 : ℝ) * (F.coarse : ℝ)
        have : (F.sc.r : ℝ) ≤ (F.coarse : ℝ) := by exact_mod_cast hrs
        linarith)
    exact pot.trans (le_max_right _ _)

end OuterEntrance
end ORRW.Theorem11.Coupling
