/-
  Task 70.  UNCHECKED: not compiled with Lean 4.19.0 (no built mathlib in this workspace).

  The fine-scale hole-ring count on the actual stopping clock, and the specialisations of
  `OuterEntrance.fine_potential_live` / `coarse_potential_live` in which `holeBound` is proved.

  * `ring_cover_count`: an `ε`-separated set inside `∪_{u ∈ centres} B(u, Lr)` has at most
    `|centres| (1 + 2 L r / ε)^d` points (packing in each ball).
  * `hole_count_live`: for `n < clock`, the distinct restricted cells `A` (recorded centred positions through
    tick `n`, outside the closed `5 r` holes) that lie in the `L r` hole rings number at most
        holeMass = |centres| (1 + 1600 L)^d (Kb (1 + r/200)^2 + ringWidth),
    covering the rings by `ε = r/800` balls (`ρ r/8` with `ρ = 1/100`), each counted by
    `last_visit_ball_count` with the windows of `ring_window`.
  * `holeMass_le`: `holeMass ≤ J* (1 + 1600 L)^d (4 Kc + 1) r² log R`.
  * `fine_potential_live_hole`, `coarse_potential_live_hole`: the consumer bounds without `holeBound`.
  * `policy_cells_potential_fine`: the same for the restricted policy cells
    `(policyCells x).filter (· ∈ D)` of `x = policyAt P (take n)` with the absolute pole `x.1.1`,
    which is the quantity used by `policy_attempt_of_potential`.
-/
import OuterHoleWindows
import ControllerTriggers

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

/-- Packing of an `ε`-separated set inside the `L r` hole rings. -/
theorem ring_cover_count {d : ℕ} (centres : Finset (Cell d)) (Lr : ℝ) (hLr : 0 ≤ Lr) {ε : ℝ}
    (hε : 0 < ε) (S : Finset (Cell d)) (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ dist x y)
    (inHole : ∀ x ∈ S, x ∉ outsideHoles centres Lr) :
    (S.card : ℝ) ≤ centres.card * (1 + 2 * Lr / ε) ^ d := by
  have near : ∀ x ∈ S, ∃ u ∈ centres, dist x u ≤ Lr := by
    intro x hx
    by_contra no
    push_neg at no
    exact inHole x hx (fun u hu => no u hu)
  have union : S ⊆ centres.biUnion (fun u => S.filter (fun x => dist x u ≤ Lr)) := by
    intro x hx
    obtain ⟨u, hu, hd⟩ := near x hx
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hx, hd⟩⟩
  have each : ∀ u ∈ centres, ((S.filter (fun x => dist x u ≤ Lr)).card : ℝ) ≤
      (1 + 2 * Lr / ε) ^ d := fun u _ =>
    packing_count _ u Lr ε hε hLr
      (fun y hy z hz ne => sep y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 ne)
      (fun y hy => (Finset.mem_filter.mp hy).2)
  have c1 := (Finset.card_le_card union).trans Finset.card_biUnion_le
  have c2 : (S.card : ℝ) ≤ ∑ u ∈ centres, ((S.filter (fun x => dist x u ≤ Lr)).card : ℝ) := by
    exact_mod_cast c1
  calc (S.card : ℝ) ≤ ∑ u ∈ centres, ((S.filter (fun x => dist x u ≤ Lr)).card : ℝ) := c2
    _ ≤ centres.card • (1 + 2 * Lr / ε) ^ d := Finset.sum_le_card_nsmul _ _ _ each
    _ = centres.card * (1 + 2 * Lr / ε) ^ d := by rw [nsmul_eq_mul]

/-- Translation invariance of the potential. -/
theorem potentialAt_image_sub {d : ℕ} (U : Finset (Cell d)) (c y : Cell d) :
    potentialAt (U.image (fun u => u - c)) (y - c) = potentialAt U y := by
  unfold potentialAt
  rw [Finset.sum_image (fun x _ x' _ h => sub_left_inj.mp h)]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp only [sub_sub_sub_cancel_right]

namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d)
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "Y" => policyPath T i R N c C P

/-- Geometry and rounding hypotheses for the ring windows.  `J` is the step bound, `Kb` the relaxed
potential bound `K log` of the fine and coarse tests. -/
structure RingHyp (F : FineData d) (c : Cell d) (R : ℕ) (J Kb : ℝ) : Prop where
  Jpos : 0 ≤ J
  rpos : 0 < (F.sc.r : ℝ)
  coarse_ge : F.sc.r ≤ F.coarse
  ξnn : 0 ≤ F.sc.ξ
  Lnn : 0 ≤ F.sc.L
  Kb_nn : 0 ≤ Kb
  Kb_fine : F.K * Real.log (F.sc.r : ℝ) ≤ Kb
  Kb_coarse : F.K * Real.log (F.coarse : ℝ) ≤ Kb
  hInner : 0 < hScale (F.sc.r : ℝ)
  hOut : 0 < (F.test F.coarse c).S.h'
  pr : (3 / 4 : ℝ) ≤ relaxedFraction F.sc.r
  ps : (3 / 4 : ℝ) ≤ relaxedFraction F.coarse
  childFit : (hScale (F.sc.r : ℝ) : ℝ) * J + (F.sc.r : ℝ) / 100 ≤ 4 * F.sc.r
  parentFit : F.sc.t * (F.sc.R : ℝ) + J ≤ 4 * (R : ℝ)
  windowFit : (ringWidth F c : ℝ) * J ≤ F.sc.ξ * F.sc.R
  smallWindow : (ringWidth F c : ℝ) * J ≤ (F.sc.r : ℝ) / 400
  ringIn : ∀ u ∈ F.centres, ‖u‖ + F.sc.L * F.sc.r ≤ (F.sc.t - F.sc.ξ) * F.sc.R

/-- The explicit hole mass. -/
noncomputable def holeMass (F : FineData d) (c : Cell d) (Kb : ℝ) : ℝ :=
  (F.centres.card : ℝ) * (1 + 1600 * F.sc.L) ^ d *
    (Kb * (1 + (F.sc.r : ℝ) / 200) ^ 2 + ringWidth F c)

/-- **The fine-scale hole-ring count on the actual clock.** -/
theorem hole_count_live {J Kb : ℝ} (hyp : RingHyp F c R J Kb) (w : Word) (n : ℕ)
    (liveTick : n < clock P F w)
    (step : ∀ (row : Rows I L) z, dist (tick T row z).1 z.1 ≤ J)
    (lat : ∀ j, absoluteCell P w j ∈ F.lattice)
    (A : Finset (Cell d)) (seen : ∀ u ∈ A, ∃ j ≤ n, Y w j = u)
    (A5 : ∀ u ∈ A, u ∈ outsideHoles F.centres (5 * F.sc.r)) :
    ((A.filter (fun u => u ∉ outsideHoles F.centres (F.sc.L * F.sc.r))).card : ℝ) ≤
      holeMass F c Kb := by
  obtain ⟨Ar, hAr⟩ : ∃ S : Finset (Cell d),
      S = A.filter (fun u => u ∉ outsideHoles F.centres (F.sc.L * F.sc.r)) := ⟨_, rfl⟩
  rw [← hAr]
  have memAr : ∀ u, u ∈ Ar ↔ u ∈ A ∧ u ∉ outsideHoles F.centres (F.sc.L * F.sc.r) := by
    intro u
    rw [hAr, Finset.mem_filter]
  have hε : 0 < (F.sc.r : ℝ) / 800 := div_pos hyp.rpos (by norm_num)
  have inRing : ∀ u, u ∉ outsideHoles F.centres (F.sc.L * F.sc.r) →
      ∃ v ∈ F.centres, dist u v ≤ F.sc.L * F.sc.r := by
    intro u hu
    by_contra no
    push_neg at no
    exact hu (fun v hv => no v hv)
  obtain ⟨S, hSsub, hSsep, hSnet⟩ :=
    ORRW.ControllerTriggers.exists_separated_net (fun x : Cell d => x) hε Ar
  have sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (F.sc.r : ℝ) / 800 ≤ dist x y :=
    fun x hx y hy ne => hSsep (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) ne
  have inHole : ∀ x ∈ S, x ∉ outsideHoles F.centres (F.sc.L * F.sc.r) :=
    fun x hx => ((memAr x).1 (hSsub hx)).2
  have countS := ring_cover_count F.centres (F.sc.L * F.sc.r)
    (mul_nonneg hyp.Lnn (Nat.cast_nonneg _)) hε S sep inHole
  have ratio : 2 * (F.sc.L * (F.sc.r : ℝ)) / ((F.sc.r : ℝ) / 800) = 1600 * F.sc.L := by
    rw [div_eq_iff hε.ne']
    ring
  rw [ratio] at countS
  -- the per-ball count
  have per : ∀ s ∈ S, ((Ar.filter (fun u => dist u s < (F.sc.r : ℝ) / 800)).card : ℝ) ≤
      Kb * (1 + (F.sc.r : ℝ) / 200) ^ 2 + ringWidth F c := by
    intro s _
    have H0 : 0 ≤ (ringWidth F c : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) hyp.Jpos
    have key := last_visit_ball_count (Y w) n (ringWidth F c)
      (fun x => x ∈ outsideHoles F.centres (5 * F.sc.r) ∧ ‖x‖ ≤ (F.sc.t - F.sc.ξ) * F.sc.R) s
      (ε := (F.sc.r : ℝ) / 800) (H := (ringWidth F c : ℝ) * J) (ρ' := (F.sc.r : ℝ) / 100)
      (Kb := Kb) hε.le H0 hyp.Kb_nn (by linarith [hyp.smallWindow, hyp.rpos])
      (fun j _ hE _hd hfit => by
        obtain ⟨w', h1, h2, h3, h4⟩ := ring_window P F w n j liveTick J hfit hyp.hInner hyp.hOut
          hyp.pr hyp.ps hyp.rpos hyp.coarse_ge hyp.ξnn hyp.Jpos step hyp.childFit hyp.parentFit
          hyp.windowFit (lat j) hE.1 hE.2
        exact ⟨w', h1, h2, h3, h4.trans (max_le hyp.Kb_fine hyp.Kb_coarse)⟩)
      (Ar.filter (fun u => dist u s < (F.sc.r : ℝ) / 800))
      (fun u hu => by
        obtain ⟨huAr, hd⟩ := Finset.mem_filter.mp hu
        obtain ⟨huA, huHole⟩ := (memAr u).1 huAr
        obtain ⟨j, hj, hY⟩ := seen u huA
        obtain ⟨v, hv, hdv⟩ := inRing u huHole
        have n1 := norm_sub_norm_le u v
        rw [← dist_eq_norm] at n1
        have n2 := hyp.ringIn v hv
        exact ⟨j, hj, hY, ⟨A5 u huA, by linarith⟩, hd⟩)
    have sq : (1 + 2 * ((F.sc.r : ℝ) / 800) + (ringWidth F c : ℝ) * J) ^ 2 ≤
        (1 + (F.sc.r : ℝ) / 200) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hyp.rpos, H0]) (by linarith [hyp.smallWindow]) 2
    have := mul_le_mul_of_nonneg_left sq hyp.Kb_nn
    linarith
  have sub : Ar ⊆ S.biUnion (fun s => Ar.filter (fun u => dist u s < (F.sc.r : ℝ) / 800)) := by
    intro u hu
    obtain ⟨s, hs, hd⟩ := hSnet u hu
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hu, hd⟩⟩
  have c1 := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have c2 : (Ar.card : ℝ) ≤ ∑ s ∈ S, ((Ar.filter (fun u => dist u s < (F.sc.r : ℝ) / 800)).card : ℝ) := by
    exact_mod_cast c1
  have c3 : ∑ s ∈ S, ((Ar.filter (fun u => dist u s < (F.sc.r : ℝ) / 800)).card : ℝ) ≤
      S.card • (Kb * (1 + (F.sc.r : ℝ) / 200) ^ 2 + ringWidth F c) :=
    Finset.sum_le_card_nsmul _ _ _ per
  rw [nsmul_eq_mul] at c3
  have nonneg : 0 ≤ Kb * (1 + (F.sc.r : ℝ) / 200) ^ 2 + ringWidth F c :=
    add_nonneg (mul_nonneg hyp.Kb_nn (sq_nonneg _)) (Nat.cast_nonneg _)
  have c4 := mul_le_mul_of_nonneg_right countS nonneg
  unfold holeMass
  linarith [c2, c3, c4]

/-- `holeMass` is of order `r² log R`, with the list-size, dimension and `L` constants explicit. -/
theorem holeMass_le {Kb Jstar Kc : ℝ} (F : FineData d) (c : Cell d)
    (hcard : (F.centres.card : ℝ) ≤ Jstar) (hL : 0 ≤ F.sc.L) (hKb : 0 ≤ Kb)
    (hK : Kb ≤ Kc * Real.log F.sc.R) (hr : 1 ≤ (F.sc.r : ℝ)) (hlog : 1 ≤ Real.log F.sc.R)
    (hw : (ringWidth F c : ℝ) ≤ F.sc.r) :
    holeMass F c Kb ≤ Jstar * (1 + 1600 * F.sc.L) ^ d *
      ((4 * Kc + 1) * (F.sc.r : ℝ) ^ 2 * Real.log F.sc.R) := by
  have G0 : 0 ≤ (1 + 1600 * F.sc.L) ^ d := pow_nonneg (by linarith) d
  have sq : (1 + (F.sc.r : ℝ) / 200) ^ 2 ≤ 4 * (F.sc.r : ℝ) ^ 2 := by
    calc (1 + (F.sc.r : ℝ) / 200) ^ 2 ≤ (2 * (F.sc.r : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = 4 * (F.sc.r : ℝ) ^ 2 := by ring
  have Kc0 : 0 ≤ Kc * Real.log F.sc.R := hKb.trans hK
  have r2 : (F.sc.r : ℝ) ≤ (F.sc.r : ℝ) ^ 2 := by nlinarith
  have b1 : Kb * (1 + (F.sc.r : ℝ) / 200) ^ 2 ≤ Kc * Real.log F.sc.R * (4 * (F.sc.r : ℝ) ^ 2) :=
    calc Kb * (1 + (F.sc.r : ℝ) / 200) ^ 2 ≤ Kc * Real.log F.sc.R * (1 + (F.sc.r : ℝ) / 200) ^ 2 :=
          mul_le_mul_of_nonneg_right hK (sq_nonneg _)
      _ ≤ Kc * Real.log F.sc.R * (4 * (F.sc.r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left sq Kc0
  have b2 : (ringWidth F c : ℝ) ≤ (F.sc.r : ℝ) ^ 2 * Real.log F.sc.R := by
    have : (F.sc.r : ℝ) ^ 2 ≤ (F.sc.r : ℝ) ^ 2 * Real.log F.sc.R :=
      le_mul_of_one_le_right (sq_nonneg _) hlog
    linarith
  have bracket : Kb * (1 + (F.sc.r : ℝ) / 200) ^ 2 + ringWidth F c ≤
      (4 * Kc + 1) * (F.sc.r : ℝ) ^ 2 * Real.log F.sc.R := by nlinarith [b1, b2]
  have B0 : 0 ≤ Kb * (1 + (F.sc.r : ℝ) / 200) ^ 2 + ringWidth F c :=
    add_nonneg (mul_nonneg hKb (sq_nonneg _)) (Nat.cast_nonneg _)
  unfold holeMass
  calc (F.centres.card : ℝ) * (1 + 1600 * F.sc.L) ^ d *
        (Kb * (1 + (F.sc.r : ℝ) / 200) ^ 2 + ringWidth F c)
      ≤ Jstar * (1 + 1600 * F.sc.L) ^ d *
        (Kb * (1 + (F.sc.r : ℝ) / 200) ^ 2 + ringWidth F c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard G0) B0
    _ ≤ Jstar * (1 + 1600 * F.sc.L) ^ d *
        ((4 * Kc + 1) * (F.sc.r : ℝ) ^ 2 * Real.log F.sc.R) :=
        mul_le_mul_of_nonneg_left bracket
          (mul_nonneg ((Nat.cast_nonneg _).trans hcard) G0)

/-- `fine_potential_live` with the `holeBound` hypothesis discharged. -/
theorem fine_potential_live_hole {J Kb : ℝ} (hyp : RingHyp F c R J Kb) (w : Word) (n : ℕ)
    (liveTick : n < clock P F w)
    (step : ∀ (row : Rows I L) z, dist (tick T row z).1 z.1 ≤ J)
    (lat : ∀ j, absoluteCell P w j ∈ F.lattice)
    (A : Finset (Cell d)) (seen : ∀ u ∈ A, ∃ j ≤ n, Y w j = u)
    (A5 : ∀ u ∈ A, u ∈ outsideHoles F.centres (5 * F.sc.r))
    (outer : ∀ u ∈ A, ‖u‖ ≤ (F.sc.t + 4 * F.δ) * F.sc.R)
    (y : Cell d) (pole : ‖y‖ ≤ (F.sc.t - F.sc.ξ / 2) * F.sc.R)
    {b gap : ℝ} (hb : 0 < b) (hg : 0 < gap) (fits : ‖y‖ + gap ≤ F.sc.t * F.sc.R)
    (hc : 0 < F.sc.D * (F.sc.r : ℝ)) (Kloc : ℝ)
    (localBound : potentialAt (A.filter (fun u => ‖u - y‖ < b)) y ≤ Kloc) :
    potentialAt A y ≤ Kloc + holeMass F c Kb / b ^ 2 +
      (1 + (F.sc.D * (F.sc.r : ℝ)) ^ 2 / b ^ 2) * (F.sc.Clog * Real.log F.sc.R) +
      (F.bandConstant * (F.sc.R : ℝ) ^ 2 * Real.log F.sc.R) / gap ^ 2 := by
  have count := hole_count_live P F hyp w n liveTick step lat A seen A5
  refine fine_potential_live P F w n liveTick A seen outer y pole hb hg fits hc Kloc
    (holeMass F c Kb) localBound ?_
  refine le_trans ?_ count
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro u hu
  rw [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, hu.2.2⟩

/-- `coarse_potential_live` with the `holeBound` hypothesis discharged. -/
theorem coarse_potential_live_hole {J Kb : ℝ} (hyp : RingHyp F c R J Kb) (w : Word) (n : ℕ)
    (liveTick : n < clock P F w)
    (step : ∀ (row : Rows I L) z, dist (tick T row z).1 z.1 ≤ J)
    (lat : ∀ j, absoluteCell P w j ∈ F.lattice)
    (A : Finset (Cell d)) (seen : ∀ u ∈ A, ∃ j ≤ n, Y w j = u)
    (A5 : ∀ u ∈ A, u ∈ outsideHoles F.centres (5 * F.sc.r))
    (outer : ∀ u ∈ A, ‖u‖ ≤ (F.sc.t + 4 * F.δ) * F.sc.R)
    (y : Cell d) {b : ℝ} (hb : 0 < b) (Kloc : ℝ)
    (localBound : potentialAt (A.filter (fun u => ‖u - y‖ ≤ b)) y ≤ Kloc) :
    potentialAt A y ≤ Kloc + (F.sc.Clog * (F.sc.R : ℝ) ^ 2 * Real.log F.sc.R + holeMass F c Kb +
      F.bandConstant * (F.sc.R : ℝ) ^ 2 * Real.log F.sc.R) / b ^ 2 :=
  coarse_potential_live P F w n liveTick A seen outer y hb Kloc (holeMass F c Kb) localBound
    (hole_count_live P F hyp w n liveTick step lat A seen A5)

/-- The recorded cells of the policy state at tick `n`, centred at `c`, are visited positions. -/
theorem policyCells_seen (w : Word) (n : ℕ) (fit : n ≤ N + 1 + (hScale (R : ℝ) + 1)) :
    ∀ u ∈ policyCells (policyAt P ((List.ofFn w).take n)), ∃ j ≤ n, Y w j = u - c := by
  intro u hu
  have recordEq : through P w n = (policyAt P ((List.ofFn w).take n)).2 ++
      [(policyAt P ((List.ofFn w).take n)).1] := through_eq_policy_record P w n fit
  unfold policyCells at hu
  rw [Finset.mem_insert] at hu
  rcases hu with rfl | hmem
  · exact ⟨n, le_rfl, rfl⟩
  · rw [List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨st, hst, rfl⟩ := hmem
    have mem : st ∈ through P w n := by
      rw [recordEq]
      exact List.mem_append_left _ hst
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
    have index : (through P w n)[j]? = some st :=
      (List.getElem?_eq_getElem hj).trans (congrArg some eq)
    rw [through_length] at hj
    have st_eq := Option.some.inj (index.symm.trans (through_get P w (by omega : j ≤ n)))
    refine ⟨j, by omega, ?_⟩
    subst st_eq
    rfl

/-- **The hole bound for the actual restricted policy cells.**  `x = policyAt P (take n)` is the policy
state at tick `n < clock`, `D` a comparison region in absolute coordinates, `U = (policyCells x).filter (· ∈ D)`
the restricted cells used by `policy_attempt_of_potential`.  The pole is the absolute current cell
`x.1.1`.  Only the local potential inside `b` remains an input. -/
theorem policy_cells_potential_fine {J Kb : ℝ} (hyp : RingHyp F c R J Kb) (w : Word) (n : ℕ)
    (nfit : n ≤ N + 1 + (hScale (R : ℝ) + 1)) (liveTick : n < clock P F w)
    (step : ∀ (row : Rows I L) z, dist (tick T row z).1 z.1 ≤ J)
    (lat : ∀ j, absoluteCell P w j ∈ F.lattice) (D : Set (Cell d))
    (hD : ∀ u ∈ D, u - c ∈ outsideHoles F.centres (5 * F.sc.r) ∧
      ‖u - c‖ ≤ (F.sc.t + 4 * F.δ) * F.sc.R)
    (pole : ‖(policyAt P ((List.ofFn w).take n)).1.1 - c‖ ≤ (F.sc.t - F.sc.ξ / 2) * F.sc.R)
    {b gap : ℝ} (hb : 0 < b) (hg : 0 < gap)
    (fits : ‖(policyAt P ((List.ofFn w).take n)).1.1 - c‖ + gap ≤ F.sc.t * F.sc.R)
    (hc : 0 < F.sc.D * (F.sc.r : ℝ)) (Kloc : ℝ)
    (localBound : potentialAt (((policyCells (policyAt P ((List.ofFn w).take n))).filter
        (fun u => u ∈ D)).filter (fun u => ‖u - (policyAt P ((List.ofFn w).take n)).1.1‖ < b))
        (policyAt P ((List.ofFn w).take n)).1.1 ≤ Kloc) :
    potentialAt ((policyCells (policyAt P ((List.ofFn w).take n))).filter (fun u => u ∈ D))
        (policyAt P ((List.ofFn w).take n)).1.1 ≤
      Kloc + holeMass F c Kb / b ^ 2 +
        (1 + (F.sc.D * (F.sc.r : ℝ)) ^ 2 / b ^ 2) * (F.sc.Clog * Real.log F.sc.R) +
        (F.bandConstant * (F.sc.R : ℝ) ^ 2 * Real.log F.sc.R) / gap ^ 2 := by
  obtain ⟨U, hU⟩ : ∃ U : Finset (Cell d), U = (policyCells (policyAt P ((List.ofFn w).take n))).filter
      (fun u => u ∈ D) := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ x0 : Cell d, x0 = (policyAt P ((List.ofFn w).take n)).1.1 := ⟨_, rfl⟩
  rw [← hU, ← hx0] at localBound ⊢
  rw [← hx0] at pole fits
  have memU : ∀ u, u ∈ U ↔ u ∈ policyCells (policyAt P ((List.ofFn w).take n)) ∧ u ∈ D := by
    intro u
    rw [hU, Finset.mem_filter]
  rw [← potentialAt_image_sub U c x0]
  refine fine_potential_live_hole P F hyp w n liveTick step lat (U.image (fun u => u - c))
    ?_ ?_ ?_ (x0 - c) pole hb hg fits hc Kloc ?_
  · intro v hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hv
    obtain ⟨j, hj, hY⟩ := policyCells_seen P w n nfit u ((memU u).1 hu).1
    exact ⟨j, hj, by rw [hY]; exact huv⟩
  · intro v hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hv
    have huv' : u - c = v := huv
    rw [← huv']
    exact (hD u ((memU u).1 hu).2).1
  · intro v hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hv
    have huv' : u - c = v := huv
    rw [← huv']
    exact (hD u ((memU u).1 hu).2).2
  · have mono : potentialAt (((U.image (fun u => u - c))).filter (fun v => ‖v - (x0 - c)‖ < b)) (x0 - c) ≤
        potentialAt ((U.filter (fun u => ‖u - x0‖ < b)).image (fun u => u - c)) (x0 - c) := by
      apply potentialAt_mono
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hv.1
      have huv' : u - c = v := huv
      refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩, huv'⟩
      have := hv.2
      rw [← huv', sub_sub_sub_cancel_right] at this
      exact this
    rw [potentialAt_image_sub] at mono
    exact mono.trans localBound

end OuterEntrance
end ORRW.Theorem11.Coupling
