/-
  Task 64, part 1.  The corrected hole event of an excursion window and the excursion consumer that uses it.

  The stopping rule `violationStop` is the first violation of the log-occupation inequality.  It does not
  constrain the walk after it leaves `excRegion`, so `excHole` (a hit of the closed `5r`-ball at ANY tick
  `i ≤ 2R²` with `s + i < T`) can include later hits beyond what the comparison `tracksUntil` controls (it only
  tracks the walk while all earlier ticks are in the region).  `excHoleFirst` keeps only hits at a tick whose
  earlier ticks of the window are all in the region: the tick `i` is then the first tick at which the walk
  leaves `excRegion` by entering the closed `5r`-ball, or an earlier-exit-free hit.  `excHoleFirst ⊆ excHole`.

  Declarations in this module:
  * `excHoleFirst_subset`;
  * `tube_success_first`: `tube_success` with `v ∉ excHoleFirst` in place of `v ∉ excHole` (minimal
    counterexample for the first tick that leaves the region);
  * `HoleMassFirst`, `excursionTrialsFirst`, `policy_excursion_inputs_first`: the Task 62 assembly for the
    corrected event, unchanged otherwise;
  * `HoleMass.first`: the old `HoleMass` implies `HoleMassFirst` (same `q`).
-/
import PolicyExcursionTubeCap

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

section Defs

variable {d : ℕ} {Ω H : Type*}

/-- **The corrected hole event of one window**: the walk hits the closed `5r`-ball of a centre at a tick
`s + i < T`, `i ≤ m`, all earlier ticks `s + k`, `k < i`, of the window being in `region`.  The tick `i` is
the first tick of the window that is not both in `region` and (hence) outside the `5r`-balls. -/
def excHoleFirst (centres : Finset (EuclideanSpace ℝ (Fin d))) (r : ℕ)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (region : Set (EuclideanSpace ℝ (Fin d)))
    (s m : ℕ) : Set Ω :=
  {v | ∃ i ≤ m, s + i < T v ∧ (∀ k < i, Y v (s + k) ∈ region) ∧
    ∃ u ∈ centres, dist (Y v (s + i)) u ≤ 5 * (r : ℝ)}

theorem excHoleFirst_subset (centres : Finset (EuclideanSpace ℝ (Fin d))) (r : ℕ)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (region : Set (EuclideanSpace ℝ (Fin d)))
    (s m : ℕ) : excHoleFirst centres r Y T region s m ⊆ excHole centres r Y T s m := by
  rintro v ⟨i, him, hiT, _, u, hu, hd⟩
  exact ⟨i, him, hiT, u, hu, hd⟩

/-- The corrected hole mass of one window: same atoms and conditioning as `HoleMass`. -/
def HoleMassFirst [MeasurableSpace Ω] (μ : Measure Ω) (hist : ℕ → Ω → H) (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d))
    (T : Ω → ℕ) (centres : Finset (EuclideanSpace ℝ (Fin d))) (r R : ℕ)
    (region : Set (EuclideanSpace ℝ (Fin d)))
    (reg : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) (q : ℝ) : Prop :=
  ∀ j w, μ (observedAt hist (excStart reg ρ Y T j) ⁻¹'
      {observedAt hist (excStart reg ρ Y T j) w}) ≠ 0 →
    excStart reg ρ Y T j w < T w →
    (ProbabilityTheory.cond μ (observedAt hist (excStart reg ρ Y T j) ⁻¹'
        {observedAt hist (excStart reg ρ Y T j) w})).real
      (excHoleFirst centres r Y T region (excStart reg ρ Y T j w) (2 * R ^ 2)) ≤ q

theorem HoleMass.first [MeasurableSpace Ω] {μ : Measure Ω} {hist : ℕ → Ω → H} {Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)}
    {T : Ω → ℕ} {centres : Finset (EuclideanSpace ℝ (Fin d))} {r R : ℕ}
    {region reg : Set (EuclideanSpace ℝ (Fin d))} {ρ q : ℝ}
    (h : HoleMass μ hist Y T centres r R reg ρ q) : HoleMassFirst μ hist Y T centres r R region reg ρ q := by
  intro j w hμ hs
  refine le_trans ?_ (h j w hμ hs)
  exact measureReal_mono (excHoleFirst_subset _ _ _ _ _ _ _) (measure_ne_top _ _)

end Defs

section Tube

variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]

/-- **A tracked tube path gives score `1`.**  Along the window of length `m = 2R²` from the start
`s = excStart j v`, if the walk never comes within `5r` of a centre before a previous exit (`v ∉ excHoleFirst`), the Brownian path
is in the tube and the walk tracks it through the stop, then the excursion either ends at `T` or stays in
`B_{(t+ξ/2)R}` for the whole window and then has `R²` visits to `B_R`. -/
theorem tube_success_first (B : OccupationBrownian d Ξ) (reg region : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ) (centres : Finset (EuclideanSpace ℝ (Fin d))) (r R : ℕ)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (t ξ : ℝ) (j : ℕ) (v : Ω) (b : Ξ)
    (hR : 1 ≤ R) (hξ1 : ξ ≤ 1)
    (hε : ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8)
    (hreg : ∀ y ∈ reg, ‖y‖ ≤ t * R) (hρ : t * R + ξ * R / 4 ≤ ρ)
    (hin : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ t * R + ξ * R / 4 →
      (∀ u ∈ centres, 5 * (r : ℝ) < dist y u) → y ∈ region)
    (hx : Y v (excStart reg ρ Y T j v) ∈ reg)
    (hnh : v ∉ excHoleFirst centres r Y T region (excStart reg ρ Y T j v) (2 * R ^ 2))
    (htube : b ∈ excTube B (ξ * R / 8) R (2 * R ^ 2) (Y v (excStart reg ρ Y T j v)))
    (htrack : tracksUntil B Y T region (excStart reg ρ Y T j v) (2 * R ^ 2) v b) :
    excScore reg ρ Y T R j v = 1 := by
  have Rpos : (0 : ℝ) < R := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hξR : ξ * R ≤ R := by nlinarith [mul_nonneg (sub_nonneg.2 hξ1) Rpos.le]
  have hge := excEnd_ge reg ρ Y T j v
  have hexit := excEnd_exit reg ρ Y T j v
  unfold excScore excVisits
  generalize excEnd reg ρ Y T j v = e at hge hexit ⊢
  generalize excStart reg ρ Y T j v = s at hge hx hnh htube htrack ⊢
  generalize hbase : Y v s = x at hx htube
  have hxn : ‖x‖ ≤ t * R := hreg x hx
  have normOf : ∀ k, dist (Y v (s + k)) (x + lineTo R x k) ≤ ξ * R / 4 →
      ‖Y v (s + k)‖ ≤ ‖x‖ + ξ * R / 4 := by
    intro k hk
    have e2 : x + lineTo R x k + (Y v (s + k) - (x + lineTo R x k)) = Y v (s + k) := by abel
    have e1 := norm_add_le (x + lineTo R x k) (Y v (s + k) - (x + lineTo R x k))
    rw [e2] at e1
    rw [dist_eq_norm] at hk
    have e3 := norm_add_lineTo_le R hR x k
    linarith
  have claim : ∀ i, i ≤ 2 * R ^ 2 → s + i ≤ T v →
      dist (Y v (s + i)) (x + lineTo R x i) ≤ ξ * R / 4 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro him hiT
      have inreg : ∀ k < i, Y v (s + k) ∈ region := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨k0, ⟨hk0i, hk0n⟩, hmin⟩ : ∃ k0, (k0 < i ∧ Y v (s + k0) ∉ region) ∧
            ∀ k < k0, ¬ (k < i ∧ Y v (s + k) ∉ region) :=
          ⟨Nat.find hcon, Nat.find_spec hcon, fun k hk => Nat.find_min hcon hk⟩
        have hk' := ih k0 hk0i (by omega) (by omega)
        have hnorm : ‖Y v (s + k0)‖ ≤ t * R + ξ * R / 4 := by
          have := normOf k0 hk'
          linarith
        have hhit : ∃ u ∈ centres, dist (Y v (s + k0)) u ≤ 5 * (r : ℝ) := by
          by_contra hno
          push_neg at hno
          exact hk0n (hin _ hnorm hno)
        obtain ⟨u, hu, hd5⟩ := hhit
        refine hnh ⟨k0, by omega, by omega, fun k hk => ?_, u, hu, hd5⟩
        by_contra hnot
        exact hmin k hk ⟨by omega, hnot⟩
      have htr := htrack i him hiT inreg
      rw [hbase] at htr
      have hb := htube i him
      have h1 : dist (x + B.path (i : ℝ) b) (x + lineTo R x i) ≤ ξ * R / 8 := by
        rw [dist_add_left, dist_eq_norm]
        exact hb
      calc dist (Y v (s + i)) (x + lineTo R x i)
          ≤ dist (Y v (s + i)) (x + B.path (i : ℝ) b) +
            dist (x + B.path (i : ℝ) b) (x + lineTo R x i) := dist_triangle _ _ _
        _ ≤ ξ * R / 4 := by linarith
  have noexit : ∀ u, s < u → u ≤ s + 2 * R ^ 2 → u < T v → ‖Y v u‖ ≤ ρ := by
    intro u hu1 hu2 hu3
    have hc := claim (u - s) (by omega) (by omega)
    have hn := normOf (u - s) hc
    have hus : s + (u - s) = u := by omega
    rw [hus] at hn
    linarith
  have hok : T v ≤ s ∨ T v ≤ e ∨
      R ^ 2 ≤ (Finset.filter (fun u => ‖Y v u‖ < (R : ℝ)) (Finset.Ico s e)).card := by
    by_cases hT : T v ≤ e
    · exact Or.inr (Or.inl hT)
    · right
      right
      have hlt : e < T v := not_le.1 hT
      have hbig : s + 2 * R ^ 2 + 1 ≤ e := by
        apply Nat.lt_of_not_ge
        intro hle
        rcases hexit with h | h
        · exact hT h
        · exact absurd h (not_lt.2 (noexit e (by omega) hle hlt))
      have sub : Finset.Ico (s + R ^ 2) (s + R ^ 2 + R ^ 2) ⊆
          Finset.filter (fun u => ‖Y v u‖ < (R : ℝ)) (Finset.Ico s e) := by
        intro u hu
        rw [Finset.mem_Ico] at hu
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hc := claim (u - s) (by omega) (by omega)
        have hus : s + (u - s) = u := by omega
        rw [hus, add_lineTo_eq_zero R hR x (by omega : R ^ 2 ≤ u - s), dist_zero_right] at hc
        linarith
      calc R ^ 2 = (Finset.Ico (s + R ^ 2) (s + R ^ 2 + R ^ 2)).card := by simp
        _ ≤ _ := Finset.card_le_card sub
  exact if_pos hok

end Tube

section Assembly

variable {d : ℕ} {Ω H Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- **The excursion trials** (field `exc` of `LogOccupationInputs`). -/
noncomputable def excursionTrialsFirst (μ : Measure Ω) (hist : ℕ → Ω → H)
    (Y : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : Ω → ℕ) (B : OccupationBrownian d Ξ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ L κ : ℝ) (r R : ℕ)
    (hd : HistData hist Y T) (hR : 1 ≤ R) (hr : r ≤ R) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hL : 5 ≤ L) (hκ : κ ≤ 1)
    (hε : ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8) (p q : ℝ)
    (tubeMass : TubeMass B t ξ R p)
    (holeMass : HoleMassFirst μ hist Y T centres r R (excRegion centres t ξ r R)
      (excEntry centres t L r R) ((t + ξ / 2) * R) q)
    (hp : κ + 4 * (((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) + q) ≤ p) :
    OccupationTrials μ hist Y T (excRegion centres t ξ r R) r R B κ where
  start := excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T
  stopping := excStart_stop _ _ Y T hd
  score := excScore (excEntry centres t L r R) ((t + ξ / 2) * R) Y T R
  size := fun j w => excScore_size _ _ Y T R j w
  known := fun j w v h => excScore_known _ _ Y T hd R j h
  localTest := by
    intro j w s E ν hμ
    by_cases hs : excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w < T w
    · right
      have hq := excStart_spec (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w
      have hentry : Y w (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w) ∈
          excEntry centres t L r R := by
        rcases hq with ⟨_, h⟩ | h
        · exact h
        · exact absurd h (not_le.2 hs)
      have hxn : ‖Y w s‖ ≤ t * R := excEntry_norm centres r R hentry
      refine ⟨hs, excEntry_subset centres r R hξ.le hL hentry, 2 * R ^ 2, ?_, ?_, ?_⟩
      · have := Nat.pow_le_pow_left hr 2
        omega
      · omega
      · have h1 := tubeMass (Y w s) hxn
        have h2 : ν.real (excHoleFirst centres r Y T (excRegion centres t ξ r R) s (2 * R ^ 2)) ≤ q := holeMass j w hμ hs
        refine scoreProxyOfTube B ν E (excHoleFirst centres r Y T (excRegion centres t ξ r R) s (2 * R ^ 2)) Y T
          (excRegion centres t ξ r R) s (2 * R ^ 2)
          (excScore (excEntry centres t L r R) ((t + ξ / 2) * R) Y T R j) κ
          (excTube B (ξ * R / 8) R (2 * R ^ 2) (Y w s))
          (excTube_measurable B (ξ * R / 8) R (2 * R ^ 2) (Y w s)) ?_ ?_ ?_
        · linarith
        · intro v _
          exact excScore_nonneg _ _ Y T R j v
        · intro v hv hvD b hb htrack
          have hv' : observedAt hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j) v =
              observedAt hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j) w := hv
          have hvs : excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v =
              excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w := congrArg Prod.fst hv'
          have h2' : hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v) v =
              hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w) w :=
            congrArg Prod.snd hv'
          rw [hvs] at h2'
          have hY' : Y v (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w) =
              Y w (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w) :=
            hd.walk _ v w h2' _ le_rfl
          have hx' : Y v (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v) ∈
              excEntry centres t L r R := by
            rw [hvs, hY']
            exact hentry
          have hnh' : v ∉ excHoleFirst centres r Y T (excRegion centres t ξ r R)
              (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v) (2 * R ^ 2) := by
            rw [hvs]
            exact hvD
          have htube' : b ∈ excTube B (ξ * R / 8) R (2 * R ^ 2)
              (Y v (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v)) := by
            rw [hvs, hY']
            exact hb
          have htrack' : tracksUntil B Y T (excRegion centres t ξ r R)
              (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v) (2 * R ^ 2) v b := by
            rw [hvs]
            exact htrack
          have key := tube_success_first B (excEntry centres t L r R) (excRegion centres t ξ r R)
            ((t + ξ / 2) * R) centres r R Y T t ξ j v b hR hξ1 hε
            (fun y hy => excEntry_norm centres r R hy)
            (by nlinarith [mul_pos hξ (Nat.cast_pos.2 (by omega : 0 < R) : (0 : ℝ) < R)])
            (fun y h1 h2 => excRegion_of_norm centres r R hξ y h1 h2) hx' hnh' htube' htrack'
          exact key.ge
    · left
      intro v hv
      have hv' : observedAt hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j) v =
          observedAt hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j) w := hv
      have hvs : excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v =
          excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w := congrArg Prod.fst hv'
      have h2' : hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j v) v =
          hist (excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w) w :=
        congrArg Prod.snd hv'
      rw [hvs] at h2'
      have hTv : T v ≤ excStart (excEntry centres t L r R) ((t + ξ / 2) * R) Y T j w :=
        (hd.stop _ v w h2').2 (not_lt.1 hs)
      have one : excScore (excEntry centres t L r R) ((t + ξ / 2) * R) Y T R j v = 1 := by
        unfold excScore
        exact if_pos (Or.inl (by rw [hvs]; exact hTv))
      change κ ≤ excScore (excEntry centres t L r R) ((t + ξ / 2) * R) Y T R j v
      rw [one]
      exact hκ

end Assembly

section Final

variable {d : ℕ} {I L : Type*} [MeasurableSpace L]

/-- **Fields `exc`, `N`, `visits`, `paid`, `parentCap` of `LogOccupationInputs`** for the stopped policy
record, the fixed list `centres` of holes and the Brownian law `B`.  The two remaining analytic estimates
are the hypotheses `tubeMass` (Brownian) and `holeMass` (walk side); the cap on the controller visits is
`hM`. -/
theorem policy_excursion_inputs_first {Ξ : Type*} [MeasurableSpace Ξ]
    (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (policy : CoverPolicy T i R N c C) (hu : C.S.u = c) (hRC : C.S.R = (R : ℝ))
    (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) (B : OccupationBrownian d Ξ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh D Clog κ p q C₀ : ℝ) (r : ℕ)
    (hR : 1 ≤ R) (hr : r ≤ R) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hL : 5 ≤ Lh) (hκ : κ ≤ 1)
    (hε : ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8)
    (tubeMass : TubeMass B t ξ R p)
    (holeMass : HoleMassFirst μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
      (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
        (policyHorizon T i R N c C policy) centres)
      centres r R (excRegion centres t ξ r R) (excEntry centres t Lh r R) ((t + ξ / 2) * R) q)
    (hp : κ + 4 * (((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) + q) ≤ p)
    (hM : (C.M : ℝ) + 1 ≤ (R : ℝ) ^ 2 * (C₀ * Real.log R)) :
    ∃ (exc : OccupationTrials μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
        (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
          (policyHorizon T i R N c C policy) centres)
        (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B κ)
      (Nn : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
      (visits : ℕ → (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℝ),
      (∀ n w, n < Nn w →
        (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
          (∑ j ∈ Finset.range n, visits j w) + 2 * (R : ℝ) ^ 2) ∧
      (∀ n w, n < Nn w →
        (∑ j ∈ Finset.range n, visits j w) ≤ (R : ℝ) ^ 2 * (C₀ * Real.log R)) := by
  set sc : OccScale := ⟨t, ξ, Lh, D, Clog, r, R⟩
  set Y := policyPath T i R N c C policy
  set T₀ := policyHorizon T i R N c C policy
  have hd := policyHistData T i R N c C policy sc centres
  let exc := excursionTrialsFirst μ (fun s w => policyHist R w s) Y
    (violationStop sc Y T₀ centres) B centres t ξ Lh κ r R hd hR hr hξ hξ1 hL hκ hε p q
    tubeMass holeMass hp
  have capT : ∀ w, (occBall Y (violationStop sc Y T₀ centres) R w : ℝ) ≤
      (R : ℝ) ^ 2 * (C₀ * Real.log R) := by
    intro w
    have h1 : occBall Y (violationStop sc Y T₀ centres) R w ≤ C.M + 1 :=
      (card_filter_mono _ (Finset.range_subset.2 (violationStop_le sc Y T₀ centres w))).trans
        (policy_occBall_le T i R N c C policy hu hRC w)
    have h2 : (occBall Y (violationStop sc Y T₀ centres) R w : ℝ) ≤ (C.M : ℝ) + 1 := by
      exact_mod_cast h1
    exact h2.trans hM
  refine ⟨exc, excCount (excEntry centres t Lh r R) ((t + ξ / 2) * R) Y
      (violationStop sc Y T₀ centres),
    fun j w => (excVisits (excEntry centres t Lh r R) ((t + ξ / 2) * R) Y
      (violationStop sc Y T₀ centres) R j w : ℝ), ?_, ?_⟩
  · intro n w hn
    exact excPaid (excEntry centres t Lh r R) ((t + ξ / 2) * R) Y (violationStop sc Y T₀ centres)
      R n w hn
  · intro n w hn
    exact excParentCap (excEntry centres t Lh r R) ((t + ξ / 2) * R) Y
      (violationStop sc Y T₀ centres) R _ capT n w hn

/-- **`policy_excursion_inputs` without the `tubeMass` premise.**  `p := tubeP d t ξ`, the scale threshold is
`tubeR0 d t ξ ≤ R`; every other hypothesis is that of `policy_excursion_inputs`. -/
theorem policy_excursion_inputs_tube_first {Ξ : Type*} [MeasurableSpace Ξ]
    (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (policy : CoverPolicy T i R N c C) (hu : C.S.u = c) (hRC : C.S.R = (R : ℝ))
    (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) (B : OccupationBrownian d Ξ)
    (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh D Clog κ q C₀ : ℝ) (r : ℕ)
    (hd : 1 ≤ d) (hR0 : tubeR0 d t ξ ≤ R) (hr : r ≤ R) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hL : 5 ≤ Lh) (hκ : κ ≤ 1)
    (hε : ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8)
    (holeMass : HoleMassFirst μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
      (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
        (policyHorizon T i R N c C policy) centres)
      centres r R (excRegion centres t ξ r R) (excEntry centres t Lh r R) ((t + ξ / 2) * R) q)
    (hp : κ + 4 * (((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) + q) ≤ tubeP d t ξ)
    (hM : (C.M : ℝ) + 1 ≤ (R : ℝ) ^ 2 * (C₀ * Real.log R)) :
    ∃ (exc : OccupationTrials μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
        (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
          (policyHorizon T i R N c C policy) centres)
        (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B κ)
      (Nn : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
      (visits : ℕ → (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℝ),
      (∀ n w, n < Nn w →
        (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
          (∑ j ∈ Finset.range n, visits j w) + 2 * (R : ℝ) ^ 2) ∧
      (∀ n w, n < Nn w →
        (∑ j ∈ Finset.range n, visits j w) ≤ (R : ℝ) ^ 2 * (C₀ * Real.log R)) :=
  policy_excursion_inputs_first T i R N c C policy hu hRC μ B centres t ξ Lh D Clog κ (tubeP d t ξ) q C₀ r
    ((tubeR0_ge_one d t hξ).trans hR0) hr hξ hξ1 hL hκ hε (tubeMass_uniform hd hξ B hR0) holeMass hp hM


end Final

section Cap

variable {d : ℕ} {I L : Type*} [MeasurableSpace L]

/-- The five excursion fields for the actual controller tests, with the Brownian tube probability and the visit cap supplied. -/
theorem policy_excursion_inputs_tube_of_window_tests_first {Ξ : Type*} [MeasurableSpace Ξ]
    (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (Cv Kc : ℝ)
    (count : ℕ) (lat : Set (Cell d)) (hCv : 0 ≤ Cv) (hR : 2 ≤ R) :
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (policy : CoverPolicy T i R N c C)
      (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) (B : OccupationBrownian d Ξ)
      (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh D Clog κ q : ℝ) (r : ℕ),
      1 ≤ d → tubeR0 d t ξ ≤ R → r ≤ R → 0 < ξ → ξ ≤ 1 → 5 ≤ Lh → κ ≤ 1 →
      ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8 →
      HoleMassFirst μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
        (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
          (policyHorizon T i R N c C policy) centres)
        centres r R (excRegion centres t ξ r R) (excEntry centres t Lh r R) ((t + ξ / 2) * R) q →
      κ + 4 * (((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) + q) ≤ tubeP d t ξ →
      ∃ (exc : OccupationTrials μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
          (violationStop ⟨t, ξ, Lh, D, Clog, r, R⟩ (policyPath T i R N c C policy)
            (policyHorizon T i R N c C policy) centres)
          (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B κ)
        (Nn : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
        (visits : ℕ → (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℝ),
        (∀ n w, n < Nn w →
          (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
            (∑ j ∈ Finset.range n, visits j w) + 2 * (R : ℝ) ^ 2) ∧
        (∀ n w, n < Nn w →
          (∑ j ∈ Finset.range n, visits j w) ≤ (R : ℝ) ^ 2 * ((Cv + 1) * Real.log R)) := by
  intro C policy μ B centres t ξ Lh D Clog κ q r hd hR0 hr hξ hξ1 hL hκ hε hole hp
  exact policy_excursion_inputs_tube_first T i R N c C policy rfl rfl μ B centres t ξ Lh D Clog κ q
    (Cv + 1) r hd hR0 hr hξ hξ1 hL hκ hε hole hp
    (policyWindowTests_excursion_cap R c Cv Kc count lat hCv hR)

end Cap

#print axioms excHoleFirst_subset
#print axioms HoleMass.first
#print axioms tube_success_first
#print axioms excursionTrialsFirst
#print axioms policy_excursion_inputs_first
#print axioms policy_excursion_inputs_tube_first
#print axioms policy_excursion_inputs_tube_of_window_tests_first

end ORRW.Theorem11.Coupling
