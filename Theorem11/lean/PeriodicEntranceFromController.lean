import PeriodicGreenBrownianRealization
import GreenStepFamily

/-!
# The entrance premise of the periodic Green theorem from the controller induction

The controller induction and entrance comparison for the normalized periodic table.

Contents.

1. Table facts for `S = changeCoordinates W Γ.table`: `noLoop`, `holdHalf`, the step bound `J`.
2. `freshData_of_childData`: `FreshData` at scale `j` from `ChildData` at `j / 20`.
3. `EntranceAtScale`: the body of `entrance_failure_scale_of_child_policies` after `∀ᶠ b`.
   `entranceAtScale_eventually_periodic` instantiates that theorem for the transformed table.
4. `entranceFamily_of_supply`: `EntranceFailureFam` (constant `1`, factor `b^(-100)` times the
   entrance probability, untouched) at a scale `k` from the controller supply.
5. `controllerSupply_of_induction`: the supply from `all_estimates_earlier_gr`, with the open
   induction steps stated as hypotheses.
6. `periodic_fresh_green_of_controller_induction`: `periodic_fresh_green_of_controller_inputs`
   without the splice and entrance premises.  It keeps two named inputs, `hind` and `uni`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock TypeSynchronization
open ORRW.ControllerWindowPredicates ORRW.ChildRestriction ORRW.Theorem11.Occupation

/-! ## 1. Table facts in normalized coordinates -/

theorem holdHalf_of_positiveRate {G I L : Type*} [AddCommGroup G] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table G I L}
    (hT : PositiveRateTable T) (i : I) :
    (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none} := by
  classical
  let B := (activeLabels T i)ᶜ
  have eqn : {l | T i l=none} = (B : Set L) := by ext l; simp [B,activeLabels]
  have size := hT.halfUnused i
  have card : Fintype.card L ≤ 2*B.card := by rw [Finset.card_compl]; omega
  have sizeR : (Fintype.card L : ℝ) ≤ 2*(B.card:ℝ) := by exact_mod_cast card
  have den : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [eqn,measureReal_def,PMF.toMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply,Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_inv]
  rw [← div_eq_mul_inv,le_div_iff₀ den]
  linarith

theorem noLoop_changeCoordinates {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (nl : ∀ i l, T i l ≠ some (0,i)) (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) :
    ∀ i l, changeCoordinates W T i l ≠ some (0,i) := by
  intro i l hit
  cases ht : T i l with
  | none => simp [changeCoordinates,ht] at hit
  | some pair =>
    rcases pair with ⟨g,j⟩
    have eqn : Matrix.toEuclideanLin W g = 0 ∧ j = i := by
      simpa [changeCoordinates,ht] using hit
    let e := matrixCellEquiv W inv
    have ge : g = 0 := e.injective (eqn.1.trans e.map_zero.symm)
    exact nl i l (by rw [ht,ge,eqn.2])

theorem holdHalf_changeCoordinates {d : ℕ} {I L : Type*} [Fintype L] [Nonempty L]
    [MeasurableSpace L] (T : Table (Cell d) I L) (W : Matrix (Fin d) (Fin d) ℝ)
    (hh : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none}) :
    ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real
      {l | changeCoordinates W T i l = none} := by
  intro i
  have same : {l | changeCoordinates W T i l = none} = {l | T i l = none} := by
    ext l
    simp only [Set.mem_setOf_eq]
    cases h : T i l <;> simp [changeCoordinates, h]
  rw [same]
  exact hh i

/-- The edge bound gives the one-tick displacement bound used by the entrance theorem. -/
theorem tick_step_of_edge {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (J : ℝ) (J0 : 0 ≤ J)
    (edge : ∀ i l u b, T i l = some (u,b) → ‖u‖ ≤ J) :
    ∀ (row : Rows I L) (z : Cell d × I × Marks (Cell d) I), ‖(tick T row z).1 - z.1‖ ≤ J := by
  intro r z
  rcases z with ⟨x,i,H⟩
  cases ht : T i (r i).1 with
  | none => simpa [tick,localTick,ht] using J0
  | some edge =>
    rcases edge with ⟨g,j⟩
    by_cases yes : s((0,i),(g,j)) ∈ H ∨ (r i).2=true
    · simpa [tick,localTick,ht,yes] using edge i _ g j ht
    · simpa [tick,localTick,ht,yes] using J0

/-! ## 2. The fresh child scale from the child scale -/

theorem freshB_sq_eq_div (j : ℕ) : freshB (j^2) = j / 20 := by
  unfold freshB
  have hs : Real.sqrt ((j^2 : ℕ) : ℝ) = j := by
    rw [Nat.cast_pow]
    exact Real.sqrt_sq (Nat.cast_nonneg j)
  rw [hs]
  simpa using (Nat.floor_div_eq_div (K := ℝ) j 20)

/-- `FreshData` at scale `j` from `ChildData` at scale `j / 20` (the manuscript's `D (R/20)`):
the fresh horizon `j²` is `M + (j/20)²` with `M = j² - (j/20)² ≥ 100 (j/20)² + 2`. -/
theorem freshData_of_childData {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (Cv Pc K Kc : ℝ) (hK : Kc + 1 ≤ K) (j : ℕ) (hj : 2 ≤ j)
    (cd : ChildData T a ha Cv Pc Kc (j / 20)) : FreshData T a ha Cv Pc K j := by
  obtain ⟨Cw, wu, wR, wh, wρ, wK, wp, wM, child⟩ := cd
  have hB := freshB_sq_eq_div j
  refine ⟨Cw, wu, ?_, ?_, wρ, ?_, wp, ?_, ?_⟩
  · intro u
    rw [hB]
    exact wR u
  · intro u
    rw [hB]
    exact wh u
  · intro u
    linarith [wK u]
  · intro u
    rw [hB]
    exact wM u
  · intro i u _
    have h20 : 20 * (j / 20) ≤ j := Nat.mul_div_le j 20
    have hq : j / 20 ≤ j := by omega
    have e1 : (20 * (j / 20))^2 ≤ j^2 := Nat.pow_le_pow_left h20 2
    have e2 : (20 * (j / 20))^2 = 400 * (j / 20)^2 := by ring
    have e3 : 2^2 ≤ j^2 := Nat.pow_le_pow_left hj 2
    have e4 : (j / 20)^2 ≤ j^2 := Nat.pow_le_pow_left hq 2
    have fit : 100 * (j / 20)^2 + 1 + 1 ≤ j^2 - (j / 20)^2 :=
      Nat.le_sub_of_add_le (by nlinarith [e1, e2, e3])
    have key := child (100 * (j / 20)^2 + 1) (Nat.lt_succ_self _) i u (j^2 - (j / 20)^2) fit
    rw [Nat.sub_add_cancel e4] at key
    rw [freshChildEstimate_iff, hB]
    exact key

/-! ## 3. The entrance theorem at one scale, for the transformed periodic table -/

/-- The body of `entrance_failure_scale_of_child_policies` after `∀ᶠ b : ℕ in atTop`. -/
def EntranceAtScale {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (Cv Pc K Cg Kc A : ℝ) (b : ℕ) : Prop :=
  GreenBound T a ha Cg (b^2-1) →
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
    EntranceFailureFam T a ha A 1 (fun i x => recordedFailure T i x (greenCap A)) n b

/-- `entrance_failure_scale_of_child_policies` for `S = changeCoordinates W Γ.table`, at a fixed
reinforcement parameter `a`.  The constants are fixed first (`P = 2(1000+d)+1`,
`B = (Kc+40000 Cv+1)/2`, `K = Kc+1`, `α = 0.0005`) and the scale threshold comes afterwards. -/
theorem entranceAtScale_uniform_periodic {d : ℕ} {I F : Type*} [Fintype I]
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (lat : LatticeTable Γ.table) (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (Cv Pc Kc A : ℝ) (hCv : 0 < Cv) (hAC : A ≤ Cv) (hA0 : 0 ≤ A) (hKc : 0 ≤ Kc)
    (hPc : 2*(1000+(d:ℝ))+1+2*(d:ℝ)+1 ≤ Pc) :
    ∀ᶠ b : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ Cg : ℝ, 0 ≤ Cg →
      2*(1-a.toReal)*Cg*(3*(1+(geometryInNewCoordinates G W inv).step)^2)^
        (geometryInNewCoordinates G W inv).height*((Kc+40000*Cv+1)/2+(Kc+1)+3) ≤ 0.0005 →
      EntranceAtScale (changeCoordinates W Γ.table) a ha Cv Pc (Kc+1) Cg Kc A b := by
  have nl := noLoop_changeCoordinates Γ.table
    (fun i l h => Γ.positiveRate.loopFree i l 0 i h rfl) W inv
  have hh := holdHalf_changeCoordinates Γ.table W (holdHalf_of_positiveRate Γ.positiveRate)
  exact entrance_failure_scale_of_child_policies_uniform (geometryInNewCoordinates G W inv)
    (matrixCellEquiv W inv) (tableInLattice_changeCoordinates Γ.table lat W inv)
    (geometryInNewCoordinates G W inv).step (geometryInNewCoordinates G W inv).step_nonneg
    (tick_step_of_edge _ _ (geometryInNewCoordinates G W inv).step_nonneg
      (geometryInNewCoordinates G W inv).edge)
    Cv Pc (2*(1000+(d:ℝ))+1) hCv (by linarith) (by linarith) nl hh
    (geometryInNewCoordinates G W inv).height (geometryInNewCoordinates G W inv).reaches
    ((Kc+40000*Cv+1)/2) (Kc+1) 0.0005 Kc A (by linarith) (le_refl _)
    (by linarith) hA0 hAC

theorem entranceAtScale_eventually_periodic {d : ℕ} {I F : Type*} [Fintype I]
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (lat : LatticeTable Γ.table) (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (Cv Pc Kc Cg A : ℝ) (hCv : 0 < Cv) (hAC : A ≤ Cv) (hA0 : 0 ≤ A) (hKc : 0 ≤ Kc)
    (hCg : 0 ≤ Cg) (hPc : 2*(1000+(d:ℝ))+1+2*(d:ℝ)+1 ≤ Pc)
    (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (small : 2*(1-a.toReal)*Cg*(3*(1+(geometryInNewCoordinates G W inv).step)^2)^
        (geometryInNewCoordinates G W inv).height*((Kc+40000*Cv+1)/2+(Kc+1)+3) ≤ 0.0005) :
    ∀ᶠ b : ℕ in atTop,
      EntranceAtScale (changeCoordinates W Γ.table) a ha Cv Pc (Kc+1) Cg Kc A b := by
  filter_upwards [entranceAtScale_uniform_periodic Γ G lat W inv Cv Pc Kc A hCv hAC hA0 hKc hPc] with b hb
  exact hb a ha weak Cg hCg small

/-! ## 4. `EntranceFailureFam` at a scale, from the controller supply -/

/-- The three outputs of the controller induction at one reinforcement parameter `a`:
all splice stages (`S`), the child data `D(R)` for `R ≥ R0`, and the Green bound at every horizon
with constant `Cg`. -/
def ControllerSupply {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (Cv Pc Kc Cg : ℝ) (R0 : ℕ) : Prop :=
  (∀ N, SpliceStage T (tickLaw I L a ha) N) ∧
  (∀ R, R0 ≤ R → ChildData T a ha Cv Pc Kc R) ∧
  (∀ n, GreenBound T a ha Cg n)

theorem entranceFamily_of_supply {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (Cv Pc Kc Cg A K : ℝ) (hK : Kc + 1 ≤ K) (R0 : ℕ)
    (sup : ControllerSupply T a ha Cv Pc Kc Cg R0) (k : ℕ) (hk : 20 * R0 + 2 ≤ k)
    (scale : EntranceAtScale T a ha Cv Pc K Cg Kc A k) :
    ∀ n : ℕ, 100 * k^2 < n →
      EntranceFailureFam T a ha A 1 (fun i x => recordedFailure T i x (greenCap A)) n k := by
  obtain ⟨_, hD, hG⟩ := sup
  unfold EntranceAtScale at scale
  intro n hn
  have cd0 : ChildData T a ha Cv Pc Kc (k / 20) := hD _ (by omega)
  have fd := freshData_of_childData T a ha Cv Pc K Kc hK k (by omega) cd0
  have cd := hD k (by omega)
  obtain ⟨Cf, cu, cR, ch, cρ, cK, cp, cM, fresh⟩ := fd
  obtain ⟨Cw, wu, wR, wh, wρ, wK, wp, wM, child⟩ := cd
  exact scale (hG (k^2 - 1)) Cf cu cR ch cρ cK cp cM fresh Cw wu wR wh wρ wK wp wM n (child n hn)

/-- Fixed `a`: the entrance premise at all large scales, from the supply and the (fixed-`a`)
entrance theorem for the transformed table. -/
theorem entranceFamily_eventually_periodic {d : ℕ} {I F : Type*} [Fintype I]
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (lat : LatticeTable Γ.table) (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (Cv Pc Kc Cg A : ℝ) (hCv : 0 < Cv) (hAC : A ≤ Cv) (hA0 : 0 ≤ A) (hKc : 0 ≤ Kc)
    (hCg : 0 ≤ Cg) (hPc : 2*(1000+(d:ℝ))+1+2*(d:ℝ)+1 ≤ Pc)
    (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (small : 2*(1-a.toReal)*Cg*(3*(1+(geometryInNewCoordinates G W inv).step)^2)^
        (geometryInNewCoordinates G W inv).height*((Kc+40000*Cv+1)/2+(Kc+1)+3) ≤ 0.0005)
    (R0 : ℕ) (sup : ControllerSupply (changeCoordinates W Γ.table) a ha Cv Pc Kc Cg R0) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 100 * k^2 < n →
      EntranceFailureFam (changeCoordinates W Γ.table) a ha A 1
        (fun i x => recordedFailure (changeCoordinates W Γ.table) i x (greenCap A)) n k := by
  filter_upwards [entranceAtScale_eventually_periodic Γ G lat W inv Cv Pc Kc Cg A hCv hAC hA0 hKc
      hCg hPc a ha weak small, eventually_ge_atTop (20 * R0 + 2)] with k scale hk
  exact entranceFamily_of_supply _ a ha Cv Pc Kc Cg A (Kc+1) (le_refl _) R0 sup k hk scale

/-! ## 5. The supply from the abstract controller induction -/

/-- **The controller induction, instantiated.**  `S N := SpliceStage T ν N`, `D R := ChildData … R`,
`Gr n := GreenBound T a ha Cg n`; `Bm` (the Gaussian comparison, manuscript Lemma `bm`) and
`C` (the recorded comparison) stay abstract.  The ten hypotheses are the steps of the induction
that the bundle does not prove; each is stated with its exact Lean type. -/
theorem controllerSupply_of_induction {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (Cv Pc Kc Cg : ℝ)
    (R0 Rstar nStar jStar : ℕ) (s r : ℕ → ℕ) (Bm C : ℕ → Prop)
    (hR0 : 1 ≤ R0) (hn : (20 * R0) ^ 2 ≤ nStar) (h20 : 20 * R0 ≤ jStar)
    (hs : ∀ R, Rstar < R → R0 ≤ s R ∧ s R < R) (hr : ∀ R, Rstar < R → R0 ≤ r R ∧ r R < R)
    (hS0 : ∀ N, N < nStar → SpliceStage T (tickLaw I L a ha) N)
    (hD0 : ∀ R, R0 ≤ R → R ≤ Rstar → ChildData T a ha Cv Pc Kc R)
    (hC0 : ∀ j, R0 ≤ j → j < jStar → C j)
    (hBm : ∀ n, (∀ k, k ≤ n → SpliceStage T (tickLaw I L a ha) k) → Bm n)
    (hGr : ∀ n, (∀ k, k ≤ n → SpliceStage T (tickLaw I L a ha) k) →
      (∀ j, R0 ≤ j → 100 * j ^ 2 < n → C j) → GreenBound T a ha Cg n)
    (hSstep : ∀ N, nStar ≤ N → Bm (N - 1) → GreenBound T a ha Cg (N - 1) →
      ChildData T a ha Cv Pc Kc (Nat.sqrt N / 20) → SpliceStage T (tickLaw I L a ha) N)
    (hDstep : ∀ R, Rstar < R → ChildData T a ha Cv Pc Kc (s R) → ChildData T a ha Cv Pc Kc (r R) →
      Bm (4 * R ^ 2) → GreenBound T a ha Cg (4 * R ^ 2) → ChildData T a ha Cv Pc Kc R)
    (hCstep : ∀ R, R0 ≤ R → jStar ≤ R → ChildData T a ha Cv Pc Kc R →
      ChildData T a ha Cv Pc Kc (R / 20) → Bm (R ^ 2) → GreenBound T a ha Cg (R ^ 2 - 1) → C R) :
    ControllerSupply T a ha Cv Pc Kc Cg R0 := by
  obtain ⟨hS, hD, hG⟩ := ORRW.ControllerInductionEarlierScale.all_estimates_earlier_gr
    (fun N => SpliceStage T (tickLaw I L a ha) N) Bm (fun n => GreenBound T a ha Cg n)
    (fun R => ChildData T a ha Cv Pc Kc R) C hR0 hn h20 hs hr hS0 hD0 hC0 hBm hGr hSstep
    hDstep hCstep
  exact ⟨hS, fun R hR => (hD R hR).1, fun n => (hG n).2⟩

/-! ## 6. The periodic Green theorem without the splice and entrance premises -/

/-- What the controller induction delivers for all `a ∈ [a₀, 1]`, with `R0` chosen before `a₀`
and the reinforcement bound `small` imposed on `1 - a` (manuscript, "Uniform choice of
reinforcement"). -/
def ControllerClosed {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L) (J : ℝ) (h : ℕ)
    (Cv Pc Kc Cg : ℝ) (R0 : ℕ) (a₀ : ℝ≥0∞) : Prop :=
  2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
    2*(1-a.toReal)*Cg*(3*(1+J)^2)^h*((Kc+40000*Cv+1)/2+(Kc+1)+3) ≤ 0.0005 ∧
    ControllerSupply T a ha Cv Pc Kc Cg R0

theorem periodic_fresh_green_of_controller_induction {d : ℕ} {I F : Type*} [Fintype I]
    [DecidableEq I] [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)]
    (G : Geometry F Γ.table) (hd : 4 ≤ d) (connected : LatticeConnected Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det),
      let Gs := geometryInNewCoordinates G W inv
      let S := changeCoordinates W Γ.table
      (∀ A : ℝ, 153600 ≤ A → ∃ (Cv Pc Kc Cg : ℝ) (R0 : ℕ) (a₀ : ℝ≥0∞),
        0 < Cv ∧ A ≤ Cv ∧ 0 ≤ Kc ∧ 0 ≤ Cg ∧ 2*(1000+(d:ℝ))+1+2*(d:ℝ)+1 ≤ Pc ∧
        ControllerClosed S Gs.step Gs.height Cv Pc Kc Cg R0 a₀) →
      (∀ (A Cv Pc Kc Cg : ℝ), 0 ≤ A → 0 < Cv → A ≤ Cv → 0 ≤ Kc → 0 ≤ Cg →
        2*(1000+(d:ℝ))+1+2*(d:ℝ)+1 ≤ Pc →
        ∀ᶠ b : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
          2*(1-a.toReal)*Cg*(3*(1+Gs.step)^2)^Gs.height*((Kc+40000*Cv+1)/2+(Kc+1)+3) ≤ 0.0005 →
          EntranceAtScale S a ha Cv Pc (Kc+1) Cg Kc A b) →
      ∀ A : ℝ, 153600 ≤ A → ∃ (a₀ : ℝ≥0∞) (b₀ : ℕ), 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ ∀ b ≥ b₀,
        ∃ K : ℝ, 0 < K ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
          let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
          let μ := Measure.infinitePi (fun _ : ℕ => ν)
          (∀ n, GreenBound Γ.table a ha K n) ∧
          (∀ v x, (∑' m, μ {ω | (freshJumpVertex Γ.table v ω m).1=x}) ≤
            ENNReal.ofReal (K/(1+‖x-v.1‖)^2)) ∧
          ∀ v, ∀ᵐ ω ∂μ, ∀ z, {m | freshJumpVertex Γ.table v ω m=z}.Finite := by
  obtain ⟨W, inv, a₁, b₁, half1, lt1, base⟩ :=
    periodic_fresh_green_of_controller_inputs Γ G hd connected undirected
  refine ⟨W, inv, ?_⟩
  intro Gs S hind uni A hA
  obtain ⟨Cv, Pc, Kc, Cg, R0, a₂, hCv, hAC, hKc, hCg, hPc, _, lt2, hclosed⟩ := hind A hA
  obtain ⟨bU, hbU⟩ := Filter.eventually_atTop.1
    (uni A Cv Pc Kc Cg (by linarith) hCv hAC hKc hCg hPc)
  refine ⟨max a₁ a₂, max (max b₁ bU) (20 * R0 + 2), half1.trans (le_max_left _ _),
    max_lt lt1 lt2, ?_⟩
  intro b hb
  obtain ⟨K, hK, h⟩ := base b (by omega) A hA
  refine ⟨K, hK, ?_⟩
  intro a ha aa ν μ
  have a1 : a₁ ≤ a := (le_max_left _ _).trans aa
  have a2 : a₂ ≤ a := (le_max_right _ _).trans aa
  obtain ⟨small, supply⟩ := hclosed a ha a2
  refine h a ha a1 supply.1 ?_
  intro n j hj
  have hbk : b ≤ greenScale b j :=
    (le_two_pow b).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right b j))
  have hscale := hbU (greenScale b j) (by omega) a ha (half1.trans a1) small
  exact entranceFamily_of_supply S a ha Cv Pc Kc Cg A (Kc+1) (le_refl _) R0 supply
    (greenScale b j) (by omega) hscale n hj

#print axioms holdHalf_of_positiveRate
#print axioms noLoop_changeCoordinates
#print axioms holdHalf_changeCoordinates
#print axioms tick_step_of_edge
#print axioms freshData_of_childData
#print axioms freshB_sq_eq_div
#print axioms entranceAtScale_uniform_periodic
#print axioms entranceAtScale_eventually_periodic
#print axioms entranceFamily_of_supply
#print axioms entranceFamily_eventually_periodic
#print axioms controllerSupply_of_induction
#print axioms periodic_fresh_green_of_controller_induction
end ORRW.Theorem11.Coupling
