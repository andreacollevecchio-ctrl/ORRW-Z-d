import CapReturn
import RecordedAnnulusPadding

/-!
# `CapReturnCrossing` from `recorded_annulus_crossing` and the padding lemmas

See the build and axiom logs in the verification bundle.
Build after `lean/CapReturn.lean` and `lean/RecordedAnnulusPadding.lean`.

Only this file uses `recorded_annulus_crossing`, so it is the only place where
`StandardBrownianAnnulusLaw` (hence the stopped Brownian radial identity of Task 51) enters:
it is the hypothesis `std`, needed at the padded product space for each tick count `m` and padded
length `N`.  `standardBrownianAnnulusLaw_of_identity` produces it from the stopped identity.

What is proved here, for labels `r = 2k·2^(l+1)` with `k ≥ k₀`:
* if `r > 2D + 4Jn` the inward event is empty on the atom (deterministic drift bound);
* otherwise the tick budget `c·r ≤ annulusTicks n r` holds with `c = 1/(8J+2)`, the initial window
  `|‖Z_c‖ - r| ≤ D = 2J+1` gives the `r^(-0.01)` start condition (needs `2J+1 ≤ r^0.99`, true for
  `k ≥ k₀`), the atom is padded to length `M + annulusTicks n r` by `crossing_conditional_prefix`, and
  `recorded_annulus_crossing` bounds the padded conditional crossing probability.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization

universe uBM

/-- The observed-history atom of a stopping time at a point. -/
def histAtom {A : Type*} {N : ℕ} (τ : (Fin N → A) → ℕ) (w : Fin N → A) : Set (Fin N → A) :=
  stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}

/-- The inward event of the actual walk after the clock `c0`, in the `AnnulusBody` shape. -/
def retInward {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I) (x : Cell d)
    (W : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (act : Finset ℕ) (cap : ℕ → ℕ)
    (failure : ℕ → List (Rows I L) → Prop) (c0 : ℕ) (r : ℝ) {M : ℕ} : Set (Fin M → Rows I L) :=
  {v | inwardAfter (fun t => ‖Matrix.toEuclideanLin W (pos T i (List.ofFn v) t - x)‖)
    (proposalSigma T i x n act cap failure v) c0 n r}

/-- The actual inward crossing event of `recorded_annulus_crossing` after the cut `k`. -/
def retEvent {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I) (x : Cell d) (n : ℕ)
    (act : Finset ℕ) (cap : ℕ → ℕ) (failure : ℕ → List (Rows I L) → Prop)
    (W : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) (k : ℕ) {N : ℕ} : Set (Fin N → Rows I L) :=
  {w | inwardAtTicks (stoppedRadius T i W x r k w)
    (proposalSigma T i x n act cap failure w - k) (n:ℝ) (1/2) 2}

theorem take_prefix {A : Type*} {N M : ℕ} (fit : M ≤ N) (v : Fin N → A) (t : ℕ) (ht : t ≤ M) :
    (List.ofFn (proposalPrefix M fit v)).take t = (List.ofFn v).take t := by
  rw [prefixList, List.take_take, min_eq_left ht]

/-- The whitened radius can drift by at most `2J` per tick. -/
theorem radius_drift {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Cell d) (J : ℝ) (J0 : 0 ≤ J)
    (edge : ∀ i l u b, T i l = some (u,b) → ‖u‖ ≤ J)
    (up : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖) {M : ℕ} (v : Fin M → Rows I L)
    (t q : ℕ) :
    ‖Matrix.toEuclideanLin W (pos T i (List.ofFn v) t - x)‖ - 2*J*q ≤
      ‖Matrix.toEuclideanLin W (pos T i (List.ofFn v) (t+q) - x)‖ := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := radialNormStep W x _ _ J up (proposalStepBound T i J J0 edge (List.ofFn v) (t+q))
    have h' := (abs_le.mp h).1
    rw [← Nat.add_assoc]
    push_cast
    linarith

set_option maxHeartbeats 3200000 in
/-- **`CapReturnCrossing` from the recorded annulus crossing.**  `k₀` depends on the geometry and on
the step bound `J` only.  The standard Brownian realization at horizon `n` and the standard
annulus law `std` at the padded product spaces are hypotheses. -/
theorem hierarchy_crossing_of_recorded {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (J : ℝ) (J0 : 0 ≤ J) (edge : ∀ i l u b, T i l = some (u,b) → ‖u‖ ≤ J) :
    ∃ k₀ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ n : ℕ, 1 ≤ n →
      Splices T (tickLaw I L a ha) n →
      ∀ W : Matrix (Fin d) (Fin d) ℝ, W.IsHermitian →
      W * horizonMatrix T (tickLaw I L a ha) G.root n * W = 1 →
      (∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤
        matrixForm (horizonMatrix T (tickLaw I L a ha) G.root n) u) →
      (∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖) →
      (∀ z : Cell d, ‖z‖ ≤ 2*‖Matrix.toEuclideanLin W z‖) →
      ∀ (Ω : Type uBM) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (U : ℝ → Ω → (Fin n → Rows I L) → ℝ),
        (∀ ω, U 0 ω = 0) → (∀ ω j, Continuous (fun t => U t ω j)) → (∀ t, Measurable (U t)) →
        IndependentIncrements P U →
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P.map (fun ω => U t ω - U s ω) =
          (standardNormals (Fin n → Rows I L)).map (fun w => Real.sqrt |t-s| • w)) →
        (∀ m N : ℕ, StandardBrownianAnnulusLaw d
          ((((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω) ×
            (Fin N → Rows I L))) →
        ∀ (b j idx : ℕ), idx ≤ j+1 → k₀ ≤ greenScale b j → ∀ (A : ℝ) (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
          CapReturnCrossing T a ha W A (recordedFailure T i x (greenCap A)) n (greenScale b j)
            i x M (greenActive b (greenTopLevel n - b) idx) (2*J+1)
            (4+(6*gaussianDensityConstant)^d) := by
  classical
  have c0pos : 0 < 1/(8*J+2) := one_div_pos.mpr (by linarith)
  obtain ⟨R, R1, cross⟩ := recorded_annulus_crossing G hd (1/(8*J+2)) c0pos
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, ∀ r : ℝ, R0 ≤ r → 2*J+1 ≤ r^(0.99:ℝ) := by
    have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.99)).eventually_ge_atTop (2*J+1)
    obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.mp h
    exact ⟨R0, hR0⟩
  refine ⟨⌈max R R0⌉₊, ?_⟩
  intro a ha weak n hn splice W sym white cov up low Ω _ _ _ P _ U zero cont meas ind law std
    b j idx idxLe hk A i x M fit
  unfold CapReturnCrossing ReturnCrossingBound
  intro c hc cb w _ l win hFne
  have win' : |‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) (c w) - x)‖ -
      labelRadius (2*((greenScale b j : ℕ):ℝ)) (l+1)| ≤ 2*J+1 := win
  have hkR : max R R0 ≤ ((greenScale b j : ℕ):ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hk1 : 1 ≤ ((greenScale b j : ℕ):ℝ) := (R1.trans (le_max_left _ _)).trans hkR
  have h2l : (2:ℝ) ≤ 2^(l+1) := by
    have h1 : (1:ℝ) ≤ 2^l := by exact_mod_cast Nat.one_le_two_pow
    rw [pow_succ]
    linarith
  have hr4 : 4*((greenScale b j : ℕ):ℝ) ≤ labelRadius (2*((greenScale b j : ℕ):ℝ)) (l+1) := by
    unfold labelRadius
    nlinarith [hk1, h2l]
  have hcM : c w ≤ M := (cb w).trans fit
  have mF : MeasurableSet (histAtom c w) := (Set.to_countable _).measurableSet
  have atom : histAtom c w = proposalPrefix (c w) hcM ⁻¹' {proposalPrefix (c w) hcM w} :=
    stoppedHistoryAtom c hc w hcM
  have agree : ∀ v ∈ histAtom c w, ∀ q : Fin M, q.val < c w → v q = w q := by
    intro v hv q hq
    rw [atom] at hv
    have h : proposalPrefix (c w) hcM v = proposalPrefix (c w) hcM w := hv
    exact congrFun h ⟨q.val, hq⟩
  have sameZ : ∀ v ∈ histAtom c w,
      ‖Matrix.toEuclideanLin W (pos T i (List.ofFn v) (c w) - x)‖ =
        ‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) (c w) - x)‖ :=
    fun v hv => proposalRadiusObserved T i W x (c w) v w (agree v hv)
  set r : ℝ := labelRadius (2*((greenScale b j : ℕ):ℝ)) (l+1)
  have rp : 0 < r := by linarith
  have hrR : R ≤ r := (le_max_left R R0).trans (hkR.trans (by linarith))
  have hrR0 : R0 ≤ r := (le_max_right R R0).trans (hkR.trans (by linarith))
  have hr1 : 1 ≤ r := by linarith
  by_cases big : 2*(2*J+1) + 4*J*n < r
  · -- the inward event is empty on the atom
    have hempty : histAtom c w ∩ retInward T i x W n (greenActive b (greenTopLevel n - b) idx)
        (greenCap A) (recordedFailure T i x (greenCap A)) (c w) r = ∅ := by
      ext v
      constructor
      · rintro ⟨hvF, hvB⟩
        obtain ⟨q, hq, _, hhit, _⟩ := hvB
        exfalso
        have hh : ‖Matrix.toEuclideanLin W (pos T i (List.ofFn v) (c w + q) - x)‖/r ≤ 1/2 := by
          simpa only [Nat.floor_natCast] using hhit
        have hh' := (div_le_iff₀ rp).mp hh
        have drift := radius_drift T i W x J J0 edge up v (c w) q
        rw [sameZ v hvF] at drift
        have bnd := (abs_le.mp win').1
        have qJ : 2*J*(q:ℝ) ≤ 2*J*(n:ℝ) := mul_le_mul_of_nonneg_left hq (by linarith)
        linarith
      · intro h
        simp at h
    have key : (ProbabilityTheory.cond (words (tickLaw I L a ha) M) (histAtom c w))
        (retInward T i x W n (greenActive b (greenTopLevel n - b) idx) (greenCap A)
          (recordedFailure T i x (greenCap A)) (c w) r) = 0 := by
      rw [ProbabilityTheory.cond_apply mF, hempty, measure_empty, mul_zero]
    exact key.le.trans (zero_le _)
  · have big' : r ≤ 2*(2*J+1) + 4*J*n := not_lt.mp big
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have mlow : 1/(8*J+2) * r ≤ ((annulusTicks n r : ℕ):ℝ) := by
      unfold annulusTicks
      rw [Nat.cast_min]
      refine le_min ?_ ?_
      · rw [one_div, inv_mul_eq_div, div_le_iff₀ (by linarith : (0:ℝ) < 8*J+2)]
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 4*J+2) (sub_nonneg.2 hn1), big']
      · have h1 : r ≤ r^(2.01:ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : (1:ℝ) ≤ 2.01)
        have h2 : (1:ℝ)/(8*J+2) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        calc 1/(8*J+2) * r ≤ 1 * r := mul_le_mul_of_nonneg_right h2 rp.le
          _ = r := one_mul r
          _ ≤ r^(2.01:ℝ) := h1
          _ ≤ ((⌈r^(2.01:ℝ)⌉₊ : ℕ):ℝ) := Nat.le_ceil _
    have fitMN : M ≤ M + annulusTicks n r := Nat.le_add_right _ _
    have hM0 : 0 < M := by omega
    obtain ⟨v₀, hπ⟩ : ∃ v₀ : Fin (M + annulusTicks n r) → Rows I L,
        proposalPrefix M fitMN v₀ = w :=
      ⟨fun q => if h : q.val < M then w ⟨q.val, h⟩ else w ⟨0, hM0⟩, by
        funext q
        simp [proposalPrefix, Fin.castLE]⟩
    have pad := crossing_conditional_prefix (tickLaw I L a ha) T i x n
      (greenActive b (greenTopLevel n - b) idx) (greenCap A)
      (recordedFailure T i x (greenCap A)) W r (n:ℝ) (1/2) 2 fitMN (by omega) c
      (fun v => (cb v).trans fit) v₀
    have padEq : (words (tickLaw I L a ha) (M + annulusTicks n r))
          (histAtom (fun v => c (proposalPrefix M fitMN v)) v₀) =
        (words (tickLaw I L a ha) M) (histAtom c (proposalPrefix M fitMN v₀)) ∧
        (ProbabilityTheory.cond (words (tickLaw I L a ha) (M + annulusTicks n r))
          (histAtom (fun v => c (proposalPrefix M fitMN v)) v₀))
          (retEvent T i x n (greenActive b (greenTopLevel n - b) idx) (greenCap A)
            (recordedFailure T i x (greenCap A)) W r (c (proposalPrefix M fitMN v₀))) =
        (ProbabilityTheory.cond (words (tickLaw I L a ha) M)
          (histAtom c (proposalPrefix M fitMN v₀)))
          (retEvent T i x n (greenActive b (greenTopLevel n - b) idx) (greenCap A)
            (recordedFailure T i x (greenCap A)) W r (c (proposalPrefix M fitMN v₀))) := pad
    rw [hπ] at padEq
    have lower : ((greenScale b idx : ℕ):ℝ) ≤ 32*r^(1.05:ℝ) := by
      have rl : r ≤ r^(1.05:ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : (1:ℝ) ≤ 1.05)
      have rnn : 0 ≤ r^(1.05:ℝ) := Real.rpow_nonneg rp.le _
      apply le_trans (by exact_mod_cast greenScale_mono b idxLe : (greenScale b idx : ℝ) ≤ (greenScale b (j+1) : ℝ))
      rw [greenScale_succ]
      push_cast
      linarith
    have tk : (List.ofFn v₀).take (c w) = (List.ofFn w).take (c w) := by
      have h := take_prefix fitMN v₀ (c w) hcM
      rw [hπ] at h
      exact h.symm
    have initEq : ‖Matrix.toEuclideanLin W
        ((recordedState T i (List.ofFn v₀) (c (proposalPrefix M fitMN v₀))).1 - x)‖ =
        ‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) (c w) - x)‖ := by
      rw [hπ]
      change ‖Matrix.toEuclideanLin W (pos T i (List.ofFn v₀) (c w) - x)‖ = _
      unfold pos
      rw [tk]
    have powEq : r^(-0.01:ℝ)*r = r^(0.99:ℝ) := by
      calc r^(-0.01:ℝ)*r = r^(-0.01:ℝ)*r^(1:ℝ) := by rw [Real.rpow_one]
        _ = r^(0.99:ℝ) := by rw [← Real.rpow_add rp]; norm_num
    have bnds := abs_le.mp win'
    have errD := hR0 r hrR0
    have hwin : 1 - r^(-0.01:ℝ) ≤ annulusRadius r (Matrix.toEuclideanLin W
          ((recordedState T i (List.ofFn v₀) (c (proposalPrefix M fitMN v₀))).1 - x)) ∧
        annulusRadius r (Matrix.toEuclideanLin W
          ((recordedState T i (List.ofFn v₀) (c (proposalPrefix M fitMN v₀))).1 - x)) ≤
          1 + r^(-0.01:ℝ) := by
      unfold annulusRadius
      rw [initEq, le_div_iff₀ rp, div_le_iff₀ rp, sub_mul, add_mul, one_mul, powEq]
      constructor <;> linarith [bnds.1, bnds.2]
    have hEne : (words (tickLaw I L a ha) (M + annulusTicks n r))
        (stoppedProposalHistory (fun v => c (proposalPrefix M fitMN v)) ⁻¹'
          {stoppedProposalHistory (fun v => c (proposalPrefix M fitMN v)) v₀}) ≠ 0 := by
      intro h
      apply hFne
      exact padEq.1.symm.trans h
    have fitStop : c (proposalPrefix M fitMN v₀) + annulusTicks n r ≤ M + annulusTicks n r := by
      rw [hπ]
      exact Nat.add_le_add_right hcM _
    have rec0 := cross r hrR n hn a ha weak splice mlow cov W sym white up low b idx lower
      (greenCap A) (M + annulusTicks n r) (fun v => c (proposalPrefix M fitMN v))
      (stop_prefix hc fitMN) v₀ fitStop i x (n:ℝ) le_rfl hEne hwin.1 hwin.2 Ω P U zero cont meas
      ind law (std (annulusTicks n r) (M + annulusTicks n r))
    have rec : (ProbabilityTheory.cond (words (tickLaw I L a ha) (M + annulusTicks n r))
          (histAtom (fun v => c (proposalPrefix M fitMN v)) v₀))
          (retEvent T i x n (greenActive b (greenTopLevel n - b) idx) (greenCap A)
            (recordedFailure T i x (greenCap A)) W r (c (proposalPrefix M fitMN v₀))) ≤
        ENNReal.ofReal (1/5 + (4+(6*gaussianDensityConstant)^d) * r^(-0.01:ℝ)) := rec0
    rw [hπ] at rec
    have hB : retInward (M := M) T i x W n (greenActive b (greenTopLevel n - b) idx) (greenCap A)
        (recordedFailure T i x (greenCap A)) (c w) r ⊆
        retEvent T i x n (greenActive b (greenTopLevel n - b) idx) (greenCap A)
          (recordedFailure T i x (greenCap A)) W r (c w) := by
      intro v hv
      obtain ⟨q, hq, hkq, hhit, hout⟩ := hv
      show inwardAtTicks (stoppedRadius T i W x r (c w) v)
        (proposalSigma T i x n (greenActive b (greenTopLevel n - b) idx) (greenCap A)
          (recordedFailure T i x (greenCap A)) v - c w) (n:ℝ) (1/2) 2
      refine ⟨q, hq, hkq, ?_, ?_⟩
      · rw [stoppedRadius_atTick]
        simpa only [Nat.floor_natCast] using hhit
      · intro u hu
        rw [stoppedRadius_atTick]
        simpa only [Nat.floor_natCast] using hout u hu
    calc (ProbabilityTheory.cond (words (tickLaw I L a ha) M) (histAtom c w))
          (retInward T i x W n (greenActive b (greenTopLevel n - b) idx) (greenCap A)
            (recordedFailure T i x (greenCap A)) (c w) r)
        ≤ (ProbabilityTheory.cond (words (tickLaw I L a ha) M) (histAtom c w))
          (retEvent T i x n (greenActive b (greenTopLevel n - b) idx) (greenCap A)
            (recordedFailure T i x (greenCap A)) W r (c w)) := measure_mono hB
      _ = (ProbabilityTheory.cond (words (tickLaw I L a ha) (M + annulusTicks n r))
          (histAtom (fun v => c (proposalPrefix M fitMN v)) v₀))
          (retEvent T i x n (greenActive b (greenTopLevel n - b) idx) (greenCap A)
            (recordedFailure T i x (greenCap A)) W r (c w)) := padEq.2.symm
      _ ≤ _ := rec

theorem capReturnCrossing_of_recorded {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (J : ℝ) (J0 : 0 ≤ J) (edge : ∀ i l u b, T i l = some (u,b) → ‖u‖ ≤ J) :
    ∃ k₀ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ n : ℕ, 1 ≤ n →
      Splices T (tickLaw I L a ha) n →
      ∀ W : Matrix (Fin d) (Fin d) ℝ, W.IsHermitian →
      W * horizonMatrix T (tickLaw I L a ha) G.root n * W = 1 →
      (∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤
        matrixForm (horizonMatrix T (tickLaw I L a ha) G.root n) u) →
      (∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖) →
      (∀ z : Cell d, ‖z‖ ≤ 2*‖Matrix.toEuclideanLin W z‖) →
      ∀ (Ω : Type uBM) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (U : ℝ → Ω → (Fin n → Rows I L) → ℝ),
        (∀ ω, U 0 ω = 0) → (∀ ω j, Continuous (fun t => U t ω j)) → (∀ t, Measurable (U t)) →
        IndependentIncrements P U →
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P.map (fun ω => U t ω - U s ω) =
          (standardNormals (Fin n → Rows I L)).map (fun w => Real.sqrt |t-s| • w)) →
        (∀ m N : ℕ, StandardBrownianAnnulusLaw d
          ((((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω) ×
            (Fin N → Rows I L))) →
        ∀ (b j : ℕ), k₀ ≤ greenScale b j → ∀ (A : ℝ) (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
          CapReturnCrossing T a ha W A (recordedFailure T i x (greenCap A)) n (greenScale b j)
            i x M (greenActive b (greenTopLevel n - b) (j+1)) (2*J+1)
            (4+(6*gaussianDensityConstant)^d) := by
  obtain ⟨k₀, cross⟩ := hierarchy_crossing_of_recorded G hd J J0 edge
  refine ⟨k₀,?_⟩
  intro a ha weak n hn splice W sym white cov up low Ω _ _ _ P _ U zero cont meas ind law std b j
  exact cross a ha weak n hn splice W sym white cov up low Ω P U zero cont meas ind law std
    b j (j+1) le_rfl

set_option maxHeartbeats 1600000 in
/-- **`CapClause3` at the Green call sites** (`failure = recordedFailure T i x (greenCap A)`,
`k = greenScale b j`, `active = greenActive b (greenTopLevel n - b) (j+1)`), in the form consumed by
`capBody_green_of_clause3`.  Hypotheses beyond the checked bundle: the Brownian realization at
horizon `n` and the standard annulus law at the padded product spaces (`std`, Task 51), the step
window `2J+1 < 2k`, and the Lyapunov constants `K` with `K (2k)^(-0.01) ≤ 1/2`. -/
theorem capClause3_green_of_recorded {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d)
    (J : ℝ) (J0 : 0 ≤ J) (edge : ∀ i l u b, T i l = some (u,b) → ‖u‖ ≤ J) :
    ∃ k₀ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ n : ℕ, 1 ≤ n →
      Splices T (tickLaw I L a ha) n →
      ∀ W : Matrix (Fin d) (Fin d) ℝ, W.IsHermitian →
      W * horizonMatrix T (tickLaw I L a ha) G.root n * W = 1 →
      (∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤
        matrixForm (horizonMatrix T (tickLaw I L a ha) G.root n) u) →
      (∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖) →
      (∀ z : Cell d, ‖z‖ ≤ 2*‖Matrix.toEuclideanLin W z‖) →
      ∀ (Ω : Type uBM) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (U : ℝ → Ω → (Fin n → Rows I L) → ℝ),
        (∀ ω, U 0 ω = 0) → (∀ ω j, Continuous (fun t => U t ω j)) → (∀ t, Measurable (U t)) →
        IndependentIncrements P U →
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P.map (fun ω => U t ω - U s ω) =
          (standardNormals (Fin n → Rows I L)).map (fun w => Real.sqrt |t-s| • w)) →
        (∀ m N : ℕ, StandardBrownianAnnulusLaw d
          ((((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω) ×
            (Fin N → Rows I L))) →
        ∀ (b j : ℕ), k₀ ≤ greenScale b j → 2*J+1 < 2*((greenScale b j : ℕ):ℝ) →
        ∀ (A K : ℝ) (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M → 0 ≤ K →
          K*(2*((greenScale b j : ℕ):ℝ))^(-0.01:ℝ) ≤ 1/2 →
          (15/4)*(4+(6*gaussianDensityConstant)^d) ≤
            K*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1) →
          CapClause3 T a ha W A (recordedFailure T i x (greenCap A)) n (greenScale b j) i x M
            (greenActive b (greenTopLevel n - b) (j+1)) := by
  obtain ⟨k₀, h⟩ := capReturnCrossing_of_recorded G hd J J0 edge
  refine ⟨k₀, ?_⟩
  intro a ha weak n hn splice W sym white cov up low Ω _ _ _ P _ U zero cont meas ind law std
    b j hk hJ A K i x M fit hK small credit
  have hkpos : 0 < greenScale b j := (Nat.cast_pos (α := ℝ)).mp (by linarith)
  have hC : 0 ≤ 4+(6*gaussianDensityConstant)^d := by
    unfold gaussianDensityConstant
    positivity
  exact capClause3_of_return_crossing T a ha W up A (recordedFailure T i x (greenCap A)) n
    (greenScale b j) i x M (greenActive b (greenTopLevel n - b) (j+1)) J
    (4+(6*gaussianDensityConstant)^d) K J0 edge hkpos hJ fit hC hK small credit
    (h a ha weak n hn splice W sym white cov up low Ω P U zero cont meas ind law std b j hk A i x
      M fit)

#print axioms radius_drift
#print axioms capReturnCrossing_of_recorded
#print axioms capClause3_green_of_recorded

end ORRW.Theorem11.Coupling
