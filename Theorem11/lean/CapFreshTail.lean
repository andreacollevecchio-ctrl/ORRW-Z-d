import CapDiscrepancy
import StoppedAnnulusComparison

/-!
# Clause 1 of `CapBodyNoDisc` (Task 49)

The verification bundle includes the build order and axiom reports.

Clause 1: at a live cap start with positive-mass observed-history atom `H`, `m = 64 k²`,
`Q = P(· | H)`:  `p ≤ Q {v ∈ H : ‖fresh v‖ > 8k}`.

* `cap_fresh_tail_atom` applies `stoppedBrownianCoupling` at `m = 64 k²` (horizon `n`), then
  `normalizedHorizonIncrements`, `capGaussianPositiveMargin` and `capGaussianFreshTail`, and
  transfers the bound from the coupling measure to `Q` through `MeasurePreserving Prod.snd`.
  Result: `δ/2 ≤ Q {v ∈ H : 8k < ‖fresh v‖}` with `δ = 1 - (gaussianDensityConstant * 9/4)^d`.
* `half_margin`: for `4 ≤ d`, `1/6 ≤ δ/2`; so `p = 1/6` is admissible.
* `CapClause1`, `CapClause3`: the two conjuncts of `CapBodyNoDisc` as separate predicates;
  `cap_clause_one` proves `CapClause1` for the actual walk; `capNoDisc_of_clauses` recombines.
* `capBody_green_of_clause3`: with clause 3 as hypothesis, `CapBody` at every Green call.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal NNReal ProbabilityTheory InnerProductSpace

universe uBM

namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerWindowPredicates
  ORRW.ChildRestriction ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound

/-! ## Elementary real-variable facts -/

/-- The coupling error `2 m^0.49` fits inside `k` at `m = 64 k²` once `k ≥ 2^200`. -/
theorem err_small (k : ℝ) (hk : (2:ℝ)^200 ≤ k) : 2*(64*k^2)^(0.49:ℝ) ≤ k := by
  have kp : 0 < k := lt_of_lt_of_le (by positivity) hk
  have h1 : (64*k^2)^(0.49:ℝ) = (64:ℝ)^(0.49:ℝ) * k^(0.98:ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul kp.le]
    norm_num
  have h64 : (64:ℝ)^(0.49:ℝ) ≤ 8 := by
    have a := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 64)
      (by norm_num : (0.49:ℝ) ≤ 1/2)
    have b : (64:ℝ)^(1/2:ℝ) = 8 := by
      rw [← Real.sqrt_eq_rpow, show (64:ℝ) = 8^2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    linarith only [a, b]
  have h16 : (16:ℝ) ≤ k^(0.02:ℝ) := by
    have a := Real.rpow_le_rpow (by positivity) hk (by norm_num : (0:ℝ) ≤ 0.02)
    have b : ((2:ℝ)^200)^(0.02:ℝ) = 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((200:ℕ):ℝ)*0.02 = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith only [a, b]
  have h3 : k^(0.98:ℝ) * k^(0.02:ℝ) = k := by
    rw [← Real.rpow_add kp]
    norm_num
  have p0 : 0 ≤ k^(0.98:ℝ) := Real.rpow_nonneg kp.le _
  calc 2*(64*k^2)^(0.49:ℝ) = 2*(64:ℝ)^(0.49:ℝ) * k^(0.98:ℝ) := by rw [h1]; ring
    _ ≤ 16 * k^(0.98:ℝ) := mul_le_mul_of_nonneg_right (by linarith only [h64]) p0
    _ ≤ k^(0.02:ℝ) * k^(0.98:ℝ) := mul_le_mul_of_nonneg_right h16 p0
    _ = k := by rw [mul_comm]; exact h3

/-- For `d ≥ 4` the Gaussian margin is at least `1/3`; half of it is at least `1/6`. -/
theorem half_margin {d : ℕ} (hd : 4 ≤ d) :
    (1:ℝ)/6 ≤ (1 - (gaussianDensityConstant*(9/4))^d)/2 := by
  have cp : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos_of_pos (by linarith [Real.pi_gt_three])
  have big : 5/2 ≤ Real.sqrt (2*Real.pi) := by
    have s := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
    by_contra! lt
    nlinarith only [s, lt, cp, Real.pi_gt_d2]
  have inv : gaussianDensityConstant ≤ 2/5 := by
    unfold gaussianDensityConstant
    rw [inv_eq_one_div, div_le_iff₀ cp]
    linarith only [big]
  have g0 : 0 ≤ gaussianDensityConstant*(9/4) := by unfold gaussianDensityConstant; positivity
  have g1 : gaussianDensityConstant*(9/4) ≤ 9/10 := by linarith only [inv]
  have step1 : (gaussianDensityConstant*(9/4))^d ≤ (gaussianDensityConstant*(9/4))^4 :=
    pow_le_pow_of_le_one g0 (by linarith only [g1]) hd
  have step2 : (gaussianDensityConstant*(9/4))^4 ≤ (9/10:ℝ)^4 := pow_le_pow_left₀ g0 g1 4
  have num : (9/10:ℝ)^4 = 6561/10000 := by norm_num
  linarith only [step1, step2, num]

/-- `25600 ≤ p·A` for `p = 1/6` needs `A ≥ 153600`. -/
theorem weight_of_A (A : ℝ) (hA : 153600 ≤ A) : 25600 ≤ (1/6:ℝ)*A := by linarith only [hA]

theorem le_two_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.two_pow_pos n
    rw [pow_succ]
    omega

/-! ## The coupling bridge -/

theorem proposalPath_natCast {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (s : I) {N : ℕ}
    (w : Fin N → Rows I L) (t : ℕ) :
    proposalPath T s w (t:ℝ) = pos T s (List.ofFn w) t := by
  simp only [proposalPath, Nat.floor_natCast, sub_self, zero_smul, add_zero, sub_zero, one_smul]

theorem pos_suffix {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (s : I) {M : ℕ}
    (v : Fin M → Rows I L) (b m : ℕ) (fit : b + m ≤ M) :
    pos T s (List.ofFn (proposalSuffix b m fit v)) m = pos T s ((List.ofFn v).drop b) m := by
  unfold pos
  rw [suffix_take v b m fit]

/-- A standard Brownian realization on the proposal-word coordinates of horizon `n`
(the hypotheses of `stoppedBrownianCoupling`).  Its existence is **not** proved in the bundle. -/
def StandardRealizationAt (I L : Type*) [Fintype I] [Fintype L] (n : ℕ) : Prop :=
  ∃ (Ω : Type uBM) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
    (P : Measure Ω) (_ : IsProbabilityMeasure P) (U : ℝ → Ω → (Fin n → Rows I L) → ℝ),
    (∀ ω, U 0 ω = 0) ∧ (∀ ω j, Continuous (fun t => U t ω j)) ∧ (∀ t, Measurable (U t)) ∧
    IndependentIncrements P U ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P.map (fun ω => U t ω - U s ω) =
      (standardNormals (Fin n → Rows I L)).map (fun w => Real.sqrt |t-s| • w))

/-- **Fresh endpoint tail at a stopped history atom.**  For all `k ≥ k₀`, uniformly in the start type
`i`, the stopping rule, the history atom, the reinforcement `a ≥ 1/2`, and the horizon `n`
(with whitening `W Q_n W = 1`), the fresh whitened displacement after `m = 64 k²` unread rows exceeds
`8k` on the conditional law with probability at least `δ/2`.  `k₀` depends only on `G`, `d`.
The Brownian realization on `Fin n → Rows I L` is an argument. -/
theorem cap_fresh_tail_atom {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 0 < d) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
      ∀ n : ℕ, 64*k*k ≤ n → Splices T (tickLaw I L a ha) n →
      ∀ W : Matrix (Fin d) (Fin d) ℝ, W.IsHermitian →
      W * horizonMatrix T (tickLaw I L a ha) G.root n * W = 1 →
      (∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖) →
      ∀ (M : ℕ) (stop : (Fin M → Rows I L) → ℕ), ProposalStoppingRule stop →
      ∀ (w₀ : Fin M → Rows I L) (_fit : stop w₀ + 64*k*k ≤ M) (i : I),
      (words (tickLaw I L a ha) M)
        (stoppedProposalHistory stop ⁻¹' {stoppedProposalHistory stop w₀}) ≠ 0 →
      ∀ (Ω : Type uBM) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (U : ℝ → Ω → (Fin n → Rows I L) → ℝ),
        (∀ ω, U 0 ω = 0) → (∀ ω j, Continuous (fun t => U t ω j)) → (∀ t, Measurable (U t)) →
        IndependentIncrements P U →
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P.map (fun ω => U t ω - U s ω) =
          (standardNormals (Fin n → Rows I L)).map (fun w => Real.sqrt |t-s| • w)) →
        (1 - (gaussianDensityConstant*(9/4))^d)/2 ≤
          (ProbabilityTheory.cond (words (tickLaw I L a ha) M)
            (stoppedProposalHistory stop ⁻¹' {stoppedProposalHistory stop w₀})).real
            {v | v ∈ stoppedProposalHistory stop ⁻¹' {stoppedProposalHistory stop w₀} ∧
              8*(k:ℝ) < ‖Matrix.toEuclideanLin W
                (pos T (run T (0,i,∅) ((List.ofFn w₀).take (stop w₀))).2.1
                  ((List.ofFn v).drop (stop w₀)) (64*k*k))‖} := by
  classical
  obtain ⟨m₀, couple⟩ := stoppedBrownianCoupling.{uBM, _, _, _} (I := I) (L := L) (F := F) G
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 - (gaussianDensityConstant*(9/4))^d := ⟨_, rfl⟩
  have δp : 0 < δ := by rw [hδ]; exact capGaussianPositiveMargin hd
  rw [← hδ]
  refine ⟨max (max m₀ (2^200)) ⌈2/δ⌉₊, ?_⟩
  intro k hk a ha weak n hkn splice W sym white up M stop hs w₀ fit i atom Ω _ _ _ P _ U
    zero cont obs ind law
  have k200 : 2^200 ≤ k := (le_max_right m₀ (2^200)).trans ((le_max_left _ _).trans hk)
  have km₀ : m₀ ≤ k := (le_max_left m₀ (2^200)).trans ((le_max_left _ _).trans hk)
  have kc : ⌈2/δ⌉₊ ≤ k := (le_max_right _ _).trans hk
  have kpos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos 200) k200
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, 64*k*k = m := ⟨_, rfl⟩
  rw [hmdef] at fit hkn ⊢
  have km : k ≤ m := by
    rw [← hmdef]
    exact Nat.le_mul_of_pos_left k (Nat.mul_pos (by decide) kpos)
  have hm₀ : m₀ ≤ m := km₀.trans km
  have mreal : (m:ℝ) = 64*(k:ℝ)^2 := by rw [← hmdef]; push_cast; ring
  have kp : (0:ℝ) < k := by exact_mod_cast kpos
  have kR : (2:ℝ)^200 ≤ k := by exact_mod_cast k200
  have err : 2*(m:ℝ)^(0.49:ℝ) ≤ k := by rw [mreal]; exact err_small (k:ℝ) kR
  have tiny : (m:ℝ)^(-15:ℝ) ≤ δ/2 := by
    have mge1 : (1:ℝ) ≤ m := by exact_mod_cast kpos.trans_le km
    have h1 : (m:ℝ)^(-15:ℝ) ≤ (m:ℝ)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le mge1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have hkm : (k:ℝ) ≤ m := by exact_mod_cast km
    have h2 : (m:ℝ)⁻¹ ≤ (k:ℝ)⁻¹ := inv_anti₀ kp hkm
    have h3 : 2 ≤ (k:ℝ)*δ := by
      have : 2/δ ≤ (k:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast kc)
      exact (div_le_iff₀ δp).1 this
    have h4 : (k:ℝ)⁻¹ ≤ δ/2 := by
      rw [inv_eq_one_div, div_le_iff₀ kp]
      linarith only [h3]
    exact h1.trans (h2.trans h4)
  have mn : m ≤ n := hkn
  obtain ⟨τ, prob, actual, _, _, Bzero, _, Bobs, _, Binc, Berror⟩ :=
    couple m hm₀ a ha weak n mn splice M stop hs w₀ fit i atom Ω P U zero cont obs ind law
  letI : IsProbabilityMeasure τ := prob
  let ν := tickLaw I L a ha
  let Z := ((((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω) × (Fin M → Rows I L))
  let B (t : ℝ) (ω : Z) := weightedPath (words ν n) (centeredWord T ν G.root n) U t ω.1.2
  let D (t : ℝ) (ω : Z) := Matrix.toEuclideanLin W (B t ω)
  have Dzero (ω : Z) : D 0 ω = 0 := by
    have h : B 0 ω = 0 := Bzero ω
    change Matrix.toEuclideanLin W (B 0 ω) = 0
    rw [h, map_zero]
  let Lw := (Matrix.toEuclideanLin W).toContinuousLinearMap
  have Dobs (t : ℝ) : Measurable (D t) := Lw.continuous.measurable.comp (Bobs t)
  have Dinc := normalizedHorizonIncrements T ν G.root n W sym white τ B Binc
  let variance : ℝ≥0 := ⟨m, Nat.cast_nonneg _⟩
  have vreal : (variance:ℝ) = 64*(k:ℝ)^2 := mreal
  have g : ∀ u : Cell d, τ.map (fun ω => ⟪u, D m ω⟫_ℝ) =
      gaussianReal 0 (variance*⟨‖u‖^2, sq_nonneg _⟩) := by
    intro u
    have inc' := Dinc u 0 m le_rfl (Nat.cast_nonneg m)
    change τ.map (fun ω => ⟪u, D m ω - D 0 ω⟫_ℝ) =
      gaussianReal 0 (⟨|(m:ℝ)-0|, abs_nonneg _⟩*⟨‖u‖^2, sq_nonneg _⟩) at inc'
    have eqv : (⟨|(m:ℝ)-0|, abs_nonneg _⟩ : ℝ≥0) = variance := by
      apply Subtype.ext
      simp [variance]
    rw [eqv] at inc'
    simpa only [Dzero, sub_zero] using inc'
  let s₀ : I := (run T (0,i,∅) ((List.ofFn w₀).take (stop w₀))).2.1
  let fresh : (Fin M → Rows I L) → Cell d := fun v =>
    Matrix.toEuclideanLin W (pos T s₀ ((List.ofFn v).drop (stop w₀)) m)
  let F := fun ω : Z => Matrix.toEuclideanLin W
    (proposalPath T s₀ (proposalSuffix (stop w₀) m fit ω.2) (m:ℝ))
  have hF : ∀ ω : Z, F ω = fresh ω.2 := by
    intro ω
    change Matrix.toEuclideanLin W (proposalPath T s₀ (proposalSuffix (stop w₀) m fit ω.2) (m:ℝ)) =
      Matrix.toEuclideanLin W (pos T s₀ ((List.ofFn ω.2).drop (stop w₀)) m)
    rw [proposalPath_natCast, pos_suffix]
  have mf : Measurable F := by
    have e : F = fun ω => fresh ω.2 := funext hF
    rw [e]
    exact (measurable_of_countable fresh).comp measurable_snd
  have failure : τ.real {z | (k:ℝ) < ‖F z - D m z‖} ≤ (m:ℝ)^(-15:ℝ) := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) Berror
    intro z hz
    refine ⟨(m:ℝ), ⟨Nat.cast_nonneg m, le_rfl⟩, ?_⟩
    change (m:ℝ)^(0.49:ℝ) < ‖proposalPath T s₀ (proposalSuffix (stop w₀) m fit z.2) (m:ℝ) - B m z‖
    by_contra hnot
    have near : ‖proposalPath T s₀ (proposalSuffix (stop w₀) m fit z.2) (m:ℝ) - B m z‖ ≤
        (m:ℝ)^(0.49:ℝ) := le_of_not_gt hnot
    have lin : F z - D m z = Matrix.toEuclideanLin W
        (proposalPath T s₀ (proposalSuffix (stop w₀) m fit z.2) (m:ℝ) - B m z) := by
      simp only [F, D, map_sub]
    have bound : ‖F z - D m z‖ ≤ 2*(m:ℝ)^(0.49:ℝ) := by
      rw [lin]
      exact (up _).trans (mul_le_mul_of_nonneg_left near (by norm_num))
    exact absurd hz (not_lt.2 (bound.trans err))
  have tail := capGaussianFreshTail τ F (D m) mf (Dobs m) (k:ℝ) kp variance vreal g
    ((m:ℝ)^(-15:ℝ)) failure
  let E := stoppedProposalHistory stop ⁻¹' {stoppedProposalHistory stop w₀}
  let H := ProbabilityTheory.cond (words ν M) E
  have mE : MeasurableSet E := (Set.to_countable _).measurableSet
  have hFS : {z : Z | 8*(k:ℝ) < ‖F z‖} =
      Prod.snd ⁻¹' {v : Fin M → Rows I L | 8*(k:ℝ) < ‖fresh v‖} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hF z]
  have transfer : τ.real {z | 8*(k:ℝ) < ‖F z‖} = H.real {v | 8*(k:ℝ) < ‖fresh v‖} := by
    rw [hFS]
    exact actual.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet
  have cond_set : H.real {v | v ∈ E ∧ 8*(k:ℝ) < ‖fresh v‖} = H.real {v | 8*(k:ℝ) < ‖fresh v‖} := by
    rw [Measure.real, Measure.real]
    congr 1
    rw [show {v | v ∈ E ∧ 8*(k:ℝ) < ‖fresh v‖} = E ∩ {v | 8*(k:ℝ) < ‖fresh v‖} from rfl]
    simp only [H, ProbabilityTheory.cond_apply mE, ← Set.inter_assoc, Set.inter_self]
  have final : δ/2 ≤ H.real {v | v ∈ E ∧ 8*(k:ℝ) < ‖fresh v‖} := by
    rw [cond_set, ← transfer]
    linarith only [tail, tiny, hδ]
  exact final

/-! ## The two conjuncts of `CapBodyNoDisc` -/

section Cap
variable {d : ℕ} {I L : Type*}
  [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]

/-- Clause 1 of `CapBodyNoDisc`, verbatim. -/
def CapClause1 (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p : ℝ) (failure : ℕ → List (Rows I L) → Prop) (n k : ℕ) (i : I) (x : Cell d) (M : ℕ)
    (active : Finset ℕ) : Prop :=
    let μ := words (tickLaw I L a ha) M
    let kill := fun w : Fin M → Rows I L => proposalSigma T i x n active (greenCap A) failure w
    let visit := fun (w : Fin M → Rows I L) t => ‖pos T i (List.ofFn w) t-x‖≤(k:ℝ)
    let gap := 64*k*k
    let m := ⌈A*(k:ℝ)^2*Real.log k⌉₊
    ∀ j<(m-1)/gap, ∀ w,
      let τ := fun v => capStart (visit v) (kill v) gap j
      let b := τ w
      let H := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}
      τ w<kill w → μ H≠0 →
      let Q := ProbabilityTheory.cond μ H
      let state := run T (0,i,∅) ((List.ofFn w).take b)
      let fresh := fun v : Fin M → Rows I L =>
        Matrix.toEuclideanLin W (pos T state.2.1 ((List.ofFn v).drop b) gap)
      b+gap≤n →
      p≤Q.real {v | v∈H ∧ ‖fresh v‖>8*(k:ℝ)}

/-- Clause 3 of `CapBodyNoDisc`, verbatim. -/
def CapClause3 (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ) (failure : ℕ → List (Rows I L) → Prop) (n k : ℕ) (i : I) (x : Cell d) (M : ℕ)
    (active : Finset ℕ) : Prop :=
    let μ := words (tickLaw I L a ha) M
    let kill := fun w : Fin M → Rows I L => proposalSigma T i x n active (greenCap A) failure w
    let visit := fun (w : Fin M → Rows I L) t => ‖pos T i (List.ofFn w) t-x‖≤(k:ℝ)
    let Z := fun (w : Fin M → Rows I L) t => Matrix.toEuclideanLin W (pos T i (List.ofFn w) t-x)
    let gap := 64*k*k
    let m := ⌈A*(k:ℝ)^2*Real.log k⌉₊
    ∀ j<(m-1)/gap, ∀ w,
      let τ := fun v => capStart (visit v) (kill v) gap j
      let b := τ w
      let H := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}
      τ w<kill w → μ H≠0 →
      let e := fun v => capExitTick (fun t => ‖Z v t‖) k b gap (kill v)
      b+gap≤n →
      ∀ u, let E := stoppedProposalHistory e ⁻¹' {stoppedProposalHistory e u}
        e u<min (kill u) (b+gap+1) → μ E≠0 →
        (ProbabilityTheory.cond μ E)
          {v | ∃ t, e u<t ∧ t<kill v ∧ ‖Z v t‖≤2*(k:ℝ)}≤ENNReal.ofReal (1/2)

theorem capNoDisc_of_clauses (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1)
    (W : Matrix (Fin d) (Fin d) ℝ) (A p : ℝ) (failure : ℕ → List (Rows I L) → Prop)
    (n k : ℕ) (i : I) (x : Cell d) (M : ℕ) (active : Finset ℕ)
    (h1 : CapClause1 T a ha W A p failure n k i x M active)
    (h3 : CapClause3 T a ha W A failure n k i x M active) :
    CapBodyNoDisc T a ha W A p failure n k i x M active := by
  unfold CapBodyNoDisc
  unfold CapClause1 at h1
  unfold CapClause3 at h3
  intro _ _ _ _ _ _ j hj w _ _ _ hlive hμ _ _ _ _ hb
  exact ⟨h1 j hj w hlive hμ hb, h3 j hj w hlive hμ hb⟩

end Cap

/-! ## Clause 1 for the actual walk -/

section Clause1
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
  [MeasurableSpace L] [MeasurableSingletonClass L]

/-- **Clause 1 of `CapBodyNoDisc` for the actual ORRW.**  For `d ≥ 4` there is `k₀` (depending only
on the geometry) such that for every `k ≥ k₀`, every `a ≥ 1/2`, every horizon `n` with splices,
whitening `W Q_n W = 1`, a Brownian realization at `n`, every `p ≤ 1/6`, every `failure`, start type
`i`, centre `x`, and active set: `CapClause1`. -/
theorem cap_clause_one {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
      ∀ n : ℕ, Splices T (tickLaw I L a ha) n →
      ∀ W : Matrix (Fin d) (Fin d) ℝ, W.IsHermitian →
      W * horizonMatrix T (tickLaw I L a ha) G.root n * W = 1 →
      (∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖) →
      StandardRealizationAt I L n →
      ∀ (A p : ℝ), p ≤ 1/6 → ∀ (failure : ℕ → List (Rows I L) → Prop) (i : I) (x : Cell d)
        (M : ℕ) (active : Finset ℕ), n+1 ≤ M →
        CapClause1 T a ha W A p failure n k i x M active := by
  classical
  obtain ⟨k₀, core⟩ := cap_fresh_tail_atom G (by omega : 0 < d)
  refine ⟨k₀, ?_⟩
  intro k hk a ha weak n splice W sym white up real A p hp failure i x M active fit
  have half := half_margin hd
  obtain ⟨Ω, _, _, _, P, _, U, zero, cont, obs, ind, law⟩ := real
  unfold CapClause1
  intro _ kill visit _ _ j _ w τ b _ _ hμ _ _ _ hb
  have hb' : b + 64*k*k ≤ n := hb
  have hstop : ProposalStoppingRule τ :=
    capStart_stop visit kill (64*k*k) j (proposalSigma_stop T i x n active (greenCap A) failure M)
      (fun t w v past => by simp only [visit, pos, proposalReadPrefix_eq t w v past])
  have hfit : τ w + 64*k*k ≤ M := by
    change b + 64*k*k ≤ M
    omega
  have h := core k hk a ha weak n (by omega) splice W sym white up M τ hstop w hfit i hμ
    Ω P U zero cont obs ind law
  exact hp.trans (half.trans h)

end Clause1

/-! ## Combination with `capBody_at_green_scale` -/

section Combine
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
  [MeasurableSpace L] [MeasurableSingletonClass L]

/-- **`CapBody` at every Green call, with clause 3 as the only remaining cap obligation.**
`p ≤ 1/6` is admissible (so `p = 1/6`, forcing `A ≥ 153600` by `25600 ≤ p A`). -/
theorem capBody_green_of_clause3 {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d) :
    ∃ b₀ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
      ∀ (W : Matrix (Fin d) (Fin d) ℝ), W.IsHermitian →
      (∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖) →
      (∀ z : Cell d, ‖z‖ ≤ 2*‖Matrix.toEuclideanLin W z‖) →
      ∀ (A p : ℝ), p ≤ 1/6 → ∀ (n b j : ℕ), b₀ ≤ b → b ≤ greenTopLevel n →
      j ≤ greenTopLevel n - b → 100*(2^greenTopLevel n)^2 < n →
      Splices T (tickLaw I L a ha) n →
      W * horizonMatrix T (tickLaw I L a ha) G.root n * W = 1 →
      StandardRealizationAt I L n →
      ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
      CapClause3 T a ha W A (recordedFailure T i x (greenCap A)) n (greenScale b j) i x M
        (greenActive b (greenTopLevel n-b) (j+1)) →
      CapBody T a ha W A p (recordedFailure T i x (greenCap A)) n (greenScale b j) i x M
        (greenActive b (greenTopLevel n-b) (j+1)) := by
  obtain ⟨k₀, one⟩ := cap_clause_one G hd
  refine ⟨max 28 k₀, ?_⟩
  intro a ha weak W sym up low A p hp n b j hb bt hj topsq splice white real i x M fit h3
  have hb28 : 28 ≤ b := (le_max_left 28 k₀).trans hb
  have hk₀ : k₀ ≤ greenScale b j := by
    have h1 : k₀ ≤ b := (le_max_right 28 k₀).trans hb
    have h2 : b ≤ b + j := Nat.le_add_right b j
    exact (h1.trans (h2.trans (le_two_pow (b+j))))
  have h1 := one (greenScale b j) hk₀ a ha weak n splice W sym white up real A p hp
    (recordedFailure T i x (greenCap A)) i x M (greenActive b (greenTopLevel n-b) (j+1)) fit
  exact capBody_at_green_scale T a ha W up low A p n b j hb28 bt hj topsq i x M fit
    (capNoDisc_of_clauses T a ha W A p _ n _ i x M _ h1 h3)

end Combine

#print axioms err_small
#print axioms half_margin
#print axioms cap_fresh_tail_atom
#print axioms capNoDisc_of_clauses
#print axioms cap_clause_one
#print axioms capBody_green_of_clause3

end ORRW.Theorem11.Coupling
