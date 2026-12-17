import GreenStepFamily
import RecordedComparisonFailure

/-!
# The discrepancy clause of `CapInput` for the actual walk (Task 49)

See the verification bundle for build order and axiom checks.

`CapInput` has three clauses at the observed cap-start history (`gap = 64 k²`):
1. `p ≤ Q.real {fresh displacement > 8k}`            (anti-concentration of the fresh walk),
2. the discrepancy `‖fresh − (Z(b+gap) − Z b)‖ ≤ 2k` on a surviving segment confined within `4k`,
3. the return probability `≤ 1/2` after the exit clock.

Clause 2 is proved here.  It is **not** derivable from the absence of a scale-`k` failure (the active
set only contains scales `> k`, so `kill` does not see `recordedFailure … k`).  It is derived instead
from the absence of a failure at the scale `32 k`, which lies in `greenActive b L' (j+1)` whenever
`j + 5 ≤ L'`; for the top five scales the global splice bound `2 n^0.06 ≤ 2k` replaces it
(`cover_greenActive`).  Clauses 1 and 3 are left as the hypothesis `CapBodyNoDisc`
(`capBody_of_noDisc`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound

section Cap
variable {d : ℕ} {I L : Type*}
  [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]

/-- `CapBody` without its discrepancy clause: clauses 1 (displacement lower bound) and 3 (return
probability after the exit clock).  **This is the remaining analytic input of `CapInput`.** -/
def CapBodyNoDisc (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p : ℝ) (failure : ℕ → List (Rows I L) → Prop) (n k : ℕ) (i : I) (x : Cell d) (M : ℕ)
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
      let Q := ProbabilityTheory.cond μ H
      let state := run T (0,i,∅) ((List.ofFn w).take b)
      let fresh := fun v : Fin M → Rows I L =>
        Matrix.toEuclideanLin W (pos T state.2.1 ((List.ofFn v).drop b) gap)
      let e := fun v => capExitTick (fun t => ‖Z v t‖) k b gap (kill v)
      b+gap≤n →
      p≤Q.real {v | v∈H ∧ ‖fresh v‖>8*(k:ℝ)} ∧
      (∀ u, let E := stoppedProposalHistory e ⁻¹' {stoppedProposalHistory e u}
        e u<min (kill u) (b+gap+1) → μ E≠0 →
        (ProbabilityTheory.cond μ E)
          {v | ∃ t, e u<t ∧ t<kill v ∧ ‖Z v t‖≤2*(k:ℝ)}≤ENNReal.ofReal (1/2))


theorem capStart_visit (visit : ℕ → Prop) (kill gap j : ℕ)
    (h : capStart visit kill gap j < kill) : visit (capStart visit kill gap j) := by
  cases j with
  | zero => exact (firstRecordTick_spec visit kill).2.2 h
  | succ j => exact (capStart_next_live visit kill gap j h).2

theorem r_pow (k : ℕ) : ((k:ℝ)^(1/(0.42:ℝ)))^(0.42:ℝ) = (k:ℝ) := by
  rw [← Real.rpow_mul (Nat.cast_nonneg k)]
  norm_num

theorem rpow_32 : (32:ℝ) = (2:ℝ)^(5:ℝ) := by
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem scale32_small (k : ℕ) (hk : 2 ≤ k) : ((32*k : ℕ):ℝ)^(0.13:ℝ) ≤ (k:ℝ) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kpos : (0:ℝ) < k := by linarith
  have h32 : (32:ℝ)^(0.13:ℝ) ≤ (2:ℝ)^(0.87:ℝ) := by
    rw [rpow_32, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (2:ℝ)^(0.87:ℝ) ≤ (k:ℝ)^(0.87:ℝ) :=
    Real.rpow_le_rpow (by norm_num) hk' (by norm_num)
  have hmul : ((32*k : ℕ):ℝ)^(0.13:ℝ) = (32:ℝ)^(0.13:ℝ) * (k:ℝ)^(0.13:ℝ) := by
    push_cast
    exact Real.mul_rpow (by norm_num) kpos.le
  have hk1 : (k:ℝ)^(0.87:ℝ) * (k:ℝ)^(0.13:ℝ) = k := by
    rw [← Real.rpow_add kpos]
    norm_num
  rw [hmul]
  calc (32:ℝ)^(0.13:ℝ) * (k:ℝ)^(0.13:ℝ) ≤ (k:ℝ)^(0.87:ℝ) * (k:ℝ)^(0.13:ℝ) :=
        mul_le_mul_of_nonneg_right (h32.trans h2) (Real.rpow_nonneg kpos.le _)
    _ = k := hk1

theorem toLin_sub3 (W : Matrix (Fin d) (Fin d) ℝ) (f P S x : Cell d) :
    Matrix.toEuclideanLin W (f - ((P - x) - (S - x))) =
      Matrix.toEuclideanLin W f -
        (Matrix.toEuclideanLin W (P - x) - Matrix.toEuclideanLin W (S - x)) := by
  simp only [map_sub]

omit [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] in
/-- **Clause 2 of `CapInput`.**  Surviving to `b + 64k²` under `proposalSigma` with the scale `32k`
active (or the global splice bound `n^0.06 ≤ k`), a segment confined within `4k` (whitened) after a
visit at `b` has fresh-vs-marked discrepancy at most `2k`.  The comparison used is
`recorded_track_whitened` at the scale `32k`: window `64k² ≤ (32k)²`, start `‖·‖ ≤ k ≤ 8k`,
confinement `9k ≤ 16k`, offset budget `(32k)^0.13 ≤ k`. -/
theorem cap_discrepancy (T : Table (Cell d) I L) (i : I) (x : Cell d)
    (W : Matrix (Fin d) (Fin d) ℝ) (up : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖)
    (low : ∀ z : Cell d, ‖z‖ ≤ 2*‖Matrix.toEuclideanLin W z‖)
    (n M k : ℕ) (hk : 2 ≤ k) (act : Finset ℕ) (cap : ℕ → ℕ)
    (cover : 32*k ∈ act ∨ (n:ℝ)^(0.06:ℝ) ≤ (k:ℝ))
    (v : Fin M → Rows I L) (b : ℕ) (hb : b + 64*k*k ≤ M)
    (visit : ‖pos T i (List.ofFn v) b - x‖ ≤ (k:ℝ))
    (alive : b + 64*k*k < proposalSigma T i x n act cap (recordedFailure T i x cap) v)
    (conf : ∀ u, b < u → u ≤ b + 64*k*k →
      ‖Matrix.toEuclideanLin W (pos T i (List.ofFn v) u - x)‖ < 4*(k:ℝ))
    (s : Cell d × I × Marks (Cell d) I) (hs : s = run T (0,i,∅) ((List.ofFn v).take b)) :
    ‖Matrix.toEuclideanLin W (pos T s.2.1 ((List.ofFn v).drop b) (64*k*k)) -
      (Matrix.toEuclideanLin W (pos T i (List.ofFn v) (b + 64*k*k) - x) -
        Matrix.toEuclideanLin W (pos T i (List.ofFn v) b - x))‖ ≤ 2*(k:ℝ) := by
  subst hs
  have kpos : (0:ℝ) < k := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h0 : (recordedState T i (List.ofFn v) b).1 = pos T i (List.ofFn v) b := rfl
  have hconf : ∀ u ≤ 64*k*k, ‖pos T i (List.ofFn v) (b+u) -
      (recordedState T i (List.ofFn v) b).1‖ ≤ ((32*k : ℕ):ℝ)/2 := by
    intro u hu
    rw [h0]
    rcases Nat.eq_zero_or_pos u with hu0 | upos
    · subst hu0
      rw [Nat.add_zero, sub_self, norm_zero]
      positivity
    · have c := conf (b+u) (by omega) (by omega)
      have l := low (pos T i (List.ofFn v) (b+u) - x)
      have tri := norm_sub_le (pos T i (List.ofFn v) (b+u) - x) (pos T i (List.ofFn v) b - x)
      rw [sub_sub_sub_cancel_right] at tri
      push_cast
      linarith
  have cov : 2*(n:ℝ)^(0.06:ℝ) ≤ 2*((k:ℝ)^(1/(0.42:ℝ)))^(0.42:ℝ) ∨
      (32*k ∈ act ∧ 64*k*k ≤ (32*k)^2 ∧
        ‖(recordedState T i (List.ofFn v) b).1 - x‖ ≤ ((32*k : ℕ):ℝ)/4 ∧
        (∀ u ≤ 64*k*k, ‖pos T i (List.ofFn v) (b+u) -
          (recordedState T i (List.ofFn v) b).1‖ ≤ ((32*k : ℕ):ℝ)/2) ∧
        2*((32*k : ℕ):ℝ)^(0.13:ℝ) ≤ 2*((k:ℝ)^(1/(0.42:ℝ)))^(0.42:ℝ)) := by
    rcases cover with h32 | glob
    · right
      refine ⟨h32, by nlinarith [Nat.zero_le (k*k)], ?_, hconf, ?_⟩
      · rw [h0]
        push_cast
        linarith
      · rw [r_pow]
        have := scale32_small k hk
        linarith
    · left
      rw [r_pow]
      linarith
  have track := recorded_track_whitened T i x n M act cap (32*k) b (64*k*k) (64*k*k) v W up
    ((k:ℝ)^(1/(0.42:ℝ))) 2 hb le_rfl cov alive
  dsimp only at track
  rw [r_pow] at track
  have e1 : pos T (run T (0,i,∅) ((List.ofFn v).take b)).2.1 ((List.ofFn v).drop b) (64*k*k) =
      pos T (recordedState T i (List.ofFn v) b).2.1
        (List.ofFn (proposalSuffix b (64*k*k) hb v)) (64*k*k) := by
    unfold pos
    rw [suffix_take v b (64*k*k) hb]
    rfl
  have key : pos T (run T (0,i,∅) ((List.ofFn v).take b)).2.1 ((List.ofFn v).drop b) (64*k*k) -
      ((pos T i (List.ofFn v) (b + 64*k*k) - x) - (pos T i (List.ofFn v) b - x)) =
      (recordedState T i (List.ofFn v) b).1 +
        pos T (recordedState T i (List.ofFn v) b).2.1
          (List.ofFn (proposalSuffix b (64*k*k) hb v)) (64*k*k) -
        pos T i (List.ofFn v) (b + 64*k*k) := by
    rw [e1, h0]
    abel
  rw [← toLin_sub3, key]
  exact track

/-- The threshold `n^0.09 ≥ 32` from `100 k² < n` and `2^28 ≤ k`. -/
theorem n_pow_big (k n : ℕ) (hk : 2^28 ≤ k) (h : 100*k^2 < n) : (32:ℝ) ≤ (n:ℝ)^(0.09:ℝ) := by
  have h1 : (2:ℝ)^(56:ℝ) ≤ (n:ℝ) := by
    have e : (2:ℝ)^(56:ℝ) = ((2^28 * 2^28 : ℕ) : ℝ) := by
      rw [show (56:ℝ) = ((56:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [e]
    have h28 : 2^28 * 2^28 ≤ k * k := Nat.mul_le_mul hk hk
    have hkk : k * k ≤ 100 * k^2 := by rw [sq]; omega
    have : 2^28 * 2^28 ≤ n := by omega
    exact_mod_cast this
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0:ℝ) ≤ 0.09)
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)] at h2
  have h3 : (32:ℝ) ≤ (2:ℝ)^(56*0.09:ℝ) := by
    rw [rpow_32]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  linarith

/-- At every call site of the Green hierarchy either `32k` is active or the global splice bound
applies. -/
theorem cover_greenActive (b L' j n : ℕ) (hbt : b + L' = greenTopLevel n) (hj : j ≤ L')
    (hn : 1 ≤ n) (big : (32:ℝ) ≤ (n:ℝ)^(0.09:ℝ)) :
    32*greenScale b j ∈ greenActive b L' (j+1) ∨ (n:ℝ)^(0.06:ℝ) ≤ (greenScale b j:ℝ) := by
  by_cases h5 : j + 5 ≤ L'
  · left
    refine (greenActive_mem b L' (j+1) _).2 ⟨j+5, ⟨by omega, h5⟩, ?_⟩
    unfold greenScale
    ring
  · right
    have sp := (greenTopLevel_spec n hn).2
    have le : ((2^greenTopLevel n : ℕ):ℝ) ≤ 16*(greenScale b j:ℝ) := by
      have : 2^greenTopLevel n ≤ 16*greenScale b j := by
        rw [← hbt]
        unfold greenScale
        calc 2^(b+L') ≤ 2^(b+j+4) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 16*2^(b+j) := by ring
      exact_mod_cast this
    have npos : (0:ℝ) < n := by exact_mod_cast hn
    have split : (n:ℝ)^(0.15:ℝ) = (n:ℝ)^(0.06:ℝ) * (n:ℝ)^(0.09:ℝ) := by
      rw [← Real.rpow_add npos]
      norm_num
    have p0 : 0 ≤ (n:ℝ)^(0.06:ℝ) := Real.rpow_nonneg npos.le _
    have := mul_le_mul_of_nonneg_left big p0
    linarith

/-- **`CapInput`'s three clauses from clauses 1 and 3.**  The discrepancy clause is proved
(`cap_discrepancy`); the cover hypothesis (`32 k` active, or the global splice bound) holds at every
call site of the Green hierarchy (`cover_greenActive`).  `failure` is the concrete family at
`(i, x)`. -/
theorem capBody_of_noDisc (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1)
    (W : Matrix (Fin d) (Fin d) ℝ) (up : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖)
    (low : ∀ z : Cell d, ‖z‖ ≤ 2*‖Matrix.toEuclideanLin W z‖) (A p : ℝ) (n k : ℕ)
    (hk : 2 ≤ k) (i : I) (x : Cell d) (M : ℕ) (fit : n+1 ≤ M) (active : Finset ℕ)
    (cover : 32*k ∈ active ∨ (n:ℝ)^(0.06:ℝ) ≤ (k:ℝ))
    (hno : CapBodyNoDisc T a ha W A p (recordedFailure T i x (greenCap A)) n k i x M active) :
    CapBody T a ha W A p (recordedFailure T i x (greenCap A)) n k i x M active := by
  unfold CapBody
  unfold CapBodyNoDisc at hno
  intro _ kill visit _ gap _ j hj w τ b H hlive hμ _ state _ _ hbn
  have h3 := hno j hj w hlive hμ hbn
  refine ⟨h3.1, ?_, h3.2⟩
  intro v hv hlt conf
  have hlt' : b + 64*k*k <
      proposalSigma T i x n active (greenCap A) (recordedFailure T i x (greenCap A)) v := hlt
  have hbn' : b + 64*k*k ≤ n := hbn
  have hbM : b + 64*k*k ≤ M := by omega
  have hh : stoppedProposalHistory τ v = stoppedProposalHistory τ w := hv
  have tv : τ v = b := congrArg Prod.fst hh
  have pv : (List.ofFn v).take b = (List.ofFn w).take b := by
    have hs : (List.ofFn v).take (τ v) = (List.ofFn w).take (τ w) := congrArg Prod.snd hh
    rw [tv] at hs
    exact hs
  have tlt : τ v < kill v := by
    rw [tv]
    exact lt_of_le_of_lt (Nat.le_add_right b gap) hlt
  have tvis : visit v (τ v) := capStart_visit (visit v) (kill v) gap j tlt
  rw [tv] at tvis
  exact cap_discrepancy T i x W up low n M k hk active (greenCap A) cover v b hbM tvis hlt' conf
    state (by change run T (0,i,∅) ((List.ofFn w).take b) = _; rw [pv])

/-- At the scales used by the Green proof the two remaining clauses suffice. -/
theorem capBody_at_green_scale (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1)
    (W : Matrix (Fin d) (Fin d) ℝ) (up : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖)
    (low : ∀ z : Cell d, ‖z‖ ≤ 2*‖Matrix.toEuclideanLin W z‖) (A p : ℝ) (n b j : ℕ)
    (hb : 28 ≤ b) (bt : b ≤ greenTopLevel n) (hj : j ≤ greenTopLevel n-b)
    (topsq : 100*(2^greenTopLevel n)^2 < n)
    (i : I) (x : Cell d) (M : ℕ) (fit : n+1 ≤ M) :
    let k := greenScale b j
    let active := greenActive b (greenTopLevel n-b) (j+1)
    CapBodyNoDisc T a ha W A p (recordedFailure T i x (greenCap A)) n k i x M active →
      CapBody T a ha W A p (recordedFailure T i x (greenCap A)) n k i x M active := by
  intro k active h
  have hk : 2^28 ≤ k := Nat.pow_le_pow_right (by decide) (by omega : 28 ≤ b+j)
  have top : k ≤ 2^greenTopLevel n := Nat.pow_le_pow_right (by decide) (by omega : b+j ≤ greenTopLevel n)
  have strict := lt_of_le_of_lt (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left top 2)) topsq
  exact capBody_of_noDisc T a ha W up low A p n k (by omega) i x M fit active
    (cover_greenActive b (greenTopLevel n-b) j n (by omega) hj (by omega) (n_pow_big k n hk strict)) h

#print axioms capBody_at_green_scale

end Cap

#print axioms cap_discrepancy
#print axioms cover_greenActive
#print axioms capBody_of_noDisc

end ORRW.Theorem11.Coupling
