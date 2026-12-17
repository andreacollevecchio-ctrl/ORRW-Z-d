import EntranceControllerTransport
import ControllerGreenStep
import ControllerInductionEarlierScale

/-!
# The Green induction step with the failure predicate indexed by `(i, x)` (Task 49)

See the verification bundle for build order and axiom checks.

`ControllerGreenStep.lean` keeps one `failure : ℕ → List (Rows I L) → Prop` for all start types `i`
and centres `x`, while the concrete predicate `recordedFailure T i x (greenCap A)` depends on both.
Everything below re-states `AnnulusInput`, `CapInput`, `ScaleStage` and `greenBound_of_stages` with
`failure : I → Cell d → ℕ → List (Rows I L) → Prop`.  Each family statement for a constant family is
`Iff.rfl` to the old statement, so existing callers are unchanged.  Every proof that already fixes `i`
and `x` is specialised at `failure i x`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound

section Fam
variable {d : ℕ} {I L : Type*}
  [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-! ## 1. The inputs with a family-valued failure predicate -/

/-- The body of `AnnulusInput` at one start type, centre, supply, active set, base radius and cut. -/
def AnnulusBody (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ) (failure : ℕ → List (Rows I L) → Prop) (Cann : ℝ) (n : ℕ) (i : I) (x : Cell d)
    (M : ℕ) (act : Finset ℕ) (s : ℝ) (k : ℕ) : Prop :=
    let X := fun (w : Fin M → Rows I L) t => ‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) t-x)‖
    let kill := fun w : Fin M → Rows I L => proposalSigma T i x n act (greenCap A) failure w
    let μ := words (tickLaw I L a ha) M
    ∀ j<n+1, ∀ w l, (radialRecord (X w) s (kill w) k j).2=some (l+1) →
      let clock := fun v => (radialRecord (X v) s (kill v) k j).1
      let E := stoppedProposalHistory clock ⁻¹' {stoppedProposalHistory clock w}
      μ E≠0 →
      (ProbabilityTheory.cond μ E)
        {v | inwardAtTicks (stoppedRadius T i W x (labelRadius s (l+1)) (clock w) v)
          (kill v-clock w) n (1/2) 2} ≤ ENNReal.ofReal (1/5+Cann*(labelRadius s (l+1))^(-0.01:ℝ))

/-- `AnnulusInput` with `failure` depending on the start type and the centre. -/
def AnnulusInputFam (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ) (failure : I → Cell d → ℕ → List (Rows I L) → Prop) (Cann s0 : ℝ) (n : ℕ) : Prop :=
  ∀ (i : I) (x : Cell d) (M : ℕ), n+1≤M → ∀ act : Finset ℕ, ∀ s : ℝ, s0≤s → ∀ k : ℕ,
    AnnulusBody T a ha W A (failure i x) Cann n i x M act s k

theorem annulusInputFam_const (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1)
    (W : Matrix (Fin d) (Fin d) ℝ) (A : ℝ) (failure : ℕ → List (Rows I L) → Prop) (Cann s0 : ℝ)
    (n : ℕ) :
    AnnulusInputFam T a ha W A (fun _ _ => failure) Cann s0 n ↔
      AnnulusInput T a ha W A failure Cann s0 n := Iff.rfl

/-- The body of `CapInput` at one start type, centre, supply and active set. -/
def CapBody (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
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
      (∀ v∈H, b+gap<kill v →
        (∀ u, b<u → u≤b+gap → ‖Z v u‖<4*(k:ℝ)) →
        ‖fresh v-(Z v (b+gap)-Z v b)‖≤2*(k:ℝ)) ∧
      (∀ u, let E := stoppedProposalHistory e ⁻¹' {stoppedProposalHistory e u}
        e u<min (kill u) (b+gap+1) → μ E≠0 →
        (ProbabilityTheory.cond μ E)
          {v | ∃ t, e u<t ∧ t<kill v ∧ ‖Z v t‖≤2*(k:ℝ)}≤ENNReal.ofReal (1/2))

/-- `CapInput` with `failure` depending on the start type and the centre. -/
def CapInputFam (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p : ℝ) (failure : I → Cell d → ℕ → List (Rows I L) → Prop) (n k : ℕ) : Prop :=
  ∀ (i : I) (x : Cell d) (M : ℕ), n+1≤M → ∀ active : Finset ℕ, (∀ q∈active, k<q) →
    CapBody T a ha W A p (failure i x) n k i x M active

theorem capInputFam_const (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1)
    (W : Matrix (Fin d) (Fin d) ℝ) (A p : ℝ) (failure : ℕ → List (Rows I L) → Prop) (n k : ℕ) :
    CapInputFam T a ha W A p (fun _ _ => failure) n k ↔ CapInput T a ha W A p failure n k := Iff.rfl

/-- `ScaleStage` with a family-valued failure predicate. -/
def ScaleStageFam (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p Cf : ℝ) (failure : I → Cell d → ℕ → List (Rows I L) → Prop) (j : ℕ) : Prop :=
  ∀ n, 100*j^2<n → CapInputFam T a ha W A p failure n j ∧ EntranceFailureFam T a ha A Cf failure n j

theorem scaleStageFam_const (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1)
    (W : Matrix (Fin d) (Fin d) ℝ) (A p Cf : ℝ) (failure : ℕ → List (Rows I L) → Prop) (j : ℕ) :
    ScaleStageFam T a ha W A p Cf (fun _ _ => failure) j ↔
      ScaleStage T a ha W A p Cf failure j := Iff.rfl

/-! ## 2. The pointwise entrance bound, at a fixed `(i, x, M, act)` -/

set_option maxHeartbeats 1600000 in
/-- `entrance_of_annulus` with the annulus input needed only at the fixed start, centre, supply and
active set (the proof of `entrance_of_annulus` read `ann` only there). -/
theorem entrance_of_annulus_at_label {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ) (failure : ℕ → List (Rows I L) → Prop) (J Cann Kc c0 : ℝ) (J0 : 0≤J)
    (edge : ∀ i l u j, T i l=some (u,j) → ‖u‖≤J)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (c0p : 0<c0) (lowW : ∀ z : Cell d, c0*‖z‖≤‖Matrix.toEuclideanLin W z‖)
    (hC : 0≤Cann) (hK : 0≤Kc)
    (credit : (15/4)*Cann≤Kc*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (n : ℕ) (i : I) (x : Cell d) (M : ℕ) (fit : n+1≤M) (act : Finset ℕ) (k : ℕ) (hk : 1≤k)
    (ann : ∀ k0 : ℕ, labelRadius (8*(k:ℝ)) k0 ≤ ‖Matrix.toEuclideanLin W x‖ → AnnulusBody T a ha W A failure Cann n i x M act (8*(k:ℝ)) k0)
    (large : 2*J<8*(k:ℝ)) (small : Kc*(8*(k:ℝ))^(-0.01:ℝ)≤1/2) :
    (words (tickLaw I L a ha) M).real
        {w | ∃ t<proposalSigma T i x n act (greenCap A) failure w,
          ‖pos T i (List.ofFn w) t-x‖≤4*(k:ℝ)} ≤
      (64*(8*(1+1/c0)^2))*(k:ℝ)^2/(1+‖x‖)^2 := by
  classical
  have kr : (1:ℝ)≤k := by exact_mod_cast hk
  have s8 : (8:ℝ)≤8*k := by linarith
  have spos : (0:ℝ)<8*k := by linarith
  have xlow := lowW x
  have Nx : ‖Matrix.toEuclideanLin W (-x)‖=‖Matrix.toEuclideanLin W x‖ := by
    rw [map_neg, norm_neg]
  refine greenEntranceFromWhitened (words (tickLaw I L a ha) M) (fun w t => pos T i (List.ofFn w) t)
    (fun w => proposalSigma T i x n act (greenCap A) failure w) W x (k:ℝ) (8*(1+1/c0)^2)
    whiten ?_
  by_cases lowcase : ‖Matrix.toEuclideanLin W x‖<8*(k:ℝ)
  · -- the start is already inside the whitened 8k-ball: the bound is trivial
    have one := (measureReal_mono (μ := words (tickLaw I L a ha) M)
      (Set.subset_univ {w : Fin M → Rows I L | ∃ t<proposalSigma T i x n act (greenCap A) failure w,
        ‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) t-x)‖≤8*(k:ℝ)})).trans
      measureReal_univ_eq_one.le
    refine one.trans ?_
    have hx : ‖x‖≤8*(k:ℝ)/c0 := by
      rw [le_div_iff₀ c0p]
      nlinarith [xlow, lowcase]
    have h1 : 1+‖x‖≤8*(k:ℝ)*(1+1/c0) := by
      have e : 8*(k:ℝ)*(1+1/c0)=8*k+8*k/c0 := by ring
      linarith
    have h2 : (1+‖x‖)^2≤(8*(k:ℝ)*(1+1/c0))^2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [le_div_iff₀ (by positivity)]
    calc 1*(1+‖x‖)^2 ≤ (8*(k:ℝ)*(1+1/c0))^2 := by linarith
      _ = (8*(k:ℝ))^2*(1+1/c0)^2 := mul_pow _ _ _
      _ ≤ 8*(1+1/c0)^2*(8*(k:ℝ))^2 := by
        nlinarith [mul_nonneg (sq_nonneg (8*(k:ℝ))) (sq_nonneg (1+1/c0))]
  · push_neg at lowcase
    obtain ⟨N,hN⟩ : ∃ N : ℝ, N=‖Matrix.toEuclideanLin W x‖ := ⟨_,rfl⟩
    rw [← hN] at lowcase xlow
    have Npos : 0<N := lt_of_lt_of_le spos lowcase
    obtain ⟨k0,hk0a,hk0b⟩ := exists_nat_pow_near (x := N/(8*(k:ℝ))) (y := (2:ℝ))
      (by rw [le_div_iff₀ spos]; linarith) one_lt_two
    have hlab : labelRadius (8*(k:ℝ)) k0≤N := by
      unfold labelRadius
      have := (le_div_iff₀ spos).1 hk0a
      linarith
    have hR : N<2*labelRadius (8*(k:ℝ)) k0 := by
      unfold labelRadius
      have := (div_lt_iff₀ spos).1 hk0b
      rw [pow_succ] at this
      linarith
    have lpos := labelRadius_pos spos k0
    have hit : (words (tickLaw I L a ha) M).real
        {w | ∃ t, t<proposalSigma T i x n act (greenCap A) failure w ∧
          ‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) t-x)‖≤8*(k:ℝ)} ≤
        8*((8*(k:ℝ))/(2*labelRadius (8*(k:ℝ)) k0))^2 :=
      proposalSigmaHitBound T i W x n M fit a ha act (greenCap A) failure (8*(k:ℝ)) J Cann Kc
        (2*labelRadius (8*(k:ℝ)) k0) k0 spos large J0 edge whiten hC hK small credit
        (by rw [Nx, ← hN]; exact hlab) (by linarith [lpos]) le_rfl
        (ann k0 (by rwa [← hN]))
    have q : (8*(k:ℝ))/(2*labelRadius (8*(k:ℝ)) k0)≤(8*(k:ℝ))/N :=
      div_le_div_of_nonneg_left spos.le Npos hR.le
    have hbd : 8*((8*(k:ℝ))/(2*labelRadius (8*(k:ℝ)) k0))^2≤8*((8*(k:ℝ))/N)^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_pos spos (by linarith [lpos])).le q 2) (by norm_num)
    refine hit.trans (hbd.trans ?_)
    have hx : ‖x‖≤N/c0 := by
      rw [le_div_iff₀ c0p]
      nlinarith [xlow]
    have hD : 1+‖x‖≤N*(1+1/c0) := by
      have e : N*(1+1/c0)=N+N/c0 := by ring
      linarith
    have hD2 : (1+‖x‖)^2≤N^2*(1+1/c0)^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hD 2
    rw [show 8*((8*(k:ℝ))/N)^2=8*(8*(k:ℝ))^2/N^2 by ring, div_le_iff₀ (pow_pos Npos 2),
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc 8*(8*(k:ℝ))^2*(1+‖x‖)^2≤8*(8*(k:ℝ))^2*(N^2*(1+1/c0)^2) :=
          mul_le_mul_of_nonneg_left hD2 (by positivity)
      _ = 8*(1+1/c0)^2*(8*(k:ℝ))^2*N^2 := by ring

theorem entrance_of_annulus_at {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ) (failure : ℕ → List (Rows I L) → Prop) (J Cann Kc c0 : ℝ) (J0 : 0≤J)
    (edge : ∀ i l u j, T i l=some (u,j) → ‖u‖≤J)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (c0p : 0<c0) (lowW : ∀ z : Cell d, c0*‖z‖≤‖Matrix.toEuclideanLin W z‖)
    (hC : 0≤Cann) (hK : 0≤Kc)
    (credit : (15/4)*Cann≤Kc*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (n : ℕ) (i : I) (x : Cell d) (M : ℕ) (fit : n+1≤M) (act : Finset ℕ) (k : ℕ) (hk : 1≤k)
    (ann : ∀ k0 : ℕ, AnnulusBody T a ha W A failure Cann n i x M act (8*(k:ℝ)) k0)
    (large : 2*J<8*(k:ℝ)) (small : Kc*(8*(k:ℝ))^(-0.01:ℝ)≤1/2) :
    (words (tickLaw I L a ha) M).real
        {w | ∃ t<proposalSigma T i x n act (greenCap A) failure w,
          ‖pos T i (List.ofFn w) t-x‖≤4*(k:ℝ)} ≤
      (64*(8*(1+1/c0)^2))*(k:ℝ)^2/(1+‖x‖)^2 := by
  exact entrance_of_annulus_at_label T a ha W A failure J Cann Kc c0 J0 edge whiten c0p lowW hC hK
    credit n i x M fit act k hk (fun k0 _ => ann k0) large small

#print axioms entrance_of_annulus_at

/-! ## 3. `greenControllerEstimates` from the calls it actually makes -/

/-- The annulus inputs `greenControllerEstimates` actually uses at one `(n, b, L', i, x, M)`:
the active sets are `greenActive b L' 0` (with base radius `8 · 2^b`) and `greenActive b L' (j+1)`
(with base radius `8 · 2^(b+j)`), `j ≤ L'`, and the cut index `k` is arbitrary. -/
def AnnulusCalls (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ) (failure : ℕ → List (Rows I L) → Prop) (Cann : ℝ) (n b L' : ℕ) (i : I) (x : Cell d)
    (M : ℕ) : Prop :=
  (∀ k : ℕ, AnnulusBody T a ha W A failure Cann n i x M (greenActive b L' 0)
      (8*(greenScale b 0:ℝ)) k) ∧
  ∀ j ≤ L', ∀ k : ℕ, AnnulusBody T a ha W A failure Cann n i x M (greenActive b L' (j+1))
      (8*(greenScale b j:ℝ)) k

/-- Only labels reached from an initial radius at least as large as the starting label. -/
def AnnulusLabelCalls (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ) (failure : ℕ → List (Rows I L) → Prop) (Cann : ℝ) (n b L' : ℕ) (i : I) (x : Cell d)
    (M : ℕ) : Prop :=
  (∀ k : ℕ, labelRadius (8*(greenScale b 0:ℝ)) k ≤ ‖Matrix.toEuclideanLin W x‖ →
      AnnulusBody T a ha W A failure Cann n i x M (greenActive b L' 0)
      (8*(greenScale b 0:ℝ)) k) ∧
  ∀ j ≤ L', ∀ k : ℕ, labelRadius (8*(greenScale b j:ℝ)) k ≤ ‖Matrix.toEuclideanLin W x‖ →
      AnnulusBody T a ha W A failure Cann n i x M (greenActive b L' (j+1))
      (8*(greenScale b j:ℝ)) k

set_option maxHeartbeats 1600000 in
/-- **`greenControllerEstimates` from the narrow calls.**  The cap input is needed only for the
active set `greenActive b L' (j+1)` at scale `greenScale b j`; the annulus input only at the calls
of `AnnulusCalls`; the entrance failure only as `EntranceFailureFam`. -/
theorem greenControllerEstimates_of_label_calls
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p Cf J Cann Kc c0 : ℝ) (failure : I → Cell d → ℕ → List (Rows I L) → Prop)
    (J0 : 0≤J) (edge : ∀ i l u j, T i l=some (u,j) → ‖u‖≤J)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (c0p : 0<c0) (lowW : ∀ z : Cell d, c0*‖z‖≤‖Matrix.toEuclideanLin W z‖)
    (hC : 0≤Cann) (hK : 0≤Kc)
    (credit : (15/4)*Cann≤Kc*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (pp : 0<p) (p1 : p≤1) (weight : 25600≤p*A)
    (n M b L' : ℕ) (hb : 1≤b) (fit : n+1≤M)
    (large : 2*J<8*(greenScale b 0:ℝ))
    (small : Kc*(8*(greenScale b 0:ℝ))^(-0.01:ℝ)≤1/2)
    (i : I) (x : Cell d)
    (ann : AnnulusLabelCalls T a ha W A (failure i x) Cann n b L' i x M)
    (capIn : ∀ j≤L', CapBody T a ha W A p (failure i x) n (greenScale b j) i x M
      (greenActive b L' (j+1)))
    (failIn : ∀ j≤L', EntranceFailureFam T a ha A Cf failure n (greenScale b j)) :
    greenControllerEstimates T i x n M b L' a ha A (64*(8*(1+1/c0)^2)) Cf (failure i x) := by
  classical
  have gpos : (0:ℝ)<(greenScale b 0:ℝ) := by exact_mod_cast greenScale_pos b 0
  have real_mono (j : ℕ) : (greenScale b 0:ℝ)≤(greenScale b j:ℝ) := by
    exact_mod_cast greenScale_mono b (Nat.zero_le j)
  have k1 (j : ℕ) : 1≤greenScale b j := by
    have := greenScale_ge_two hb j
    omega
  have largej (j : ℕ) : 2*J<8*(greenScale b j:ℝ) :=
    lt_of_lt_of_le large (by linarith [real_mono j])
  have smallj (j : ℕ) : Kc*(8*(greenScale b j:ℝ))^(-0.01:ℝ)≤1/2 :=
    le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith [gpos]) (by linarith [real_mono j]) (by norm_num) ) hK)
      small
  unfold greenControllerEstimates
  dsimp only
  refine ⟨?_, fun j hj => ?_⟩
  · exact entrance_of_annulus_at_label T a ha W A (failure i x) J Cann Kc c0 J0 edge whiten c0p lowW hC hK
      credit n i x M fit _ (greenScale b 0) (k1 0) ann.1 (largej 0) (smallj 0)
  · have hact := greenActive_gt b L' j
    refine ⟨?_, ?_, failIn j hj i x M fit _ hact⟩
    · exact entrance_of_annulus_at_label T a ha W A (failure i x) J Cann Kc c0 J0 edge whiten c0p lowW hC
        hK credit n i x M fit _ (greenScale b j) (k1 j) (ann.2 j hj) (largej j) (smallj j)
    · exact proposalVisitCapBound T i W x n M (greenScale b j) fit (k1 j) a ha _ (greenCap A)
        (failure i x) whiten A p pp p1 (cap_size A p pp p1 weight _ (greenScale_ge_two hb j)) weight
        (capIn j hj)

theorem greenControllerEstimates_of_calls
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p Cf J Cann Kc c0 : ℝ) (failure : I → Cell d → ℕ → List (Rows I L) → Prop)
    (J0 : 0≤J) (edge : ∀ i l u j, T i l=some (u,j) → ‖u‖≤J)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (c0p : 0<c0) (lowW : ∀ z : Cell d, c0*‖z‖≤‖Matrix.toEuclideanLin W z‖)
    (hC : 0≤Cann) (hK : 0≤Kc)
    (credit : (15/4)*Cann≤Kc*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (pp : 0<p) (p1 : p≤1) (weight : 25600≤p*A)
    (n M b L' : ℕ) (hb : 1≤b) (fit : n+1≤M)
    (large : 2*J<8*(greenScale b 0:ℝ))
    (small : Kc*(8*(greenScale b 0:ℝ))^(-0.01:ℝ)≤1/2)
    (i : I) (x : Cell d)
    (ann : AnnulusCalls T a ha W A (failure i x) Cann n b L' i x M)
    (capIn : ∀ j≤L', CapBody T a ha W A p (failure i x) n (greenScale b j) i x M
      (greenActive b L' (j+1)))
    (failIn : ∀ j≤L', EntranceFailureFam T a ha A Cf failure n (greenScale b j)) :
    greenControllerEstimates T i x n M b L' a ha A (64*(8*(1+1/c0)^2)) Cf (failure i x) := by
  exact greenControllerEstimates_of_label_calls T a ha W A p Cf J Cann Kc c0 failure J0 edge whiten
    c0p lowW hC hK credit pp p1 weight n M b L' hb fit large small i x
    ⟨fun k _ => ann.1 k, fun j hj k _ => ann.2 j hj k⟩ capIn failIn

#print axioms greenControllerEstimates_of_calls

/-- `greenControllerEstimates` from the family inputs `AnnulusInputFam`/`CapInputFam`
(the calls of `greenControllerEstimates_of_calls` are instances of them). -/
theorem greenControllerEstimates_of_inputs_fam
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p Cf J Cann Kc c0 s0 : ℝ) (failure : I → Cell d → ℕ → List (Rows I L) → Prop)
    (J0 : 0≤J) (edge : ∀ i l u j, T i l=some (u,j) → ‖u‖≤J)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (c0p : 0<c0) (lowW : ∀ z : Cell d, c0*‖z‖≤‖Matrix.toEuclideanLin W z‖)
    (hC : 0≤Cann) (hK : 0≤Kc)
    (credit : (15/4)*Cann≤Kc*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (pp : 0<p) (p1 : p≤1) (weight : 25600≤p*A)
    (n M b L' : ℕ) (hb : 1≤b) (fit : n+1≤M)
    (large : 2*J<8*(greenScale b 0:ℝ))
    (small : Kc*(8*(greenScale b 0:ℝ))^(-0.01:ℝ)≤1/2)
    (big : s0≤8*(greenScale b 0:ℝ))
    (ann : AnnulusInputFam T a ha W A failure Cann s0 n)
    (capIn : ∀ j≤L', CapInputFam T a ha W A p failure n (greenScale b j))
    (failIn : ∀ j≤L', EntranceFailureFam T a ha A Cf failure n (greenScale b j))
    (i : I) (x : Cell d) :
    greenControllerEstimates T i x n M b L' a ha A (64*(8*(1+1/c0)^2)) Cf (failure i x) := by
  have real_mono (j : ℕ) : (greenScale b 0:ℝ)≤(greenScale b j:ℝ) := by
    exact_mod_cast greenScale_mono b (Nat.zero_le j)
  have bigj (j : ℕ) : s0≤8*(greenScale b j:ℝ) := le_trans big (by linarith [real_mono j])
  refine greenControllerEstimates_of_calls T a ha W A p Cf J Cann Kc c0 failure J0 edge whiten c0p
    lowW hC hK credit pp p1 weight n M b L' hb fit large small i x ⟨?_, ?_⟩ ?_ failIn
  · exact fun k => ann i x M fit _ _ (bigj 0) k
  · exact fun j hj k => ann i x M fit _ _ (bigj j) k
  · exact fun j hj => capIn j hj i x M fit _ (greenActive_gt b L' j)

#print axioms greenControllerEstimates_of_inputs_fam

/-! ## 4. The concrete `hGr` with a family-valued failure predicate -/

set_option maxHeartbeats 1600000 in
/-- `greenBound_of_stages` with `failure` depending on `(i, x)`.  Both the stage hypotheses and the
annulus input are the family versions; `proposalGreenUniform` is applied at `failure i x`. -/
theorem greenBound_of_stages_fam
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p Cf J Cann Kc c0 s0 : ℝ) (failure : I → Cell d → ℕ → List (Rows I L) → Prop)
    (J0 : 0≤J) (Cf0 : 0≤Cf) (edge : ∀ i l u j, T i l=some (u,j) → ‖u‖≤J)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (c0p : 0<c0) (lowW : ∀ z : Cell d, c0*‖z‖≤‖Matrix.toEuclideanLin W z‖)
    (hC : 0≤Cann) (hK : 0≤Kc)
    (credit : (15/4)*Cann≤Kc*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (pp : 0<p) (p1 : p≤1) (weight : 25600≤p*A)
    (b : ℕ) (hb : 1≤b)
    (large : 2*J<8*(greenScale b 0:ℝ))
    (small : Kc*(8*(greenScale b 0:ℝ))^(-0.01:ℝ)≤1/2)
    (big : s0≤8*(greenScale b 0:ℝ))
    (ann : ∀ n, AnnulusInputFam T a ha W A failure Cann s0 n) :
    ∀ n, (∀ k, k≤n → SpliceStage T (tickLaw I L a ha) k) →
      (∀ j, greenScale b 0≤j → 100*j^2<n → ScaleStageFam T a ha W A p Cf failure j) →
      GreenBound T a ha (greenUniformConstant A (64*(8*(1+1/c0)^2)) Cf J b) n := by
  intro n hS hCs i x M fit
  have A0 : 0≤A := by
    by_contra h
    push_neg at h
    nlinarith
  refine proposalGreenUniform T i x n M b (by omega) a ha A (64*(8*(1+1/c0)^2)) Cf J A0
    (by positivity) Cf0 J0 edge (failure i x) ?_
  intro _ hbt topsq
  refine ⟨splices_of_stages T _ n hS, ?_⟩
  have stage (j : ℕ) (hj : j≤greenTopLevel n-b) :
      ScaleStageFam T a ha W A p Cf failure (greenScale b j) ∧ 100*(greenScale b j)^2<n := by
    have le : greenScale b j≤2^greenTopLevel n := by
      unfold greenScale
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have lt : 100*(greenScale b j)^2<n :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)) topsq
    exact ⟨hCs _ (greenScale_mono b (Nat.zero_le j)) lt,lt⟩
  exact greenControllerEstimates_of_inputs_fam T a ha W A p Cf J Cann Kc c0 s0 failure J0 edge
    whiten c0p lowW hC hK credit pp p1 weight n M b (greenTopLevel n-b) hb fit large small big
    (ann n) (fun j hj => ((stage j hj).1 n (stage j hj).2).1)
    (fun j hj => ((stage j hj).1 n (stage j hj).2).2) i x

#print axioms greenBound_of_stages_fam

/-- The constant-family specialisation reproduces `greenBound_of_stages` (existing callers). -/
theorem greenBound_of_stages_via_fam
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p Cf J Cann Kc c0 s0 : ℝ) (failure : ℕ → List (Rows I L) → Prop)
    (J0 : 0≤J) (Cf0 : 0≤Cf) (edge : ∀ i l u j, T i l=some (u,j) → ‖u‖≤J)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (c0p : 0<c0) (lowW : ∀ z : Cell d, c0*‖z‖≤‖Matrix.toEuclideanLin W z‖)
    (hC : 0≤Cann) (hK : 0≤Kc)
    (credit : (15/4)*Cann≤Kc*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (pp : 0<p) (p1 : p≤1) (weight : 25600≤p*A)
    (b : ℕ) (hb : 1≤b)
    (large : 2*J<8*(greenScale b 0:ℝ))
    (small : Kc*(8*(greenScale b 0:ℝ))^(-0.01:ℝ)≤1/2)
    (big : s0≤8*(greenScale b 0:ℝ))
    (ann : ∀ n, AnnulusInput T a ha W A failure Cann s0 n) :
    ∀ n, (∀ k, k≤n → SpliceStage T (tickLaw I L a ha) k) →
      (∀ j, greenScale b 0≤j → 100*j^2<n → ScaleStage T a ha W A p Cf failure j) →
      GreenBound T a ha (greenUniformConstant A (64*(8*(1+1/c0)^2)) Cf J b) n :=
  greenBound_of_stages_fam T a ha W A p Cf J Cann Kc c0 s0 (fun _ _ => failure) J0 Cf0 edge
    whiten c0p lowW hC hK credit pp p1 weight b hb large small big ann

set_option maxHeartbeats 1600000 in
/-- **The narrow `hGr`.**  The strongest form obtained: the annulus input is needed only at
`AnnulusCalls` (the Green hierarchy `greenActive b (top n - b) ·`, base radii `8 · 2^(b+j)`), the
cap input only for `greenActive b (top n - b) (j+1)` at scale `2^(b+j)` with `b + j ≤ top n`, and
the entrance failure only as `EntranceFailureFam` for the scales `2^(b+j)` at horizons `n > 100 · 4^(b+j)`. -/
theorem greenBound_of_label_calls
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p Cf J Cann Kc c0 : ℝ) (failure : I → Cell d → ℕ → List (Rows I L) → Prop)
    (J0 : 0≤J) (Cf0 : 0≤Cf) (edge : ∀ i l u j, T i l=some (u,j) → ‖u‖≤J)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (c0p : 0<c0) (lowW : ∀ z : Cell d, c0*‖z‖≤‖Matrix.toEuclideanLin W z‖)
    (hC : 0≤Cann) (hK : 0≤Kc)
    (credit : (15/4)*Cann≤Kc*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (pp : 0<p) (p1 : p≤1) (weight : 25600≤p*A)
    (b : ℕ) (hb : 1≤b)
    (large : 2*J<8*(greenScale b 0:ℝ))
    (small : Kc*(8*(greenScale b 0:ℝ))^(-0.01:ℝ)≤1/2)
    (annG : ∀ n (i : I) (x : Cell d) (M : ℕ), n+1≤M → b≤greenTopLevel n →
      100*(2^greenTopLevel n)^2<n →
      AnnulusLabelCalls T a ha W A (failure i x) Cann n b (greenTopLevel n-b) i x M)
    (capG : ∀ n (i : I) (x : Cell d) (M : ℕ), n+1≤M → b≤greenTopLevel n →
      100*(2^greenTopLevel n)^2<n → ∀ j≤greenTopLevel n-b,
      CapBody T a ha W A p (failure i x) n (greenScale b j) i x M
        (greenActive b (greenTopLevel n-b) (j+1)))
    (entG : ∀ j n, 100*(greenScale b j)^2<n →
      EntranceFailureFam T a ha A Cf failure n (greenScale b j)) :
    ∀ n, (∀ k, k≤n → SpliceStage T (tickLaw I L a ha) k) →
      GreenBound T a ha (greenUniformConstant A (64*(8*(1+1/c0)^2)) Cf J b) n := by
  intro n hS i x M fit
  have A0 : 0≤A := by
    by_contra h
    push_neg at h
    nlinarith
  refine proposalGreenUniform T i x n M b (by omega) a ha A (64*(8*(1+1/c0)^2)) Cf J A0
    (by positivity) Cf0 J0 edge (failure i x) ?_
  intro _ hbt topsq
  refine ⟨splices_of_stages T _ n hS, ?_⟩
  have lt (j : ℕ) (hj : j≤greenTopLevel n-b) : 100*(greenScale b j)^2<n := by
    have le : greenScale b j≤2^greenTopLevel n := by
      unfold greenScale
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)) topsq
  exact greenControllerEstimates_of_label_calls T a ha W A p Cf J Cann Kc c0 failure J0 edge whiten c0p
    lowW hC hK credit pp p1 weight n M b (greenTopLevel n-b) hb fit large small i x
    (annG n i x M fit hbt topsq) (capG n i x M fit hbt topsq)
    (fun j hj => entG j n (lt j hj))

theorem greenBound_of_calls
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p Cf J Cann Kc c0 : ℝ) (failure : I → Cell d → ℕ → List (Rows I L) → Prop)
    (J0 : 0≤J) (Cf0 : 0≤Cf) (edge : ∀ i l u j, T i l=some (u,j) → ‖u‖≤J)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (c0p : 0<c0) (lowW : ∀ z : Cell d, c0*‖z‖≤‖Matrix.toEuclideanLin W z‖)
    (hC : 0≤Cann) (hK : 0≤Kc)
    (credit : (15/4)*Cann≤Kc*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (pp : 0<p) (p1 : p≤1) (weight : 25600≤p*A)
    (b : ℕ) (hb : 1≤b)
    (large : 2*J<8*(greenScale b 0:ℝ))
    (small : Kc*(8*(greenScale b 0:ℝ))^(-0.01:ℝ)≤1/2)
    (annG : ∀ n (i : I) (x : Cell d) (M : ℕ), n+1≤M → b≤greenTopLevel n →
      100*(2^greenTopLevel n)^2<n →
      AnnulusCalls T a ha W A (failure i x) Cann n b (greenTopLevel n-b) i x M)
    (capG : ∀ n (i : I) (x : Cell d) (M : ℕ), n+1≤M → b≤greenTopLevel n →
      100*(2^greenTopLevel n)^2<n → ∀ j≤greenTopLevel n-b,
      CapBody T a ha W A p (failure i x) n (greenScale b j) i x M
        (greenActive b (greenTopLevel n-b) (j+1)))
    (entG : ∀ j n, 100*(greenScale b j)^2<n →
      EntranceFailureFam T a ha A Cf failure n (greenScale b j)) :
    ∀ n, (∀ k, k≤n → SpliceStage T (tickLaw I L a ha) k) →
      GreenBound T a ha (greenUniformConstant A (64*(8*(1+1/c0)^2)) Cf J b) n := by
  apply greenBound_of_label_calls T a ha W A p Cf J Cann Kc c0 failure J0 Cf0 edge whiten c0p lowW
    hC hK credit pp p1 weight b hb large small _ capG entG
  intro n i x M fit hbt topsq
  have ann := annG n i x M fit hbt topsq
  exact ⟨fun k _ => ann.1 k, fun j hj k _ => ann.2 j hj k⟩

#print axioms greenBound_of_label_calls
#print axioms greenBound_of_calls

/-! ## 5. Discharging the entrance component with `entrance_failure_scale_of_child_policies` -/

/-- The data of the fresh child scale (`D (R/20)`): a family `Cf` of conc-records at scale
`freshB (j²)` with the relations of the entrance theorem, and `FreshChildEstimate` at every
reachable centre. -/
def FreshData (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1) (Cv Pc K : ℝ) (j : ℕ) : Prop :=
  ∃ Cf : Cell d → Conc (Cell d), (∀ u, (Cf u).S.u = u) ∧
    (∀ u, (Cf u).S.R = (freshB (j^2) : ℝ)) ∧ (∀ u, (Cf u).S.h = freshh (freshB (j^2))) ∧
    (∀ u, (Cf u).rho = 1/100) ∧ (∀ u, (Cf u).K + 1 ≤ K) ∧ (∀ u, (3/4:ℝ) ≤ (Cf u).S.p) ∧
    (∀ u, (Cf u).M = visitCap Cv (freshB (j^2))) ∧
    (∀ i : I, ∀ u ∈ reachableCentres T i (j^2),
      FreshChildEstimate T i (tickLaw I L a ha) (j^2) u (Cf u) Pc)

/-- The data of the scale `j` itself (`D R`): `Cw` with the relations of the entrance theorem and
`ChildEstimateAt` at every centre, start type and padded horizon `M + j²` with `M ≥ n+1`. -/
def ChildData (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1) (Cv Pc Kc : ℝ) (j : ℕ) : Prop :=
  ∃ Cw : Cell d → Conc (Cell d), (∀ u, (Cw u).S.u = u) ∧ (∀ u, (Cw u).S.R = (j:ℝ)) ∧
    (∀ u, (Cw u).S.h = freshh j) ∧ (∀ u, (Cw u).rho = 1/100) ∧ (∀ u, (Cw u).K ≤ Kc) ∧
    (∀ u, (3/4:ℝ) ≤ (Cw u).S.p) ∧ (∀ u, (Cw u).M = visitCap Cv j) ∧
    ∀ n, 100*j^2<n → ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
      ChildEstimateAt T i (tickLaw I L a ha) j (M + j^2) x (Cw x) Pc

/-- **The entrance component of `ScaleStageFam`, from `entrance_failure_scale_of_child_policies`.**
For every sufficiently large scale `j`: the previous Green estimate `GreenBound (j²-1)`, the fresh
child data `D (j/20)` (`FreshData`), the child data `D j` (`ChildData`) and the cap clause
`CapInputFam` at every horizon `n > 100 j²` give `ScaleStageFam` with `Cf = 1` for the concrete
failure `fun i x => recordedFailure T i x (greenCap A)`.  The threshold is the one of the entrance
theorem (uniform in the start type `i`, the centre `x`, `n`, `M` and `act`). -/
theorem scaleStageFam_of_entrance {F : Type*} {T : Table (Cell d) I L} (G : Geometry F T)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (J : ℝ) (J0 : 0 ≤ J)
    (step : ∀ row z, ‖(tick T row z).1 - z.1‖ ≤ J)
    (Cv Pc P : ℝ) (hCv : 0 < Cv) (hP : P + 2*(d:ℝ) + 1 ≤ Pc) (hP1 : 2*(1000+(d:ℝ)) < P)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (h : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (B K Cg α Kc A : ℝ) (hK : 0 ≤ K) (hCg : 0 ≤ Cg) (hα : α ≤ 0.0005)
    (small : 2*(1-a.toReal)*Cg*(3*(1+J)^2)^h*(B+K+3) ≤ α)
    (hBc : Kc + 40000*Cv + 1 ≤ 2*B) (hA0 : 0 ≤ A) (hAC : A ≤ Cv)
    (W : Matrix (Fin d) (Fin d) ℝ) (p : ℝ) :
    ∃ R0 : ℕ, ∀ j : ℕ, R0 ≤ j → GreenBound T a ha Cg (j^2-1) →
      FreshData T a ha Cv Pc K j → ChildData T a ha Cv Pc Kc j →
      (∀ n, 100*j^2<n → CapInputFam T a ha W A p
        (fun i x => recordedFailure T i x (greenCap A)) n j) →
      ScaleStageFam T a ha W A p 1 (fun i x => recordedFailure T i x (greenCap A)) j := by
  obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.1
    (entrance_failure_scale_of_child_policies G e lat J J0 step Cv Pc P hCv hP hP1 noLoop holdHalf h
      height a ha weak B K Cg α Kc A hK hCg hα small hBc hA0 hAC)
  refine ⟨R0, fun j hj green fd cd cap n hn => ?_⟩
  obtain ⟨Cf, cu, cR, ch, cρ, cK, cp, cM, fresh⟩ := fd
  obtain ⟨Cw, wu, wR, wh, wρ, wK, wp, wM, child⟩ := cd
  exact ⟨cap n hn, hR0 j hj green Cf cu cR ch cρ cK cp cM fresh Cw wu wR wh wρ wK wp wM n
    (child n hn)⟩

#print axioms scaleStageFam_of_entrance

end Fam

end ORRW.Theorem11.Coupling

namespace ORRW.ControllerInductionEarlierScale

open ORRW.ControllerInductionOrder

section Induction

variable (S Bm Gr D C : ℕ → Prop)

/-! ## 6. The induction interface that supplies `GreenBound (R²−1)` to the comparison step

`ControllerInductionEarlierScale.induction_closes_earlier` hands the comparison step `C R` only
`D R`, `D (R/20)` and `Bm (R²)`.  The entrance theorem needs `GreenBound (R²−1)`.  At stage
`N = 100 R²` this is available, since `R² - 1 < N`; the proof below is that of
`induction_closes_earlier` with `hGrlt (R²-1)` passed to `hCstep`. -/

/-- **The induction closes, with `Gr (R²-1)` also passed to the comparison step.** -/
theorem induction_closes_earlier_gr {R0 Rstar nStar jStar : ℕ} {s r : ℕ → ℕ}
    (hR0 : 1 ≤ R0) (hn : (20 * R0) ^ 2 ≤ nStar) (h20 : 20 * R0 ≤ jStar)
    (hs : ∀ R, Rstar < R → R0 ≤ s R ∧ s R < R) (hr : ∀ R, Rstar < R → R0 ≤ r R ∧ r R < R)
    (hS0 : ∀ N, N < nStar → S N)
    (hD0 : ∀ R, R0 ≤ R → R ≤ Rstar → D R)
    (hC0 : ∀ j, R0 ≤ j → j < jStar → C j)
    (hBm : ∀ n, (∀ k, k ≤ n → S k) → Bm n)
    (hGr : ∀ n, (∀ k, k ≤ n → S k) → (∀ j, R0 ≤ j → 100 * j ^ 2 < n → C j) → Gr n)
    (hSstep : ∀ N, nStar ≤ N → Bm (N - 1) → Gr (N - 1) → D (Nat.sqrt N / 20) → S N)
    (hDstep : ∀ R, Rstar < R → D (s R) → D (r R) → Bm (4 * R ^ 2) → Gr (4 * R ^ 2) → D R)
    (hCstep : ∀ R, R0 ≤ R → jStar ≤ R → D R → D (R / 20) → Bm (R ^ 2) → Gr (R ^ 2 - 1) → C R) :
    ∀ N, S N ∧ ∀ R, R0 ≤ R → 100 * R ^ 2 = N → D R ∧ C R := by
  intro N
  refine Nat.strong_induction_on N ?_
  intro N ih
  have hSlt : ∀ k, k < N → S k := fun k hk => (ih k hk).1
  have hDC : ∀ R, R0 ≤ R → 100 * R ^ 2 < N → D R ∧ C R :=
    fun R hR hlt => (ih _ hlt).2 R hR rfl
  have hSthru : ∀ n, n < N → ∀ k, k ≤ n → S k :=
    fun n hn' k hk => hSlt k (lt_of_le_of_lt hk hn')
  have hCall : ∀ n, n < N → ∀ j, R0 ≤ j → 100 * j ^ 2 < n → C j :=
    fun n hn' j hj hlt => (hDC j hj (lt_trans hlt hn')).2
  have hBmlt : ∀ n, n < N → Bm n := fun n hn' => hBm n (hSthru n hn')
  have hGrlt : ∀ n, n < N → Gr n := fun n hn' => hGr n (hSthru n hn') (hCall n hn')
  have hnpos : 0 < (20 * R0) ^ 2 := pow_pos (by omega) 2
  have hSN : S N := by
    by_cases hN : N < nStar
    · exact hS0 N hN
    · push_neg at hN
      have hN1 : 1 ≤ N := by omega
      exact hSstep N hN (hBmlt (N - 1) (by omega)) (hGrlt (N - 1) (by omega))
        ((hDC (Nat.sqrt N / 20) (splice_scale_ge (le_trans hn hN)) (splice_stage_lt hN1)).1)
  refine ⟨hSN, fun R hR hRN => ?_⟩
  have hR1 : 1 ≤ R := le_trans hR0 hR
  have hR2 : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hlen : 4 * R ^ 2 < N := by rw [← hRN]; linarith
  have hlen2 : R ^ 2 < N := by rw [← hRN]; linarith
  have hD : D R := by
    by_cases hRs : R ≤ Rstar
    · exact hD0 R hR hRs
    · push_neg at hRs
      obtain ⟨hs0, hs1⟩ := hs R hRs
      obtain ⟨hr0, hr1⟩ := hr R hRs
      exact hDstep R hRs
        ((hDC _ hs0 (by rw [← hRN]; exact child_stage_lt hs1)).1)
        ((hDC _ hr0 (by rw [← hRN]; exact child_stage_lt hr1)).1)
        (hBmlt _ hlen) (hGrlt _ hlen)
  by_cases hRj : R < jStar
  · exact ⟨hD, hC0 R hR hRj⟩
  · push_neg at hRj
    obtain ⟨hR20, hst⟩ := earlier_scale h20 hRj hR1
    have hD20 : D (R / 20) := (hDC _ hR20 (by rw [← hRN]; exact hst)).1
    exact ⟨hD, hCstep R hR hRj hD hD20 (hBmlt _ hlen2) (hGrlt (R ^ 2 - 1) (by omega))⟩

/-- All estimates for all horizons (revised interface). -/
theorem all_estimates_earlier_gr {R0 Rstar nStar jStar : ℕ} {s r : ℕ → ℕ}
    (hR0 : 1 ≤ R0) (hn : (20 * R0) ^ 2 ≤ nStar) (h20 : 20 * R0 ≤ jStar)
    (hs : ∀ R, Rstar < R → R0 ≤ s R ∧ s R < R) (hr : ∀ R, Rstar < R → R0 ≤ r R ∧ r R < R)
    (hS0 : ∀ N, N < nStar → S N)
    (hD0 : ∀ R, R0 ≤ R → R ≤ Rstar → D R)
    (hC0 : ∀ j, R0 ≤ j → j < jStar → C j)
    (hBm : ∀ n, (∀ k, k ≤ n → S k) → Bm n)
    (hGr : ∀ n, (∀ k, k ≤ n → S k) → (∀ j, R0 ≤ j → 100 * j ^ 2 < n → C j) → Gr n)
    (hSstep : ∀ N, nStar ≤ N → Bm (N - 1) → Gr (N - 1) → D (Nat.sqrt N / 20) → S N)
    (hDstep : ∀ R, Rstar < R → D (s R) → D (r R) → Bm (4 * R ^ 2) → Gr (4 * R ^ 2) → D R)
    (hCstep : ∀ R, R0 ≤ R → jStar ≤ R → D R → D (R / 20) → Bm (R ^ 2) → Gr (R ^ 2 - 1) → C R) :
    (∀ N, S N) ∧ (∀ R, R0 ≤ R → D R ∧ C R) ∧ (∀ n, Bm n ∧ Gr n) := by
  have H := induction_closes_earlier_gr S Bm Gr D C hR0 hn h20 hs hr hS0 hD0 hC0 hBm hGr hSstep
    hDstep hCstep
  have hS : ∀ N, S N := fun N => (H N).1
  have hDC : ∀ R, R0 ≤ R → D R ∧ C R := fun R hR => (H (100 * R ^ 2)).2 R hR rfl
  exact ⟨hS, hDC, fun n => ⟨hBm n (fun k _ => hS k),
    hGr n (fun k _ => hS k) (fun j hj _ => (hDC j hj).2)⟩⟩

end Induction

#print axioms induction_closes_earlier_gr
#print axioms all_estimates_earlier_gr

end ORRW.ControllerInductionEarlierScale
