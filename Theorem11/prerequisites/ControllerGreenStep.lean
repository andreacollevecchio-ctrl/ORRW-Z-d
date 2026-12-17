import GreenTelescope

/-!
# The concrete Green-function step of the earlier-scale induction

Manuscript: Lemma `green` ("Order of the induction").  `ControllerInductionEarlierScale` needs

  `hGr : ∀ n, (∀ k ≤ n, S k) → (∀ j, R0 ≤ j → 100*j^2 < n → C j) → Gr n`.

This file proves that implication for the actual proposal walk, with

* `S k := SpliceStage k`   (the splice estimate at length `k`),
* `C j := ScaleStage j`    (the recorded comparison at scale `j`, at horizons `n > 100 j²`),
* `Gr n := GreenBound n`   (`proposalGreenSum ≤ K/(1+‖x‖)²` for every start type, target and tick supply).

## What is proved
* `splices_of_stages`: the stages `S k`, `k ≤ n`, give `Splices` through `n`.
* `entrance_of_annulus`: **the inverse-square entrance bound** `μ(enter 4k-ball) ≤ B k²/(1+‖x‖)²`
  for the actual walk killed by `proposalSigma` with any active set, from the stopped hitting bound
  `proposalSigmaHitBound`, converted to physical balls by `greenEntranceFromWhitened`.
* `greenControllerEstimates_of_inputs`: assembles the entrance bound, the visit-cap bound
  (`proposalVisitCapBound`) and the entrance-charged comparison failure into
  `greenControllerEstimates` at all active scales `2^(b+j)`, `j ≤ L'`.
* `greenBound_of_stages`: the concrete `hGr`.  At horizon `n` the scales used are `2^(b+j)` with
  `b+j ≤ greenTopLevel n`, and `100 (2^(b+j))² ≤ 100 (2^greenTopLevel n)² < n` is the strict
  inequality supplied by `proposalGreenUniform` (the branch `100 (2^greenTopLevel n)² < n`); the
  lower bound `R0 = 2^b ≤ 2^(b+j)` is checked likewise.

## Inputs that remain hypotheses (each is an explicit argument, none is an axiom)
* `AnnulusInput n`: the conditional inward-crossing bound `≤ 1/5 + C r^{-0.01}` at observed
  crossing histories for the killed walk (the `annulus` hypothesis of `proposalSigmaHitBound`).  It
  is the output of `stoppedAnnulusCrossing`, whose pathwise tracking input is the global splice
  (large radii) and the recorded comparison (small radii).  It is **not** derived here.
* `ScaleStage j`: the visit-cap displacement/return input of `proposalVisitCapBound` at scale `j`
  and the entrance-charged comparison failure bound `failure(k) ≤ Cf k^{-100} μ(enter)`, both for
  every later-scale active set, at horizons `n > 100 j²`.
* Whitening constants (`whiten`, `lowW`), the edge bound `J`, the constants `K`, `p`, `A`, `s0`
  and the choice of `b` large enough (`large`, `small`, `big`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum

/-! ## 1. The inputs, stated for the actual walk -/

/-- `S m`: the splice estimate at length `m` (one length of `Splices`). -/
def SpliceStage {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (m : ℕ) : Prop :=
  ∀ s i, i ≤ m → 2 ≤ m → (words ν m).real (FullBad T s i m) ≤ 1/(m:ℝ)^200

theorem splices_of_stages {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (n : ℕ)
    (h : ∀ k, k ≤ n → SpliceStage T ν k) : Splices T ν n :=
  fun s m i hi h2 hm => h m hm s i hi h2

/-- The conditional inward-crossing bound of the radial record, at every observed crossing
history of the walk killed by `proposalSigma` with any active set and every large annulus scale. -/
def AnnulusInput {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ) (A : ℝ)
    (failure : ℕ → List (Rows I L) → Prop) (Cann s0 : ℝ) (n : ℕ) : Prop :=
  ∀ (i : I) (x : Cell d) (M : ℕ), n+1≤M → ∀ act : Finset ℕ, ∀ s : ℝ, s0≤s → ∀ k : ℕ,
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

/-- The displacement, comparison and return input of the visit-cap bound at scale `k`, for every
active set consisting of later scales. -/
def CapInput {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ) (A p : ℝ)
    (failure : ℕ → List (Rows I L) → Prop) (n k : ℕ) : Prop :=
  ∀ (i : I) (x : Cell d) (M : ℕ), n+1≤M → ∀ active : Finset ℕ, (∀ q∈active, k<q) →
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

/-- The comparison failure at scale `k`, charged once at the entrance to the `4k`-ball. -/
def EntranceFailure {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (A Cf : ℝ)
    (failure : ℕ → List (Rows I L) → Prop) (n k : ℕ) : Prop :=
  ∀ (i : I) (x : Cell d) (M : ℕ), n+1≤M → ∀ act : Finset ℕ, (∀ q∈act, k<q) →
    let μ := words (tickLaw I L a ha) M
    let σ := fun w : Fin M → Rows I L => proposalSigma T i x n act (greenCap A) failure w
    let R := fun (w : Fin M → Rows I L) t => ‖pos T i (List.ofFn w) t-x‖
    μ.real {w | ∃ t<σ w, failure k ((List.ofFn w).take t)} ≤
      Cf*(k:ℝ)^(-100:ℝ)*μ.real {w | ∃ t<σ w, R w t≤4*(k:ℝ)}

/-- `C j`: the recorded comparison package at scale `j`, used at horizons `n > 100 j²`. -/
def ScaleStage {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p Cf : ℝ) (failure : ℕ → List (Rows I L) → Prop) (j : ℕ) : Prop :=
  ∀ n, 100*j^2<n → CapInput T a ha W A p failure n j ∧ EntranceFailure T a ha A Cf failure n j

/-- `Gr n`: the Green estimate for every start type, target and tick supply `M ≥ n+1`. -/
noncomputable def GreenBound {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (K : ℝ) (n : ℕ) : Prop :=
  ∀ (i : I) (x : Cell d) (M : ℕ), n+1≤M → proposalGreenSum T i x n M a ha≤K/(1+‖x‖)^2

/-! ## 2. Elementary facts about the active scales -/

theorem greenActive_gt (b L j : ℕ) : ∀ q∈greenActive b L (j+1), greenScale b j<q := by
  intro q hq
  obtain ⟨l,⟨lo,_⟩,eq⟩ := (greenActive_mem b L (j+1) q).1 hq
  rw [← eq]
  unfold greenScale
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem greenScale_mono (b : ℕ) {j l : ℕ} (h : j≤l) : greenScale b j≤greenScale b l := by
  unfold greenScale
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem greenScale_ge_two {b : ℕ} (hb : 1≤b) (j : ℕ) : 2≤greenScale b j := by
  have h : 2^1≤greenScale b j := by
    unfold greenScale
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  simpa using h

theorem cap_size (A p : ℝ) (pp : 0<p) (p1 : p≤1) (weight : 25600≤p*A) (k : ℕ) (hk : 2≤k) :
    256≤A*Real.log k := by
  have A0 : 0<A := by
    by_contra h
    push_neg at h
    nlinarith
  have A1 : 25600≤A := by nlinarith [mul_nonneg (sub_nonneg.2 p1) A0.le]
  have l2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at l2
  have lk : Real.log 2≤Real.log k :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have : (25600:ℝ)*0.5≤A*Real.log k :=
    mul_le_mul A1 (by linarith) (by norm_num) A0.le
  linarith

/-! ## 3. The inverse-square entrance bound -/

set_option maxHeartbeats 1600000 in
/-- The probability that the actual walk, killed by `proposalSigma` with any active set, enters the
`4k`-ball about `x` is at most `B k²/(1+‖x‖)²`.  A start inside the whitened `8k`-ball is trivial;
otherwise `proposalSigmaHitBound` is applied with the largest dyadic label `s 2^k0 ≤ ‖W x‖`. -/
theorem entrance_of_annulus {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ) (failure : ℕ → List (Rows I L) → Prop) (J Cann Kc c0 s0 : ℝ) (J0 : 0≤J)
    (edge : ∀ i l u j, T i l=some (u,j) → ‖u‖≤J)
    (whiten : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (c0p : 0<c0) (lowW : ∀ z : Cell d, c0*‖z‖≤‖Matrix.toEuclideanLin W z‖)
    (hC : 0≤Cann) (hK : 0≤Kc)
    (credit : (15/4)*Cann≤Kc*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (n : ℕ) (ann : AnnulusInput T a ha W A failure Cann s0 n)
    (i : I) (x : Cell d) (M : ℕ) (fit : n+1≤M) (act : Finset ℕ) (k : ℕ) (hk : 1≤k)
    (large : 2*J<8*(k:ℝ)) (small : Kc*(8*(k:ℝ))^(-0.01:ℝ)≤1/2) (big : s0≤8*(k:ℝ)) :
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
        (ann i x M fit act (8*(k:ℝ)) big k0)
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

#print axioms entrance_of_annulus

/-! ## 4. Assembling `greenControllerEstimates` -/

set_option maxHeartbeats 1600000 in
theorem greenControllerEstimates_of_inputs {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A p Cf J Cann Kc c0 s0 : ℝ) (failure : ℕ → List (Rows I L) → Prop)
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
    (ann : AnnulusInput T a ha W A failure Cann s0 n)
    (capIn : ∀ j≤L', CapInput T a ha W A p failure n (greenScale b j))
    (failIn : ∀ j≤L', EntranceFailure T a ha A Cf failure n (greenScale b j))
    (i : I) (x : Cell d) :
    greenControllerEstimates T i x n M b L' a ha A (64*(8*(1+1/c0)^2)) Cf failure := by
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
      (Real.rpow_le_rpow_of_nonpos (by linarith [gpos]) (by linarith [real_mono j]) (by norm_num)) hK)
      small
  have bigj (j : ℕ) : s0≤8*(greenScale b j:ℝ) := le_trans big (by linarith [real_mono j])
  have ent (j : ℕ) (act : Finset ℕ) :=
    entrance_of_annulus T a ha W A failure J Cann Kc c0 s0 J0 edge whiten c0p lowW hC hK credit
      n ann i x M fit act (greenScale b j) (k1 j) (largej j) (smallj j) (bigj j)
  unfold greenControllerEstimates
  dsimp only
  refine ⟨ent 0 _, fun j hj => ?_⟩
  have hact := greenActive_gt b L' j
  refine ⟨ent j _, ?_, failIn j hj i x M fit _ hact⟩
  exact proposalVisitCapBound T i W x n M (greenScale b j) fit (k1 j) a ha _ (greenCap A) failure
    whiten A p pp p1 (cap_size A p pp p1 weight _ (greenScale_ge_two hb j)) weight
    (capIn j hj i x M fit _ hact)

#print axioms greenControllerEstimates_of_inputs

/-! ## 5. The concrete `hGr` -/

set_option maxHeartbeats 1600000 in
/-- **The concrete `hGr`.**  With `S k := SpliceStage k`, `C j := ScaleStage j` and
`Gr n := GreenBound n`, for `R0 = 2^b`:

`∀ n, (∀ k ≤ n, S k) → (∀ j, R0 ≤ j → 100 j² < n → C j) → Gr n`.

At horizon `n` the scales used are `j = 2^(b+j')` with `b+j' ≤ greenTopLevel n`; the strict
inequality `100 j² < n` is `100 (2^(b+j'))² ≤ 100 (2^greenTopLevel n)² < n`, the latter being the
branch condition of `proposalGreenUniform`. -/
theorem greenBound_of_stages {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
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
      GreenBound T a ha (greenUniformConstant A (64*(8*(1+1/c0)^2)) Cf J b) n := by
  intro n hS hCs i x M fit
  have A0 : 0≤A := by
    by_contra h
    push_neg at h
    nlinarith
  refine proposalGreenUniform T i x n M b (by omega) a ha A (64*(8*(1+1/c0)^2)) Cf J A0
    (by positivity) Cf0 J0 edge failure ?_
  intro _ hbt topsq
  refine ⟨splices_of_stages T _ n hS, ?_⟩
  have stage (j : ℕ) (hj : j≤greenTopLevel n-b) :
      ScaleStage T a ha W A p Cf failure (greenScale b j) ∧ 100*(greenScale b j)^2<n := by
    have le : greenScale b j≤2^greenTopLevel n := by
      unfold greenScale
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have lt : 100*(greenScale b j)^2<n :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)) topsq
    exact ⟨hCs _ (greenScale_mono b (Nat.zero_le j)) lt,lt⟩
  exact greenControllerEstimates_of_inputs T a ha W A p Cf J Cann Kc c0 s0 failure J0 edge whiten
    c0p lowW hC hK credit pp p1 weight n M b (greenTopLevel n-b) hb fit large small big (ann n)
    (fun j hj => ((stage j hj).1 n (stage j hj).2).1)
    (fun j hj => ((stage j hj).1 n (stage j hj).2).2) i x

#print axioms splices_of_stages
#print axioms greenBound_of_stages

end ORRW.Theorem11.Coupling
