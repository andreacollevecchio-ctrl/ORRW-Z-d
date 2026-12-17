import CapFreshTail

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum

/-- Choose the exact whitener at the current horizon. Both operator bounds follow from
the two spectral inequalities in the normalized coordinates of periodicHorizonSpectrum. -/
theorem greenWhiteningAt {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (ν : Measure (Rows I L))
    [IsProbabilityMeasure ν] (i : I) (n : ℕ)
    (spec : ∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤ (horizonForm T ν i n u:ℝ) ∧
      (horizonForm T ν i n u:ℝ) ≤ (1.1:ℝ)*‖u‖^2) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, W.IsHermitian ∧ W * horizonMatrix T ν i n * W = 1 ∧
      (∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖) ∧
      (∀ z : Cell d, ‖z‖ ≤ 2*‖Matrix.toEuclideanLin W z‖) := by
  let Q := horizonMatrix T ν i n
  obtain ⟨_,W,_,sym,white,up⟩ := horizonWhitening Q (horizonMatrix_hermitian T ν i n)
    (fun u => (spec u).1.trans_eq (horizonMatrix_form T ν i n u).symm)
  refine ⟨W,sym,white,up,?_⟩
  intro z
  have upper := (spec (Matrix.toEuclideanLin W z)).2
  rw [← horizonMatrix_form, formAfterWhitening _ _ sym white] at upper
  by_contra! h
  nlinarith only [upper,sq_nonneg ‖Matrix.toEuclideanLin W z‖,
    mul_pos (sub_pos.mpr h) (show 0 < ‖z‖ + 2*‖Matrix.toEuclideanLin W z‖ by
      linarith only [h,norm_nonneg (Matrix.toEuclideanLin W z)])]

universe uBM
/-- Green assembly at each horizon from its own spectral window and Brownian realization,
the crossing and return bounds for its exact whitener, splices and entrance failure.
The choice of base exponent from the cap tail is uniform in the horizon and reinforcement. -/
theorem greenBound_of_horizon_inputs {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L]
    [Nonempty L] [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d) :
    ∃ b₀ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
    ∀ (A J Cann Kc : ℝ), 153600 ≤ A → 0 ≤ J →
      (∀ i l u j, T i l = some (u,j) → ‖u‖ ≤ J) → 0 ≤ Cann → 0 ≤ Kc →
      (15/4)*Cann ≤ Kc*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1) →
    ∀ b : ℕ, b₀ ≤ b → 2*J < 8*(greenScale b 0:ℝ) → Kc*(8*(greenScale b 0:ℝ))^(-0.01:ℝ) ≤ 1/2 →
    ∀ n : ℕ,
      let ν := tickLaw I L a ha
      let Q := horizonMatrix T ν G.root n
      let fail := fun i x => recordedFailure T i x (greenCap A)
      (∀ m ≤ n, SpliceStage T ν m) →
      (∀ j, 100*(greenScale b j)^2 < n → EntranceFailureFam T a ha A 1 fail n (greenScale b j)) →
      (b ≤ greenTopLevel n → 100*(2^greenTopLevel n)^2 < n →
        StandardRealizationAt.{uBM,_,_} I L n ∧
        (∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤ (horizonForm T ν G.root n u:ℝ) ∧
          (horizonForm T ν G.root n u:ℝ) ≤ (1.1:ℝ)*‖u‖^2)) →
      (b ≤ greenTopLevel n → 100*(2^greenTopLevel n)^2 < n →
        ∀ W : Matrix (Fin d) (Fin d) ℝ, W.IsHermitian → W*Q*W=1 →
        (∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖) →
        (∀ z : Cell d, ‖z‖ ≤ 2*‖Matrix.toEuclideanLin W z‖) →
        ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
          AnnulusLabelCalls T a ha W A (fail i x) Cann n b (greenTopLevel n-b) i x M ∧
          ∀ j ≤ greenTopLevel n-b, CapClause3 T a ha W A (fail i x) n (greenScale b j) i x M
            (greenActive b (greenTopLevel n-b) (j+1))) →
      GreenBound T a ha (greenUniformConstant A (64*(8*(1+1/(1/2:ℝ))^2)) 1 J b) n := by
  obtain ⟨bCap,cap⟩ := capBody_green_of_clause3.{_,_,_,uBM} (T := T) G hd
  refine ⟨max 1 bCap,?_⟩
  intro a ha weak A J Cann Kc hA J0 edge hC hK credit b hb large small n ν Q fail hS ent data calls i x M fit
  have hb1 := (le_max_left 1 bCap).trans hb
  have hbCap := (le_max_right 1 bCap).trans hb
  have A0 : 0 ≤ A := by linarith
  apply proposalGreenUniform T i x n M b (by omega) a ha A (64*(8*(1+1/(1/2:ℝ))^2))
    1 J A0 (by norm_num) (by norm_num) J0 edge (fail i x)
  intro _ bt topsq
  have splice := splices_of_stages T ν n hS
  obtain ⟨realize,spec⟩ := data bt topsq
  obtain ⟨W,sym,white,up,low⟩ := greenWhiteningAt T ν G.root n spec
  obtain ⟨ann,ret⟩ := calls bt topsq W sym white up low i x M fit
  refine ⟨splice, greenControllerEstimates_of_label_calls T a ha W A (1/6) 1 J Cann Kc (1/2) fail
    J0 edge up (by norm_num) (fun z => by linarith only [low z]) hC hK credit
    (by norm_num) (by norm_num) (weight_of_A A hA) n M b (greenTopLevel n-b) hb1 fit large small
    i x ann (fun j hj => ?_) (fun j hj => ?_)⟩
  · exact cap a ha weak W sym up low A (1/6) le_rfl n b j hbCap bt hj topsq
      splice white realize i x M fit (ret j hj)
  · apply ent j
    have le : greenScale b j ≤ 2^greenTopLevel n :=
      Nat.pow_le_pow_right (by decide) (by omega : b+j ≤ greenTopLevel n)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left le 2)) topsq

#print axioms greenWhiteningAt
#print axioms greenBound_of_horizon_inputs
end ORRW.Theorem11.Coupling
