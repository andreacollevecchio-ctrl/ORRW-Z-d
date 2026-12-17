import GreenRecordedCrossings
import PeriodicCovariance

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum

open private ORRW.Theorem11.Coupling.runInNewCoordinates
  ORRW.Theorem11.Coupling.stateCoordinates from PeriodicCovariance

/-- A fixed invertible change of cells preserves every proposal-clock visit, word by word. -/
theorem pos_in_new_coordinates {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) (i : I) (w : List (Rows I L)) (t : ℕ) :
    pos (changeCoordinates W T) i w t = Matrix.toEuclideanLin W (pos T i w t) := by
  have h := ORRW.Theorem11.Coupling.runInNewCoordinates T W inv (w.take t) (0,i,∅)
  have zero : ORRW.Theorem11.Coupling.stateCoordinates W (0,i,(∅ : Marks (Cell d) I)) = (0,i,∅) := by simp [ORRW.Theorem11.Coupling.stateCoordinates]
  rw [zero] at h
  exact congrArg Prod.fst h

/-- Pull a normalized Green estimate back to the manuscript cell coordinates. The
constant changes by a factor depending only on the fixed inverse map. -/
theorem greenBound_original_coordinates {d : ℕ} {I L : Type*} [Fintype I] [Fintype L]
    [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) (a : ℝ≥0∞) (ha : a ≤ 1) (K : ℝ)
    (n : ℕ) (bound : GreenBound (changeCoordinates W T) a ha K n) :
    GreenBound T a ha (K * (1+‖(matrixCellEquiv W inv).symm.toContinuousLinearMap‖)^2) n := by
  intro i x M fit
  let e := matrixCellEquiv W inv
  let D := 1+‖e.symm.toContinuousLinearMap‖
  have Dpos : 0 < D := by dsimp [D]; positivity
  have visit : proposalGreenSum T i x n M a ha =
      proposalGreenSum (changeCoordinates W T) i (e x) n M a ha := by
    unfold proposalGreenSum
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    ext w
    change (pos T i (List.ofFn w) t = x) ↔ _
    rw [Set.mem_setOf_eq, pos_in_new_coordinates T W inv]
    exact e.injective.eq_iff.symm
  have h := bound i (e x) M fit
  rw [← visit] at h
  have numer : 0 ≤ proposalGreenSum T i x n M a ha :=
    Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hx := e.symm.toContinuousLinearMap.le_opNorm (e x)
  change ‖e.symm (e x)‖ ≤ _ at hx
  rw [e.symm_apply_apply] at hx
  have norms : 1+‖x‖ ≤ D*(1+‖e x‖) := by
    dsimp only [D]; nlinarith [norm_nonneg (e x), norm_nonneg e.symm.toContinuousLinearMap]
  have squares := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+‖x‖) norms 2
  rw [mul_pow] at squares
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ proposalGreenSum T i x n M a ha * (D^2*(1+‖e x‖)^2) := mul_le_mul_of_nonneg_left squares numer
    _ = (proposalGreenSum T i x n M a ha * (1+‖e x‖)^2)*D^2 := by ring
    _ ≤ K*D^2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 h) (sq_nonneg _)

/-- Lattice packing in normalized coordinates uses the image of the original lattice. -/
theorem tableInLattice_changeCoordinates {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (lat : LatticeTable T) (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) :
    TableInLattice (changeCoordinates W T) (matrixCellEquiv W inv) := by
  intro i l g j hit
  cases ht : T i l with
  | none => simp [changeCoordinates,ht] at hit
  | some z =>
    obtain ⟨v,k⟩ := z
    have pair : (Matrix.toEuclideanLin W v,k)=(g,j) := by simpa [changeCoordinates,ht] using hit
    obtain ⟨w,hw⟩ := lat i l v k ht
    refine ⟨w,?_⟩
    have cell : Matrix.toEuclideanLin W v = g := congrArg Prod.fst pair
    rw [← cell]
    exact ((matrixCellEquiv W inv).symm_apply_apply v).trans hw

universe uBM
/-- A single spectral normalization, reinforcement threshold and base threshold work at
all horizons. The splices also provide the covariance window needed by the Green proof. -/
theorem periodicGreen_of_splices_entrances_brownian {d : ℕ} {I L F : Type*}
    [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d) (connected : LatticeConnected T)
    (rev : I × L ≃ I × L) (rt : ∀ p : I × L, (rev p).1=(move T p.1 p.2).2)
    (rd : ∀ p : I × L, (move T (rev p).1 (rev p).2).1 = -(move T p.1 p.2).1) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (a₀ : ℝ≥0∞) (b₀ : ℕ),
      2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ ∀ b ≥ b₀, ∀ A : ℝ, 153600 ≤ A →
      ∃ K : ℝ, 0 < K ∧ ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a → ∀ n : ℕ,
        let S := changeCoordinates W T
        (∀ m ≤ n, SpliceStage S (tickLaw I L a ha) m) →
        (∀ j, 100*(greenScale b j)^2 < n →
          EntranceFailureFam S a ha A 1 (fun i x => recordedFailure S i x (greenCap A)) n (greenScale b j)) →
        (b ≤ greenTopLevel n → 100*(2^greenTopLevel n)^2 < n → GreenBrownianInput.{uBM,_,_} d I L n) →
        GreenBound T a ha K n := by
  obtain ⟨Γ,pos,W,inv,a₀,N₀,_,_,_,half,lt,_,spectrum⟩ := periodicHorizonSpectrum G connected rev rt rd
  let S := changeCoordinates W T
  let Gs := geometryInNewCoordinates G W inv
  obtain ⟨B,green⟩ := greenBound_of_recorded_crossings.{uBM,_,_,_} Gs hd Gs.step Gs.step_nonneg Gs.edge
  refine ⟨W,inv,a₀,max B N₀,half,lt,?_⟩
  intro b hb A hA
  let C := greenUniformConstant A (64*(8*(1+1/(1/2:ℝ))^2)) 1 Gs.step b
  let D := 1+‖(matrixCellEquiv W inv).symm.toContinuousLinearMap‖
  refine ⟨max 1 (C*D^2), lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro a ha aa n _ stages entrances bm
  have normalized := green b ((le_max_left _ _).trans hb) a ha (half.trans aa) A hA n stages entrances (by
    intro bt large
    have nt : N₀ ≤ greenTopLevel n := (le_max_right _ _).trans (hb.trans bt)
    have hp := le_two_pow (greenTopLevel n)
    have hn : N₀ ≤ n := by nlinarith only [nt,hp,large,Nat.le_self_pow (by decide : 2 ≠ 0) (2^greenTopLevel n)]
    exact ⟨bm bt large,(spectrum a ha aa n hn (splices_of_stages S _ n stages)).1⟩)
  have original := greenBound_original_coordinates T W inv a ha C n normalized
  intro i x M fit
  exact (original i x M fit).trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

#print axioms pos_in_new_coordinates
#print axioms greenBound_original_coordinates
#print axioms tableInLattice_changeCoordinates
#print axioms periodicGreen_of_splices_entrances_brownian
end ORRW.Theorem11.Coupling
