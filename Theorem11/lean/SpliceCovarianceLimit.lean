import PeriodicGreenAndClock
import BrownianCovarianceContinuity

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology InnerProductSpace Matrix
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization JumpClock
open private formPolarization from PeriodicCovariance

private theorem matrixForm_limit {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (conv : Tendsto A atTop (𝓝 Q)) (u : Cell d) :
    Tendsto (fun n => matrixForm (A n) u) atTop (𝓝 (matrixForm Q u)) := by
  have ent := fun j k => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp conv j) k
  simp only [matrixForm_sum]
  exact tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun k _ => (ent j k).const_mul _

variable {d : ℕ} {I F L : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L}

omit [Fintype F] in
/-- A single splice constant gives a limiting normalized covariance matrix
at every admissible reinforcement, and a quadratic-form error uniform in the
direction. The constant precedes the choice of reinforcement. -/
theorem horizon_covariance_limit_of_stages (G : Geometry F T) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a : ℝ≥0∞) (ha : a≤1), 2⁻¹≤a →
      let ν := tickLaw I L a ha
      (∀ n, SpliceStage T ν n) →
      ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.IsHermitian ∧
        Tendsto (horizonMatrix T ν G.root) atTop (𝓝 Q) ∧
        ∀ n : ℕ, 1≤n → ∀ u : Cell d, |matrixForm (horizonMatrix T ν G.root n) u - matrixForm Q u| ≤
          C*(n:ℝ)^(-(0.44:ℝ))*‖u‖^2 := by
  obtain ⟨_,C,_,C0,compare⟩ := covarianceOfWords G
  refine ⟨C,C0,?_⟩
  intro a ha half ν stages
  let A := horizonMatrix T ν G.root
  let b := fun n : ℕ => C*(n:ℝ)^(-(0.44:ℝ))
  have shrink : Tendsto b atTop (𝓝 0) := by
    simpa only [b,mul_zero] using ORRW.ProposalClockInvariance.tendsto_rpow_nat_neg.const_mul C
  have pair (n m : ℕ) (hn : 1≤n) (le : n≤m) (u : Cell d) :
      |matrixForm (A n) u - matrixForm (A m) u| ≤ b n * ‖u‖^2 := by
    rw [← matrixForm_sub]
    apply absMatrixForm_le
    intro v unit
    have ctr (x : Cell d) : |directionalProjection v x| ≤ ‖x‖ := by
      change |⟪v,x⟫_ℝ| ≤ ‖x‖
      simpa [unit] using abs_real_inner_le_norm v x
    rw [matrixForm_sub]
    simp only [A,horizonMatrix_variance]
    exact (compare a ha half m (splices_of_stages T ν m fun j _ => stages j)
      (directionalProjection v) ctr).2 n hn le
  have dirs (u : Cell d) : ∃ v : ℝ, Tendsto (fun n => matrixForm (A n) u) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε pos
    have sm : Tendsto (fun n => b n*‖u‖^2) atTop (𝓝 0) := by simpa using shrink.mul_const (‖u‖^2)
    obtain ⟨N,hn,bN⟩ := ((eventually_ge_atTop (1:ℕ)).and (sm.eventually (gt_mem_nhds pos))).exists
    refine ⟨N,fun m hm => ?_⟩
    rw [Real.dist_eq,abs_sub_comm]
    exact (pair N m hn hm u).trans_lt bN
  choose lim dir using dirs
  let e := fun j : Fin d => EuclideanSpace.single j (1:ℝ)
  let Q : Matrix (Fin d) (Fin d) ℝ := fun j k : Fin d => (lim (e j+e k)-lim (e j)-lim (e k))/2
  have entries (j k : Fin d) : Tendsto (fun n => A n j k) atTop (𝓝 (Q j k)) := by
    have h := (((dir (e j+e k)).sub (dir (e j))).sub (dir (e k))).div_const 2
    exact h.congr fun n => by
      rw [← formPolarization (horizonMatrix_hermitian T ν G.root n) j k]
      ring
  have conv := tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mpr (entries j))
  have sym : Q.IsHermitian := by
    ext j k
    change Q k j=Q j k
    dsimp only [Q]
    rw [add_comm (e k) (e j)]
    ring
  refine ⟨Q,sym,conv,?_⟩
  intro n hn u
  have limbound := ((tendsto_const_nhds (x := matrixForm (A n) u)).sub (matrixForm_limit conv u)).abs
  exact le_of_tendsto limbound ((eventually_ge_atTop n).mono fun m hm => pair n m hn hm u)

/-- The normalized clock covariance is positive definite at the splice limit;
rescaling by the positive genuine-jump rate preserves positive definiteness. -/
theorem periodic_posdef_covariance_of_stages [DecidableEq I] (G : Geometry F T)
    (connected : LatticeConnected T) (rev : I × L ≃ I × L)
    (rt : ∀ p : I × L, (rev p).1=(move T p.1 p.2).2)
    (rd : ∀ p : I × L, (move T (rev p).1 (rev p).2).1 = -(move T p.1 p.2).1) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (a₀ : ℝ≥0∞) (C : ℝ),
      2⁻¹≤a₀ ∧ a₀<1 ∧ 0≤C ∧ ∀ a (ha : a≤1), a₀≤a →
      let S := changeCoordinates W T
      let ν := tickLaw I L a ha
      (∀ n, SpliceStage S ν n) →
      ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosDef ∧ Tendsto (horizonMatrix S ν G.root) atTop (𝓝 Q) ∧
        (∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤ matrixForm Q u ∧ matrixForm Q u ≤ (1.1:ℝ)*‖u‖^2) ∧
        (∀ n : ℕ, 1≤n → ∀ u : Cell d, |matrixForm (horizonMatrix S ν G.root n) u-matrixForm Q u| ≤
          C*(n:ℝ)^(-(0.44:ℝ))*‖u‖^2) ∧ ∀ θ : ℝ, 0<θ → (θ⁻¹ • Q).PosDef := by
  obtain ⟨_,_,W,inv,u,N,_,_,_,half,lt,_,spectrum⟩ := periodicHorizonSpectrum G connected rev rt rd
  obtain ⟨C,C0,limit⟩ := horizon_covariance_limit_of_stages (geometryInNewCoordinates G W inv)
  refine ⟨W,inv,u,C,half,lt,C0,?_⟩
  intro a ha low S ν stages
  obtain ⟨Q,sym,conv,rate⟩ := limit a ha (half.trans low) stages
  have bd (v : Cell d) : (0.9:ℝ)*‖v‖^2 ≤ matrixForm Q v ∧ matrixForm Q v ≤ (1.1:ℝ)*‖v‖^2 := by
    have cv := matrixForm_limit conv v
    have ev : ∀ᶠ n : ℕ in atTop, (0.9:ℝ)*‖v‖^2 ≤ matrixForm (horizonMatrix S ν G.root n) v ∧
        matrixForm (horizonMatrix S ν G.root n) v ≤ (1.1:ℝ)*‖v‖^2 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [horizonMatrix_form]
      exact (spectrum a ha low n hn (splices_of_stages S ν n fun m _ => stages m)).1 v
    exact ⟨ge_of_tendsto cv (ev.mono fun _ h => h.1),le_of_tendsto cv (ev.mono fun _ h => h.2)⟩
  obtain ⟨pos,_,_⟩ := horizonWhitening Q sym (fun v => (bd v).1)
  exact ⟨Q,pos,conv,bd,rate,fun θ hθ => ORRW.JumpClockTimeChange.jump_covariance_posdef Q pos θ hθ⟩

#print axioms horizon_covariance_limit_of_stages
#print axioms periodic_posdef_covariance_of_stages
end ORRW.Theorem11.Coupling
