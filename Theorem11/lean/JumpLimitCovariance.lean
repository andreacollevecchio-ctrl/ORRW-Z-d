import NearestVarianceFromPaddedChild

/-! The second moments of a weak limit of the actual genuine-jump polygons
are identified from the same periodic controller as the finite-time rate. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Classical Topology
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.Theorem11.Coupling
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum
open private ORRW.FreshLatticeSymmetry.NN.clipSq ORRW.FreshLatticeSymmetry.NN.scaledMoment from JumpVarianceLimit
variable {d : ℕ} [NeZero d]
local instance : MeasurableSpace (JumpPath d) := borel _
local instance : BorelSpace (JumpPath d) := ⟨rfl⟩

/-- A weak limit with bounded clipped second moments has a finite second moment. -/
private theorem integrable_sq_of_clips (ν : ProbabilityMeasure ℝ) (q : ℝ)
    (bound : ∀ k : ℕ, (∫ x, min (x^2) (k:ℝ) ∂(ν : Measure ℝ)) ≤ q) :
    Integrable (fun x : ℝ => x^2) (ν : Measure ℝ) := by
  let f := fun (k : ℕ) (x : ℝ) => ENNReal.ofReal (min (x^2) (k:ℝ))
  have sup (x : ℝ) : (⨆ k, f k x)=ENNReal.ofReal (x^2) := by
    apply le_antisymm (iSup_le (fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    apply le_iSup_of_le ⌈x^2⌉₊
    simp [f,min_eq_left (Nat.le_ceil (x^2))]
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x : ℝ => sq_nonneg x))).mpr ?_⟩
  simp_rw [← sup]
  rw [lintegral_iSup (f := f) (fun k => by dsimp [f]; fun_prop)
    (fun k l h x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h)))]
  refine lt_of_le_of_lt (iSup_le ?_) (show ENNReal.ofReal q < ⊤ from ENNReal.ofReal_lt_top)
  intro k
  have int : Integrable (fun x : ℝ => min (x^2) (k:ℝ)) (ν : Measure ℝ) := ORRW.NearestNeighbourVariance.bdd_int
    (P := (ν : Measure ℝ)) ((measurable_id.pow_const 2).min measurable_const)
    (fun x : ℝ => show ‖min (x^2) (k:ℝ)‖ ≤ (k:ℝ) by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]; exact min_le_right _ _)
  dsimp only [f]
  rw [← ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ (fun x : ℝ => le_min (sq_nonneg x) (Nat.cast_nonneg _)))]
  exact ENNReal.ofReal_le_ofReal (bound k)

private theorem scaled_sq_tendsto (a : ℝ≥0∞) (ha : a≤1) (l : Fin d)
    (q D : ℝ) (rate : ∀ n : ℕ, 1≤n → |variance d a ha n l-n*q| ≤ D*(n:ℝ)^(0.56:ℝ)) :
    Tendsto (fun n => ∫ ω,(scaledJumpCoord l n ω)^2 ∂law d a ha) atTop (𝓝 q) := by
  have h := ORRW.ProposalClockInvariance.normalized_tendsto (fun n => variance d a ha n l) q D
    (by intro n hn; simpa [Real.norm_eq_abs,smul_eq_mul] using rate n hn)
  apply h.congr
  intro n
  rw [ORRW.FreshLatticeSymmetry.NN.scaledMoment,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_inv_mul]
  rfl

private theorem clip_expect_le (a : ℝ≥0∞) (ha : a≤1) (l : Fin d) (k n : ℕ) :
    let g := ORRW.FreshLatticeSymmetry.NN.clipSq (k:ℝ) (Nat.cast_nonneg k)
    (∫ x,g x ∂(lawOf (law d a ha) (measurable_scaledJumpCoord l n) : Measure ℝ)) ≤
      ∫ ω,(scaledJumpCoord l n ω)^2 ∂law d a ha := by
  intro g
  rw [show (∫ x,g x ∂(lawOf (law d a ha) (measurable_scaledJumpCoord l n) : Measure ℝ)) =
      ∫ ω,g (scaledJumpCoord l n ω) ∂law d a ha from
    integral_map (measurable_scaledJumpCoord l n).aemeasurable g.continuous.aestronglyMeasurable]
  have ig : Integrable (fun ω => g (scaledJumpCoord l n ω)) (law d a ha) :=
    ORRW.NearestNeighbourVariance.bdd_int (g.continuous.measurable.comp (measurable_scaledJumpCoord l n))
      (fun ω => g.norm_coe_le_norm _)
  have ix : Integrable (fun ω => (scaledJumpCoord l n ω)^2) (law d a ha) := by
    simpa only [scaledJumpCoord,div_pow] using (integrable_jump_pow a ha l n 2).div_const ((Real.sqrt n)^2)
  exact integral_mono ig ix (fun ω => min_le_left ((scaledJumpCoord l n ω)^2) (k:ℝ))

/-- Weak convergence and the finite-time variance rate give finite second
moments for the limit before any Brownian identification. -/
theorem endpoint_limit_integrable_sq (a : ℝ≥0∞) (ha : a≤1) (l : Fin d)
    (q D : ℝ) (rate : ∀ n : ℕ, 1≤n → |variance d a ha n l-n*q| ≤ D*(n:ℝ)^(0.56:ℝ))
    (ν : ProbabilityMeasure ℝ)
    (weak : Tendsto (fun n => lawOf (law d a ha) (measurable_scaledJumpCoord l n)) atTop (𝓝 ν)) :
    Integrable (fun x : ℝ => x^2) (ν : Measure ℝ) := by
  apply integrable_sq_of_clips ν q
  intro k
  let g := ORRW.FreshLatticeSymmetry.NN.clipSq (k:ℝ) (Nat.cast_nonneg k)
  have conv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak g
  exact le_of_tendsto_of_tendsto' conv (scaled_sq_tendsto a ha l q D rate) (clip_expect_le a ha l k)

/-- At time one the weak limit is centered and all its squared coordinates
are integrable. Its centered covariance matrix is precisely the coefficient
of the finite-time variance rate times the identity. -/
theorem jump_endpoint_covariance_of_tail (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (q D H : ℝ) (hH : 0≤H)
    (tail : ∀ l : Fin d, DirectJumpTail a ha l 1 H)
    (rate : ∀ (n : ℕ) (l : Fin d), 1≤n → |variance d a ha n l-n*q| ≤ D*(n:ℝ)^(0.56:ℝ))
    (Λ : ProbabilityMeasure (JumpPath d)) (weak : Tendsto (jumpPolygonLaw a ha) atTop (𝓝 Λ)) :
    (∀ i : Fin d, Integrable (fun p => (endpoint p i)^2) (Λ : Measure _) ∧
      (∫ p,endpoint p i ∂(Λ : Measure _))=0) ∧
    ∀ i j : Fin d, (∫ p,endpoint p i*endpoint p j ∂(Λ : Measure _)) =
      (q • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := by
  have coordinate (i : Fin d) :
      Integrable (fun p => (endpoint p i)^2) (Λ : Measure _) ∧
        (∫ p,(endpoint p i)^2 ∂(Λ : Measure _))=q := by
    let c : Continuous (fun p : JumpPath d => endpoint p i) := (continuous_apply i).comp continuous_endpoint
    let ν := Λ.map c.measurable.aemeasurable
    have lim := endpoint_coord_limit a ha i Λ weak
    have sqint := endpoint_limit_integrable_sq a ha i q D (fun n hn => rate n i hn) ν lim
    have id := variance_coefficient_of_endpoint_limit a ha ap i 1 H zero_le_one hH
      (tail i) q D (fun n hn => rate n i hn) ν sqint lim
    exact ⟨sqint.comp_measurable c.measurable, (integral_map c.measurable.aemeasurable
      ((measurable_id.pow_const 2).aestronglyMeasurable)).symm.trans id.symm⟩
  refine ⟨fun i => ⟨(coordinate i).1,(jump_limit_scalar_moments a ha Λ weak i i i).1⟩,?_⟩
  intro i j
  rw [(jump_limit_scalar_moments a ha Λ weak i i j).2,(coordinate i).2]
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

#print axioms endpoint_limit_integrable_sq
#print axioms jump_endpoint_covariance_of_tail
end ORRW.FreshLatticeSymmetry.NN
