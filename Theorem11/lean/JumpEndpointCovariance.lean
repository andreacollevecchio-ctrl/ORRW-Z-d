import JumpPathVariance

/-! Reflections and coordinate permutations pass to weak limits of the genuine
jump polygons. The covariance matrix can therefore be identified at time one. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Classical Topology
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.NearestNeighbourVariance ORRW.Theorem11.Coupling
variable {d : ℕ} [NeZero d]
local instance : MeasurableSpace (JumpPath d) := borel _
local instance : BorelSpace (JumpPath d) := ⟨rfl⟩

private theorem endpoint_invariance (a : ℝ≥0∞) (ha : a≤1) (Λ : ProbabilityMeasure (JumpPath d))
    (weak : Tendsto (jumpPolygonLaw a ha) atTop (𝓝 Λ))
    (g : (Fin d → ℝ) → (Fin d → ℝ)) (cg : Continuous g)
    (hom : ∀ (c : ℝ) x, g (c • x)=c • g x)
    (inv : ∀ n, (law d a ha).map (g ∘ W d n) = (law d a ha).map (W d n)) :
    (Λ : Measure _).map (g ∘ endpoint) = (Λ : Measure _).map endpoint := by
  have endc : Continuous (endpoint (d := d)) := continuous_endpoint
  have left := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ weak (cg.comp endc)
  have right := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ weak endc
  have finite (n) : ((jumpPolygonLaw a ha n).map (cg.comp endc).measurable.aemeasurable) =
      ((jumpPolygonLaw a ha n).map endc.measurable.aemeasurable) := by
    unfold jumpPolygonLaw
    rw [map_lawOf _ _ (cg.comp endc),map_lawOf _ _ endc]
    apply Subtype.ext
    let c := fun x : Fin d → ℝ => scale n • x
    have mc : Measurable c := measurable_const.smul measurable_id
    have h := congrArg (Measure.map c) (inv n)
    rw [Measure.map_map mc (cg.measurable.comp (measurable_W n)),Measure.map_map mc (measurable_W n)] at h
    change (law d a ha).map (fun ω => g (endpoint _)) = (law d a ha).map (fun ω => endpoint _)
    simpa only [endpoint_polygon,hom,Function.comp_def,c] using h
  exact congrArg (fun μ : ProbabilityMeasure (Fin d → ℝ) => (μ : Measure (Fin d → ℝ)))
    (tendsto_nhds_unique (left.congr finite) right)

omit [NeZero d] in
private theorem invariant_integral (Λ : ProbabilityMeasure (JumpPath d))
    (g : (Fin d → ℝ) → (Fin d → ℝ)) (mg : Measurable g)
    (inv : (Λ : Measure _).map (g ∘ endpoint) = (Λ : Measure _).map endpoint)
    (f : (Fin d → ℝ) → ℝ) (mf : Measurable f) :
    (∫ p,f (g (endpoint p)) ∂(Λ : Measure _)) = ∫ p,f (endpoint p) ∂(Λ : Measure _) := by
  have h := congrArg (fun μ => ∫ x,f x ∂μ) inv
  change (∫ x,f x ∂(Λ : Measure _).map (g ∘ endpoint)) = ∫ x,f x ∂(Λ : Measure _).map endpoint at h
  rw [integral_map (mg.comp continuous_endpoint.measurable).aemeasurable mf.aestronglyMeasurable,
    integral_map continuous_endpoint.measurable.aemeasurable mf.aestronglyMeasurable] at h
  exact h

/-- Each time-one mixed second moment is zero off the diagonal, and each
diagonal entry agrees with the chosen coordinate. Means vanish by reflection. -/
theorem jump_limit_scalar_moments (a : ℝ≥0∞) (ha : a≤1) (Λ : ProbabilityMeasure (JumpPath d))
    (weak : Tendsto (jumpPolygonLaw a ha) atTop (𝓝 Λ)) (l i j : Fin d) :
    (∫ p,endpoint p i ∂(Λ : Measure _))=0 ∧
    (∫ p,endpoint p i*endpoint p j ∂(Λ : Measure _)) =
      if i=j then ∫ p,(endpoint p l)^2 ∂(Λ : Measure _) else 0 := by
  have cf : Continuous (flipCoord i) := continuous_pi fun j => by
    by_cases h : j=i
    · subst h; simpa [flipCoord] using (continuous_apply (π := fun _ : Fin d => ℝ) j).neg
    · simpa [flipCoord,h] using continuous_apply (π := fun _ : Fin d => ℝ) j
  have hf := endpoint_invariance a ha Λ weak (flipCoord i) cf (fun c x => by
    funext k; by_cases h : k=i
    · subst k; simp [flipCoord]
    · simp [flipCoord,h]) (fun n => (fresh_tickLaw_symm a ha).refl n i)
  constructor
  · have h := invariant_integral Λ _ cf.measurable hf (fun x => x i) (measurable_pi_apply i)
    simp [flipCoord,integral_neg] at h; linarith
  · by_cases hij : i=j
    · subst j
      let s := Equiv.swap i l
      have cp : Continuous (permCoord s) := continuous_pi fun k => continuous_apply _
      have hp := endpoint_invariance a ha Λ weak _ cp (fun _ _ => rfl) (fun n => (fresh_tickLaw_symm a ha).perm n s)
      have h := invariant_integral Λ _ cp.measurable hp (fun x => (x i)^2) ((measurable_pi_apply i).pow_const 2)
      simpa [permCoord,s,sq] using h.symm
    · have h := invariant_integral Λ _ cf.measurable hf (fun x => x i*x j) ((measurable_pi_apply i).mul (measurable_pi_apply j))
      simp [flipCoord,Ne.symm hij,integral_neg] at h
      rw [if_neg hij]; linarith

/-- The limiting time-one second-moment matrix and the finite-time variance
rate share the same scalar. For a centered Brownian limit the matrix on
the left is its covariance matrix. -/
theorem jump_path_covariance_and_rate (l : Fin d) (K H : ℝ) (hK : 0≤K) (hH : 0≤H) :
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0≤D ∧
      ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a → DirectJumpTail a ha l K H →
      ∀ (Λ : ProbabilityMeasure (JumpPath d)), Tendsto (jumpPolygonLaw a ha) atTop (𝓝 Λ) →
      ∀ v : ℝ≥0, (Λ : Measure _).map (fun p => endpoint p l) = gaussianReal 0 v →
        (∀ i j : Fin d, (∫ p,endpoint p i*endpoint p j ∂(Λ : Measure _)) =
          ((v:ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ∧
        0.9/(d:ℝ)≤(v:ℝ) ∧ (v:ℝ)≤1.1/d ∧ (a=1 → (v:ℝ)=1/d) ∧
        ∀ (n : ℕ) (k : Fin d), 1≤n → |variance d a ha n k-n*(v:ℝ)|≤D*(n:ℝ)^(0.56:ℝ) := by
  obtain ⟨a₀,D,h0,h1,D0,win⟩ := gaussian_path_variance_rate l K H hK hH
  refine ⟨a₀,D,h0,h1,D0,?_⟩
  intro a ha low tail Λ weak v hg
  refine ⟨?_,win a ha low tail Λ weak v hg⟩
  intro i j
  rw [(jump_limit_scalar_moments a ha Λ weak l i j).2, (gaussianMoments _ _ hg).2]
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

#print axioms jump_limit_scalar_moments
#print axioms jump_path_covariance_and_rate
end ORRW.FreshLatticeSymmetry.NN
