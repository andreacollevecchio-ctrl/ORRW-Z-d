import NearestPositiveClock

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Classical Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.BrownianCovarianceContinuity
open ORRW.Theorem11.Coupling ORRW.Theorem11.Coupling.Levy ORRW.BrownianPathLaw
variable {d : ℕ}
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩
local instance (H : ℝ) : MeasurableSpace C(Interval H, Eu d) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Eu d) := ⟨rfl⟩

private def liftCoords : C(Fin d → ℝ, Eu d) := ⟨(WithLp.equiv 2 _).symm,PiLp.continuous_equiv_symm 2 _⟩

/-- Time-scaling of the standard Lévy noise along every finite monotone
grid, with repeated times permitted. -/
private theorem scaled_increments (N : ℕ) (t : ℕ → ℝ) (mono : Monotone t) (t0 : 0≤t 0)
    (s : ℝ) (hs : 0≤s) :
    let inc := fun (v : ℕ → ℝ) (ω : Om d) (i : Fin N) (k : Fin d) =>
      bm (row ω k) (v (i.val+1))-bm (row ω k) (v i.val)
    (Pm d).map (inc (fun j => s*t j)) = (Pm d).map (scl (fun _ : Fin N => Real.sqrt s) ∘ inc t) := by
  intro inc
  let x := fun i : Fin N => Real.toNNReal (t (i.val+1) - t i.val)
  let y := fun i : Fin N => Real.toNNReal (s*t (i.val+1) - s*t i.val)
  have incM : Measurable (inc t) := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k =>
    (measurable_bm_row k _).sub (measurable_bm_row k _)
  have old := partition_law (K := d) id Function.injective_id N t mono t0
  have new := partition_law (K := d) id Function.injective_id N (fun j => s*t j)
    (fun _ _ h => mul_le_mul_of_nonneg_left (mono h) hs) (mul_nonneg hs t0)
  change (Pm d).map (inc t) = Measure.pi (fun i : Fin N => Measure.pi (fun _ : Fin d => gaussianReal 0 (x i))) at old
  change (Pm d).map (inc (fun j => s*t j)) = Measure.pi (fun i : Fin N => Measure.pi (fun _ : Fin d => gaussianReal 0 (y i))) at new
  rw [new,← Measure.map_map (measurable_scl _) incM,old,pipi_scale x,pipi_scale y,
    Measure.map_map (measurable_scl _) (measurable_scl _)]
  congr 1
  funext z i k
  have dh := sub_nonneg.mpr (mono (Nat.le_succ i.val))
  simp only [Function.comp_apply,scl,x,y,← mul_sub,Real.coe_toNNReal _ dh,
    Real.coe_toNNReal _ (mul_nonneg hs dh),Real.sqrt_mul hs,mul_assoc]

private def gather {N : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin N → Fin d → ℝ) (k : Fin (N+1)) : Eu d :=
  (WithLp.equiv 2 _).symm (fun i => ∑ l, A i l * ∑ j ∈ Finset.range k.val,
    if h : j<N then z ⟨j,h⟩ l else 0)

private theorem gatherM {N : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Measurable (@gather d N A) := by
  refine measurable_pi_lambda _ fun k => liftCoords.continuous.measurable.comp ?_
  apply measurable_pi_lambda
  intro i
  change Measurable (fun z : Fin N → Fin d → ℝ => ∑ l, A i l * ∑ j ∈ Finset.range k.val,
    if h : j<N then z ⟨j,h⟩ l else 0)
  refine Finset.measurable_sum Finset.univ fun l _ => measurable_const.mul ?_
  apply Finset.measurable_sum
  intro j _
  split <;> first | exact (measurable_pi_apply _).comp (measurable_pi_apply _) | exact measurable_const

/-- Under a deterministic change of clock t ↦ t/θ the matrix multiplying
standard Brownian noise becomes sqrt(1/θ) A, as a law on the entire compact path. -/
theorem linearBrownianLaw_timeChange (T H θ : ℝ) (t0 : 0<T) (h0 : 0<H) (pos : 0<θ) (fit : T/θ≤H)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (linearBrownianLaw H h0 A).map (continuous_timeChange (E := Fin d → ℝ) T H θ pos t0.le fit).measurable.aemeasurable =
    linearBrownianLaw T t0 (Real.sqrt θ⁻¹ • A) := by
  let s := θ⁻¹
  let A' := Real.sqrt s • A
  let f := timeChange (E := Fin d → ℝ) T H θ pos t0.le fit
  let X := f ∘ linearBrownianPath H A
  let Y := linearBrownianPath T A'
  have mx : Measurable X := (continuous_timeChange T H θ pos t0.le fit).measurable.comp (measurable_linearBrownianPath H h0 A)
  have my : Measurable Y := measurable_linearBrownianPath T t0 A'
  let lift := fun p : C(Interval T, Fin d → ℝ) => liftCoords.comp p
  let back := fun p : C(Interval T, Eu d) =>
    (⟨WithLp.equiv 2 _,PiLp.continuous_equiv 2 _⟩ : C(Eu d, Fin d → ℝ)).comp p
  have ml : Measurable lift := (ContinuousMap.continuous_postcomp (X := Interval T) liftCoords).measurable
  have mb : Measurable back := (ContinuousMap.continuous_postcomp (X := Interval T) _).measurable
  have law : (Pm d).map (lift ∘ X) = (Pm d).map (lift ∘ Y) := by
    haveI := MeasureTheory.isProbabilityMeasure_map (ml.comp mx).aemeasurable (μ := Pm d)
    haveI := MeasureTheory.isProbabilityMeasure_map (ml.comp my).aemeasurable (μ := Pm d)
    apply ext_of_gridLaws t0
    intro n
    let N := 2^n
    let t := unifT T N
    let inc := fun (v : ℕ → ℝ) (ω : Om d) (i : Fin N) (k : Fin d) =>
      bm (row ω k) (v (i.val+1))-bm (row ω k) (v i.val)
    have mono := unifT_mono t0 N
    have tz : t 0=0 := unifT_zero N
    have inM (v : ℕ → ℝ) : Measurable (inc v) := measurable_pi_lambda _ fun i =>
      measurable_pi_lambda _ fun k => (measurable_bm_row k _).sub (measurable_bm_row k _)
    have sum (v : ℕ → ℝ) (v0 : v 0=0) (ω : Om d) (k : Fin (N+1)) (l : Fin d) :
        (∑ j ∈ Finset.range k.val, if h : j<N then inc v ω ⟨j,h⟩ l else 0) = bm (row ω l) (v k.val) := by
      have telesc := Finset.sum_range_sub (fun j => bm (row ω l) (v j)) k.val
      rw [v0,bm_zero,sub_zero] at telesc
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) telesc
      simp only [dif_pos (show j<N by have := Finset.mem_range.mp hj;omega),inc]
    have time (k : Fin (N+1)) : (clampT t0 (↑k.val*T/N) : ℝ)=t k.val := by
      have eq : ↑k.val*T/(N:ℝ)=t k.val := by simp [t,unifT,Nat.min_eq_left (Nat.le_of_lt_succ k.isLt)]
      rw [eq]
      exact coe_clampT t0 (tz ▸ mono (Nat.zero_le _)) (unifT_le t0 N k.val)
    have lhs : gridVec t0 N ∘ lift ∘ X = gather A ∘ inc (fun j => s*t j) := by
      funext ω k
      ext i
      change (∑ l, A i l * bm (row ω l) ((clampT t0 (↑k.val*T/N):ℝ)/θ))=_
      rw [time k]
      simp only [Function.comp_apply,gather,WithLp.equiv_symm_pi_apply]
      apply Finset.sum_congr rfl
      intro l _
      rw [sum (fun j => s*t j) (by change s*t 0=0; rw [tz,mul_zero])]
      congr 2
      exact div_eq_inv_mul _ _
    have rhs : gridVec t0 N ∘ lift ∘ Y = gather A ∘ scl (fun _ : Fin N => Real.sqrt s) ∘ inc t := by
      funext ω k
      ext i
      change (∑ l,A' i l * bm (row ω l) (clampT t0 (↑k.val*T/N):ℝ))=_
      simp only [Function.comp_apply,gather,WithLp.equiv_symm_pi_apply,time,A',Matrix.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [← sum t tz ω k l]
      simp only [scl]
      rw [show ∀ u : ℝ, Real.sqrt s*A i l*u=A i l*(Real.sqrt s*u) by intro u; ring,
        Finset.mul_sum]
      apply congrArg (fun z : ℝ => A i l*z)
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    rw [Measure.map_map (measurable_gridVec t0 _) (ml.comp mx),Measure.map_map (measurable_gridVec t0 _) (ml.comp my)]
    change (Pm d).map (gridVec t0 N ∘ lift ∘ X) = (Pm d).map (gridVec t0 N ∘ lift ∘ Y)
    rw [lhs,rhs,← Measure.map_map (μ := Pm d) (gatherM (N := N) A) (inM (fun j => s*t j)),
      ← Measure.map_map (μ := Pm d) (gatherM (N := N) A) ((measurable_scl (fun _ : Fin N => Real.sqrt s)).comp (inM t))]
    exact congrArg (fun μ : Measure (Fin N → Fin d → ℝ) => μ.map (gather A)) (scaled_increments (d := d) N t mono (by rw [tz]) s (inv_nonneg.mpr pos.le))
  apply Subtype.ext
  change ((Pm d).map (linearBrownianPath H A)).map f = (Pm d).map Y
  rw [Measure.map_map (continuous_timeChange T H θ pos t0.le fit).measurable (measurable_linearBrownianPath H h0 A)]
  have eq := congrArg (fun μ : Measure C(Interval T, Eu d) => μ.map back) law
  dsimp only at eq
  rwa [Measure.map_map mb (ml.comp mx),Measure.map_map mb (ml.comp my)] at eq

#print axioms linearBrownianLaw_timeChange
end ORRW.FreshLatticeSymmetry.NN
