import NearestPeriodicLimitCovariance
import BrownianRealization
import BrownianPathLawIdentification

/-! A concrete Brownian path law on the same compact-path space as the
genuine-jump polygons. Its coordinates come from the checked Lévy construction. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Classical Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.Theorem11.Coupling ORRW.Theorem11.Coupling.Levy
open ORRW.BrownianPathLaw
variable {d : ℕ}
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩
local instance (H : ℝ) : MeasurableSpace C(Interval H, Eu d) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Eu d) := ⟨rfl⟩

/-- The continuous coordinate path of A times the standard Lévy process. -/
noncomputable def linearBrownianPath (H : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (ω : Om d) :
    C(Interval H, Fin d → ℝ) where
  toFun t i := ∑ k, A i k * bm (row ω k) t
  continuous_toFun := continuous_pi (fun i => continuous_finset_sum _ (fun k _ =>
    (continuous_const (y := A i k)).mul ((bm_cont (row ω k)).comp continuous_subtype_val)))

theorem measurable_linearBrownianPath (H : ℝ) (hH : 0<H) (A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (linearBrownianPath H A) := by
  let toEu : C(Fin d → ℝ, Eu d) := ⟨(WithLp.equiv 2 _).symm,PiLp.continuous_equiv_symm 2 _⟩
  let fromEu : C(Eu d, Fin d → ℝ) := ⟨WithLp.equiv 2 _,PiLp.continuous_equiv 2 _⟩
  let F := fun ω => toEu.comp (linearBrownianPath H A ω)
  have coord (t : Interval H) : Measurable (fun ω : Om d => (linearBrownianPath H A ω) t) := by
    apply measurable_pi_lambda
    intro i
    change Measurable (fun ω : Om d => ∑ k, A i k * bm (row ω k) t)
    exact Finset.measurable_sum Finset.univ (fun k _ => (measurable_const (a := A i k)).mul (measurable_bm_row k t))
  have eval (t : Interval H) : Measurable (fun ω => F ω t) := toEu.continuous.measurable.comp (coord t)
  have grids (N : ℕ) : Measurable (gridVec hH N ∘ F) := measurable_pi_lambda _ (fun _ => eval _)
  have generated : @Measurable _ _ _ (MeasurableSpace.generateFrom (Cyl (d := d) hH)) F := by
    apply measurable_generateFrom
    rintro _ ⟨n,B,hB,rfl⟩
    exact grids _ hB
  have mF : Measurable F := Eq.mp (congrArg (fun m => @Measurable _ _ _ m F) (borel_eq_Cyl (d := d) hH).symm) generated
  exact (ContinuousMap.continuous_postcomp (X := Interval H) fromEu).measurable.comp mF

noncomputable def linearBrownianLaw (H : ℝ) (hH : 0<H) (A : Matrix (Fin d) (Fin d) ℝ) :
    ProbabilityMeasure C(Interval H, Fin d → ℝ) :=
  lawOf (Pm d) (measurable_linearBrownianPath H hH A)

private theorem normal_cross (u v : Fin d → ℝ) :
    (∫ z, (∑ k, u k * z k)*(∑ k, v k * z k) ∂standardNormals (Fin d)) = ∑ k,u k*v k := by
  let F := fun (w z : Fin d → ℝ) => ∑ k,w k*z k
  have second (w : Fin d → ℝ) : (∫ z,(F w z)^2 ∂standardNormals (Fin d))=∑ k,(w k)^2 :=
    (gaussianMoments _ _ (gaussianLinearForm w)).2
  have integ (w : Fin d → ℝ) : Integrable (fun z => (F w z)^2) (standardNormals (Fin d)) := by
    simpa only [sq_abs] using (gaussianAbsMoment _ _ (gaussianLinearForm w) 2).1
  have prodEq : (fun z => F u z * F v z) =
      fun z => ((F (u+v) z)^2 - (F u z)^2 - (F v z)^2)/2 := by
    funext z
    have add : F (u+v) z=F u z+F v z := by simp [F,add_mul,Finset.sum_add_distrib]
    rw [add]; ring
  change (∫ z,F u z*F v z ∂standardNormals (Fin d))=_
  have intDiff : Integrable (fun z => (F (u+v) z)^2-(F u z)^2) (standardNormals (Fin d)) := (integ _).sub (integ _)
  rw [prodEq,integral_div,integral_sub intDiff (integ v),integral_sub (integ (u+v)) (integ u),
    second,second,second]
  simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [mul_assoc,←Finset.mul_sum]
  ring

/-- The actual covariance of the Lévy construction at time t is t A Aᵀ. -/
theorem linearBrownianLaw_covariance_at (H : ℝ) (hH : 0<H) (t : Interval H)
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (∫ p : C(Interval H, Fin d → ℝ),p t i * p t j ∂(linearBrownianLaw H hH A : Measure _)) =
      (t:ℝ) * (A*Aᵀ) i j := by
  let g := fun z : Fin d → ℝ => (∑ k,A i k*z k)*(∑ k,A j k*z k)
  have mg : Measurable g := (Finset.measurable_sum _ (fun k _ => measurable_const.mul (measurable_pi_apply k))).mul
    (Finset.measurable_sum _ (fun k _ => measurable_const.mul (measurable_pi_apply k)))
  let X := fun ω : Om d => fun k => bm (row ω k) t
  have mX : Measurable X := measurable_pi_lambda _ (fun k => measurable_bm_row k _)
  let test := fun p : C(Interval H, Fin d → ℝ) => p t i * p t j
  have mt : Measurable test := ((measurable_pi_apply i).comp (continuous_eval_const t).measurable).mul
    ((measurable_pi_apply j).comp (continuous_eval_const t).measurable)
  change (∫ p,test p ∂(Pm d).map (linearBrownianPath H A))=_
  rw [integral_map (measurable_linearBrownianPath H hH A).aemeasurable mt.aestronglyMeasurable]
  let c := Real.sqrt (t:ℝ)
  have lawX : (Pm d).map X = (standardNormals (Fin d)).map (fun z => c • z) := by
    simpa only [id_eq,bm_zero,sub_zero,abs_of_nonneg t.2.1,c,X] using
      (law_two_time (K := d) (J := Fin d) id Function.injective_id (s := 0) (t := t) le_rfl t.2.1)
  have scale (z : Fin d → ℝ) : g (c • z)=c^2*g z := by
    have rowScale (l : Fin d) : (∑ k,A l k*(c*z k))=c*∑ k,A l k*z k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp only [g,Pi.smul_apply,smul_eq_mul,rowScale]; ring
  change (∫ ω,g (X ω) ∂Pm d)=_
  have mscale : Measurable (fun z : Fin d → ℝ => c • z) := measurable_const.smul measurable_id
  rw [←integral_map mX.aemeasurable mg.aestronglyMeasurable,lawX,
    integral_map mscale.aemeasurable mg.aestronglyMeasurable]
  simp_rw [scale]
  rw [integral_const_mul,show c^2=(t:ℝ) from Real.sq_sqrt t.2.1]
  exact congrArg (fun x : ℝ => (t:ℝ)*x) (normal_cross (A i) (A j))

theorem linearBrownianLaw_endpoint (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (∫ p, endpoint p i * endpoint p j ∂(linearBrownianLaw 1 zero_lt_one A : Measure _)) =
      (A*Aᵀ) i j := by
  simpa only [endpoint,timeOne,one_mul] using linearBrownianLaw_covariance_at 1 zero_lt_one timeOne A i j

#print axioms linearBrownianLaw_covariance_at
#print axioms measurable_linearBrownianPath
#print axioms linearBrownianLaw_endpoint
end ORRW.FreshLatticeSymmetry.NN
