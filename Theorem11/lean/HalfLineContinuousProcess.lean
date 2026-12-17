import HalfLineWeakConvergence
import BrownianPathLawIdentification

/-! Turning a coordinatewise measurable continuous process into a measurable
random continuous path, by the checked compact dyadic-cylinder generators. -/
open Filter MeasureTheory Set
open scoped Classical ENNReal Topology Matrix
namespace ORRW.HalfLine
open ORRW.BrownianPathLaw

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local instance : MeasurableSpace (Path (Fin d → ℝ)) := borel _
local instance : BorelSpace (Path (Fin d → ℝ)) := ⟨rfl⟩
local instance (H : ℝ) : MeasurableSpace (CompactPath (Fin d → ℝ) H) := borel _
local instance (H : ℝ) : BorelSpace (CompactPath (Fin d → ℝ) H) := ⟨rfl⟩
local instance (H : ℝ) : MeasurableSpace (CompactPath (Eu d) H) := borel _
local instance (H : ℝ) : BorelSpace (CompactPath (Eu d) H) := ⟨rfl⟩

theorem measurable_restrict_of_eval (f : Ω → Path (Fin d → ℝ))
    (hev : ∀ t : Time, Measurable (fun ω => f ω t))
    (H : ℝ) (hH : 0 < H) : Measurable (restrict H ∘ f) := by
  let toEu : C(Fin d → ℝ, Eu d) := ⟨(WithLp.equiv 2 _).symm, PiLp.continuous_equiv_symm 2 _⟩
  let fromEu : C(Eu d, Fin d → ℝ) := ⟨WithLp.equiv 2 _, PiLp.continuous_equiv 2 _⟩
  let F := fun ω => toEu.comp (restrict H (f ω))
  have coord (t : CompactTime H) :
      Measurable (fun ω => (restrict H (f ω)) t) := hev (incl H t)
  have eval (t : CompactTime H) : Measurable (fun ω => F ω t) :=
    toEu.continuous.measurable.comp (coord t)
  have grids (N : ℕ) : Measurable (gridVec hH N ∘ F) :=
    measurable_pi_lambda _ (fun _ => eval _)
  have generated : @Measurable _ _ _ (MeasurableSpace.generateFrom (Cyl (d := d) hH)) F := by
    apply measurable_generateFrom
    rintro _ ⟨n,B,hB,rfl⟩
    exact grids _ hB
  have mF : Measurable F :=
    Eq.mp (congrArg (fun m => @Measurable _ _ _ m F) (borel_eq_Cyl (d := d) hH).symm) generated
  exact (ContinuousMap.continuous_postcomp (X := CompactTime H) fromEu).measurable.comp mF

theorem measurable_of_eval (f : Ω → Path (Fin d → ℝ))
    (hev : ∀ t : Time, Measurable (fun ω => f ω t)) : Measurable f := by
  apply measurable_of_restrictions
  intro H
  exact measurable_restrict_of_eval f hev _ (by positivity)

end ORRW.HalfLine
