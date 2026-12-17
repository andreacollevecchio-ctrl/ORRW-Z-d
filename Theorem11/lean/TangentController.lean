import TangentListTrials
import TangentRestart
import WeightedControllerInduction
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation

namespace Family
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (f : Family d)

def LocalSupply (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (R : ℕ)
    (A₀ : ℝ) (b : f.WeightConstants) : Prop :=
  ∀ n : ℕ, ∀ point : Cell d → Fin n → Cell d,
    (∀ a : Option f.g.Tag, ∀ x z : Cell d, dist z x = 16*(f.scale R a:ℝ) →
        ∃ j, dist (point x j) z ≤ (1/(f.scale R a:ℝ)^2)/2 ∧
          dist (point x j) x = 16*(f.scale R a:ℝ)) →
    ∀ m, 100*R^2 < m → ∀ (i : I) (x : Cell d) (M : ℕ), m+1 ≤ M →
    let N := M+R^2
    let μ := iid ν (N+1+(hScale (R:ℝ)+1))
    ∀ P : CoverPolicy T i R N x (f.tests R x), ∀ U : Finset (Cell d),
    f.Enumerates R x U →
    ∃ supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop,
      (∀ a w, f.validTag P a w → (f.test P U a).hit (fun j : U => j.val) w →
        let D := f.test P U a
        let flags := D.finalFlags (fun j : U => j.val) w
        Nonempty (Flux flags D.ell (b.escape a) D.threshold (supports a flags))) ∧
      ∀ l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2),
        f.listReady P point l b supports →
        ∀ tm : f.Timing P point l A₀ b, f.LocalEstimates P point l A₀ b tm μ

theorem weightedInputs_of_local (hd : 1 ≤ d) (A₀ : ℝ) (b : f.WeightConstants)
    (ha : 0 ≤ A₀) (hb : A₀+5 ≤ b.H) :
    ∀ᶠ R : ℕ in atTop, ∀ (T : Table (Cell d) I L) (ν : Measure (Rows I L))
      [IsProbabilityMeasure ν], f.LocalSupply T ν R A₀ b →
      f.WeightedInputs T ν R f.g.holes (2*f.g.holes+2) (2*129^d) := by
  filter_upwards [f.trialInputs_of_weighted_estimates (I:=I) (L:=L) hd b,
    f.weight_scales hd b.cv] with R pack scales
  intro T ν law supply m big i x M hm N μ P U enum
  obtain ⟨n,point,grid,useGrid⟩ := pack
  obtain ⟨supports,flux,each⟩ := supply n point grid m big i x M hm P U enum
  apply useGrid T i N x P U enum μ supports flux
  intro l ready
  have tm := f.timing P point l A₀ b (scales.2.2 l.1).1 ha hb
  exact f.actualListTrials P point l A₀ b tm μ (supports:=supports) ready (each l ready tm)
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

