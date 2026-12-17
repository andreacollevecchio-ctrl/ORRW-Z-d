import TangentCertificate
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation

namespace Tangent
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem mean_map {π : Measure Ω} {ν : Measure Ξ} {f : Ω → Ξ}
    (h : MeasurePreserving f π ν) (g : Ξ → ℝ) (ig : Integrable g ν) :
    (∫ p, g (f p) ∂π) = ∫ w, g w ∂ν := by
  have m := ig.aestronglyMeasurable
  rw [← h.map_eq] at m ⊢
  exact (integral_map h.measurable.aemeasurable m).symm

theorem coupling_cost {π : Measure (Ω × Ξ)} [IsProbabilityMeasure π]
    {ν : Measure Ω} {P : Measure Ξ}
    (walk : MeasurePreserving Prod.fst π ν) (bm : MeasurePreserving Prod.snd π P)
    (A : Set Ω) (support : ∀ᵐ u ∂ν, u ∈ A)
    (F : Set (Ω × Ξ)) (mf : MeasurableSet F)
    (D : Ω → ℝ) (V : Ξ → ℝ) (id' : Integrable D ν) (iv : Integrable V P)
    (nonneg : ∀ w, 0 ≤ V w) (cap : ℝ) (bd : ∀ u ∈ A, D u ≤ cap)
    (ok : ∀ p ∉ F, p.1 ∈ A → D p.1 ≤ V p.2) :
    (∫ u, D u ∂ν) ≤ (∫ w, V w ∂P) + π.real F * cap := by
  have iz : Integrable (fun p : Ω × Ξ => D p.1) π :=
    (walk.integrable_comp id'.aestronglyMeasurable).mpr id'
  have iy : Integrable (fun p : Ω × Ξ => V p.2) π :=
    (bm.integrable_comp iv.aestronglyMeasurable).mpr iv
  have ic := (integrable_const (μ:=π) cap).indicator mf
  rw [← mean_map walk D id',← mean_map bm V iv,← smul_eq_mul,
    ← integral_indicator_const cap mf,← integral_add iy ic]
  apply integral_mono_ae iz (iy.add ic)
  filter_upwards [walk.quasiMeasurePreserving.ae support] with p h
  rw [Pi.add_apply]
  by_cases hp : p ∈ F
  · rw [indicator_of_mem hp]
    exact (bd _ h).trans (le_add_of_nonneg_left (nonneg _))
  · rw [indicator_of_not_mem hp,add_zero]
    exact ok _ hp h
end Tangent
end ORRW.Theorem11.Coupling.OuterEntrance
