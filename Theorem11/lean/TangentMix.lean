import TangentHit
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace Tangent
variable {Ω H : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem mix_integrals (E : Set Ω) (pos : μ E ≠ 0) (hist : Ω → H)
    (sub : ∀ v ∈ E, hist ⁻¹' {hist v} ⊆ E)
    (a b : Ω → ℝ)
    (each : ∀ v ∈ E, let F := hist ⁻¹' {hist v}
      μ F ≠ 0 → (∫ w, a w ∂cond μ F) ≤ ∫ w, b w ∂cond μ F) :
    (∫ w, a w ∂cond μ E) ≤ ∫ w, b w ∂cond μ E := by
  let ν := cond μ E
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure pos
  have key (u : Ω) : let F := hist ⁻¹' {hist u}
      ν F ≠ 0 → (∫ w, a w - b w ∂cond ν F) ≤ 0 := by
    intro F hF
    have mE := (Set.to_countable E).measurableSet
    have hp := inter_pos_of_cond_ne_zero mE hF
    obtain ⟨v,hv,h⟩ := (show (E ∩ F).Nonempty by
      by_contra! e
      simp [e] at hp)
    have eq : hist ⁻¹' {hist v} = F := by rw [show hist v = hist u from h]
    have inc : F ⊆ E := eq ▸ sub v hv
    rw [Set.inter_eq_right.mpr inc] at hp
    have e := each v hv
    rw [eq] at e
    haveI : IsProbabilityMeasure (cond μ F) := cond_isProbabilityMeasure hp.ne'
    unfold ν
    rw [cond_cond_eq_cond_inter mE (Set.to_countable F).measurableSet,
      Set.inter_eq_right.mpr inc,integral_sub Integrable.of_finite Integrable.of_finite]
    exact sub_nonpos.mpr (e hp.ne')
  have h := history_mul_le ν hist (fun _ => 1) (fun w => a w - b w) 0
    (fun _ => zero_le_one) (fun _ _ _ => rfl) key
  simpa only [one_mul,zero_mul,integral_sub (Integrable.of_finite (μ:=ν) (f:=a))
    (Integrable.of_finite (μ:=ν) (f:=b)),sub_nonpos,ν] using h

theorem indicator_mean (ν : Measure Ω) (S : Set Ω) (x : ℝ) :
    (∫ w, S.indicator (fun _ => x) w ∂ν) = ν.real S * x := by
  rw [integral_indicator (Set.to_countable S).measurableSet,setIntegral_const,smul_eq_mul]

theorem event_on_atom {F S : Set Ω} (pos : μ F ≠ 0) (h : F ⊆ S) (x : ℝ) :
    (∫ w, S.indicator (fun _ => x) w ∂cond μ F) = x := by
  haveI : IsProbabilityMeasure (cond μ F) := cond_isProbabilityMeasure pos
  have eq : ∀ᵐ w ∂cond μ F, S.indicator (fun _ => x) w = x := by
    filter_upwards [ae_cond_mem (μ:=μ) (Set.to_countable F).measurableSet] with w hw
    simp [h hw]
  rw [integral_congr_ae eq,integral_const,show (cond μ F).real Set.univ = 1 by simp [Measure.real],one_smul]

omit [IsProbabilityMeasure μ] in
theorem event_off_atom [IsFiniteMeasure μ] {F S : Set Ω} (h : ∀ w ∈ F, w ∉ S) (x : ℝ) :
    (∫ w, S.indicator (fun _ => x) w ∂cond μ F) = 0 := by
  have hz : ∀ᵐ w ∂cond μ F, S.indicator (fun _ => x) w = (0:ℝ) := by
    filter_upwards [ae_cond_mem (μ:=μ) (Set.to_countable F).measurableSet] with w hw
    simp [h w hw]
  exact (integral_congr_ae hz).trans (integral_zero _ _)
end Tangent
end ORRW.Theorem11.Coupling.OuterEntrance

