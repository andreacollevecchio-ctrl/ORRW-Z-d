import BrownianSmallBall
import BrownianTubeProbability
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace Real

namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation

theorem block_upper {Ξ X Y : Type*} [MeasurableSpace Ξ] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Z : Ξ → X) (W : Ξ → Y) (hZ : Measurable Z)
    (hW : Measurable W) (hind : IndepFun Z W μ) (G : Set X) (H : Set (X × Y))
    (hG : MeasurableSet G) (hH : MeasurableSet H) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ x ∈ G, μ.real {b | (x, W b) ∈ H} ≤ c) :
    μ.real {b | Z b ∈ G ∧ (Z b, W b) ∈ H} ≤ c * μ.real (Z ⁻¹' G) := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hind
  have hZW : Measurable (fun b => (Z b, W b)) := hZ.prodMk hW
  have hHG : MeasurableSet (H ∩ G ×ˢ (Set.univ : Set Y)) := hH.inter (hG.prod MeasurableSet.univ)
  have hS : {b | Z b ∈ G ∧ (Z b, W b) ∈ H} = (fun b => (Z b, W b)) ⁻¹' (H ∩ G ×ˢ Set.univ) := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      and_true]
    exact and_comm
  have h1 : μ {b | Z b ∈ G ∧ (Z b, W b) ∈ H} =
      ∫⁻ x, (μ.map W) (Prod.mk x ⁻¹' (H ∩ G ×ˢ Set.univ)) ∂(μ.map Z) := by
    rw [hS, ← Measure.map_apply hZW hHG, hmap, Measure.prod_apply hHG]
  have h2 : ∀ x, G.indicator (fun _ => ENNReal.ofReal c) x ≥
      (μ.map W) (Prod.mk x ⁻¹' (H ∩ G ×ˢ Set.univ)) := by
    intro x
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      have hsl : Prod.mk x ⁻¹' (H ∩ G ×ˢ (Set.univ : Set Y)) = Prod.mk x ⁻¹' H := by
        ext y
        simp [hx]
      rw [hsl, Measure.map_apply hW (measurable_prodMk_left hH)]
      have hcx := hc x hx
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ := μ) (W ⁻¹' (Prod.mk x ⁻¹' H)))]
      exact ENNReal.ofReal_le_ofReal hcx
    · have he : Prod.mk x ⁻¹' (H ∩ G ×ˢ (Set.univ : Set Y)) = ∅ := by
        ext y
        simp [hx]
      rw [Set.indicator_of_not_mem hx, he, measure_empty]
  have h3 : μ {b | Z b ∈ G ∧ (Z b, W b) ∈ H} ≤ ENNReal.ofReal c * μ (Z ⁻¹' G) := by
    rw [h1, ← Measure.map_apply hZ hG, ← lintegral_indicator_const hG]
    exact lintegral_mono h2
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at h4
  simpa only [measureReal_def] using h4

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem bad_block_endpoint {k : ℕ} {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Z : Ξ → Fin (k+1) → V) (W : Ξ → Y)
    (v : Y → V) (hZ : Measurable Z) (hW : Measurable W) (hv : Measurable v)
    (hind : IndepFun Z W μ) (s ρ q : ℝ) (hq : 0 ≤ q)
    (hu : ∀ y : V, μ.real {b | ‖v (W b) - y‖ ≤ ρ} ≤ q) (x : V) :
    μ.real {b | (¬ ∀ i, ‖Z b i‖ ≤ s) ∧ ‖Z b (Fin.last k) + v (W b) - x‖ ≤ ρ} ≤
      q * μ.real {b | ∀ i, ‖Z b i‖ ≤ s}ᶜ := by
  let G := {z : Fin (k+1) → V | ∀ i, ‖z i‖ ≤ s}ᶜ
  let H := {p : (Fin (k+1) → V) × Y | ‖p.1 (Fin.last k) + v p.2 - x‖ ≤ ρ}
  have hg : MeasurableSet G := by
    unfold G
    rw [Set.setOf_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const).compl
  have hh : MeasurableSet H := measurableSet_le
    ((((measurable_pi_apply (Fin.last k)).comp measurable_fst).add
      (hv.comp measurable_snd)).sub measurable_const).norm measurable_const
  apply block_upper μ Z W hZ hW hind G H hg hh q hq
  intro z _
  simpa only [H, Set.mem_setOf_eq, sub_sub_eq_add_sub, add_comm] using hu (x - z (Fin.last k))

end ORRW.Theorem11.Coupling
