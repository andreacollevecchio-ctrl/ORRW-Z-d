import BrownianIntegerReversal
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {Ξ : Type*} [MeasurableSpace Ξ] {n : ℕ}
local notation "Grid" => Fin (n+1) → Cell d

theorem translated_grid_measurable (g : Ξ → Grid) (mg : Measurable g)
    {Γ : Set (Grid)} (mΓ : MeasurableSet Γ) :
    MeasurableSet {p : Cell d × Ξ | (fun j => p.1 + g p.2 j) ∈ Γ} := by
  have hm : Measurable (fun p : Cell d × Ξ => fun j => p.1 + g p.2 j) :=
    measurable_pi_lambda _ fun j => measurable_fst.add ((measurable_pi_apply j).comp (mg.comp measurable_snd))
  exact hm mΓ

/-- Exchange the Lebesgue starting point and the random grid, allowing infinite mass. -/
theorem translated_grid_swap (μ : Measure Ξ) [SFinite μ] (g : Ξ → Grid) (mg : Measurable g)
    {Γ : Set (Grid)} (mΓ : MeasurableSet Γ) :
    (∫⁻ x : Cell d, μ {z | (fun j => x + g z j) ∈ Γ} ∂volume) =
      ∫⁻ z, volume {x : Cell d | (fun j => x + g z j) ∈ Γ} ∂μ := by
  have m := translated_grid_measurable g mg mΓ
  exact (Measure.prod_apply (μ := volume) (ν := μ) m).symm.trans (Measure.prod_apply_symm m)

/-- Integrated deterministic-time reversal, for any measurable integer path event.
The initial volume is Lebesgue measure, with no normalization or truncation. -/
theorem reversal_duality (B : OccupationBrownian d Ξ) (n : ℕ)
    {Γ : Set (Fin (n+1) → Cell d)} (mΓ : MeasurableSet Γ) :
    (∫⁻ x : Cell d, B.law {z | (fun j => x + B.path (j.val:ℝ) z) ∈ Γ} ∂volume) =
      ∫⁻ y : Cell d, B.law {z | (fun j => y + B.path ((n - j.val : ℕ):ℝ) z) ∈ Γ} ∂volume := by
  haveI := B.probability
  let F := fun z (j : Fin (n+1)) => B.path (j.val:ℝ) z
  let V := fun z (j : Fin (n+1)) => B.path ((n - j.val : ℕ):ℝ) z
  let W := fun z (j : Fin (n+1)) => V z j - B.path n z
  have mf : Measurable F := measurable_pi_lambda _ fun _ => B.measurablePath _
  have mv : Measurable V := measurable_pi_lambda _ fun _ => B.measurablePath _
  have mw : Measurable W := measurable_pi_lambda _ fun _ =>
    (B.measurablePath _).sub (B.measurablePath _)
  have law : B.law.map W = B.law.map F := reversal_law B n
  have e (x : Cell d) : B.law {z | (fun j => x + F z j) ∈ Γ} =
      B.law {z | (fun j => x + W z j) ∈ Γ} := by
    let H := {v : Fin (n+1) → Cell d | (fun j => x + v j) ∈ Γ}
    have mh : MeasurableSet H :=
      (show Measurable (fun v : Fin (n+1) → Cell d => fun j => x + v j) from
        measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j)) mΓ
    exact (Measure.map_apply mf mh).symm.trans ((congrArg (fun ν => ν H) law.symm).trans
      (Measure.map_apply mw mh))
  change (∫⁻ x : Cell d, B.law {z | (fun j => x + F z j) ∈ Γ} ∂volume) =
       ∫⁻ x : Cell d, B.law {z | (fun j => x + V z j) ∈ Γ} ∂volume
  simp only [e]
  rw [translated_grid_swap _ W mw mΓ, translated_grid_swap _ V mv mΓ]
  refine lintegral_congr fun z => ?_
  let H := {x : Cell d | (fun j => x + V z j) ∈ Γ}
  have mh : MeasurableSet H :=
    (show Measurable (fun x : Cell d => fun j => x + V z j) from
      measurable_pi_lambda _ fun _ => measurable_id.add measurable_const) mΓ
  have eq : {x : Cell d | (fun j => x + W z j) ∈ Γ} =
      (fun x => x + -B.path n z) ⁻¹' H := by
    ext x
    have h : (fun j => x + W z j) = fun j => x + -B.path n z + V z j := by
      funext j
      unfold W
      abel
    simp only [Set.mem_setOf_eq,h,Set.mem_preimage,H]
  rw [eq]
  exact (measurePreserving_add_right volume (-B.path n z)).measure_preimage mh.nullMeasurableSet
end ORRW.Theorem11.Coupling
