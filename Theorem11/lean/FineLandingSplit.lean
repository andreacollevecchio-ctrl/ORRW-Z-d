import FineLandingReports
import FineLandingPrice
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric

def landed (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    (l a : ℕ) (H J : ℝ) : Set Ξ :=
  ⋃ j ∈ Finset.range ((a*l)^2), report B y F l a H J (j+1)

/-- The first hit can occur at the last permitted tick. The lower bound
on the starting distance excludes a hit at zero. -/
theorem landing_split (B : OccupationBrownian d Ξ) (y : Cell d) (F : Finset U)
    {l : ℕ} (lp : 1 ≤ l) (a : ℕ) {H : ℝ} (far : 16 < H) (J : ℝ) :
    approach B y F l a H J ⊆ landed B y F l a H J ∪
      ⋃ j ∈ Finset.range ((a*l)^2), rejected B y F l j := by
  rintro b ⟨start,n,hn,hit,stay⟩
  have ex : ∃ i : ℕ, y+B.path i b ∈ flagNeighbourhood F (16*l) := ⟨n,hit⟩
  have first : b ∈ firstIn B y (flagNeighbourhood F (16*l)) (Nat.find ex) :=
    ⟨fun i hi => Nat.find_min ex hi,Nat.find_spec ex⟩
  have early := Nat.find_min' ex hit
  have nz : Nat.find ex ≠ 0 := by
    intro e
    obtain ⟨u,hu,near⟩ := first.2
    rw [e,Nat.cast_zero,B.zero,add_zero] at near
    exact not_le_of_gt (mul_lt_mul_of_pos_right far (show (0:ℝ) < l by positivity))
      ((start u hu).trans near)
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero nz
  rw [eq] at first early
  have hj : j ∈ Finset.range ((a*l)^2) := Finset.mem_range.mpr (by omega)
  by_cases short : b ∈ Gk B 1 ((l:ℝ)/4) j
  · left
    refine Set.mem_iUnion₂.mpr ⟨j,hj,(report_iff ..).mpr
      ⟨start,first,fun _ h => stay _ (h.trans early),?_⟩⟩
    rw [Nat.add_sub_cancel,dist_add_left,dist_eq_norm]
    exact short 1 le_rfl
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,short,first.2⟩)

theorem landing_loss (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    {F : Finset U} {m l : ℕ} (lp : 1 ≤ l) (cover : FineCoverAt F m l)
    (a : ℕ) {H : ℝ} (far : 16 < H) (J : ℝ) :
    (∫⁻ y, B.law (approach B y F l a H J) ∂volume) ≤
      (∫⁻ y, B.law (landed B y F l a H J) ∂volume) +
        ENNReal.ofReal ((((a*l)^2:ℕ):ℝ)*unitCost d m l) := by
  refine le_trans ?_ (add_le_add le_rfl (rejected_sum B hd lp cover ((a*l)^2)))
  rw [← lintegral_add_right _ (Finset.measurable_sum _ (fun j _ => measurable_rejected_mass B F l j))]
  exact lintegral_mono fun y => (measure_mono (landing_split B y F lp a far J)).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
end FineBridge
end ORRW.Theorem11.Coupling
