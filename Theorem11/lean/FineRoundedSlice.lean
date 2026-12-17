import FineRoundedCover
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
namespace FineBridge
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Filter Metric
noncomputable def slice (B : OccupationBrownian d Ξ) (F : Finset U)
    (l a : ℕ) (H J : ℝ) (z : Cell d) (q : ℕ) : ℝ≥0∞ :=
  ∫⁻ y, B.law (finePiece B y F l a H J z q) ∂volume

theorem slice_finite (B : OccupationBrownian d Ξ) (F : Finset U)
    (l a : ℕ) (H J : ℝ) (z : Cell d) (q : ℕ) :
    slice B F l a H J z q ≠ ∞ := by
  have h : slice B F l a H J z q ≤ volume (closedBall z (2*l)) := by
    rw [← integrated_endpoint_volume B (q*l^2:ℕ) measurableSet_closedBall]
    exact lintegral_mono fun y => measure_mono fun b hb => mem_closedBall.mpr hb.1
  exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne h

theorem slice_measurable (B : OccupationBrownian d Ξ) (F : Finset U)
    (l a : ℕ) (H J : ℝ) (z : Cell d) (q : ℕ) :
    Measurable (fun y => B.law (finePiece B y F l a H J z q)) := by
  haveI := B.probability
  have mg : Measurable (fun b (j : Fin (q*l^2+1)) => B.path (j.val:ℝ) b) :=
    measurable_pi_lambda _ fun _ => B.measurablePath _
  exact measurable_measure_prodMk_left (ν:=B.law)
    (translated_grid_measurable _ mg (measurable_fineTangentGrid ..))

theorem best_slices (B : OccupationBrownian d Ξ) (F : Finset U)
    {l a : ℕ} (lp : 1 ≤ l) (ap : 1 ≤ a) (H J : ℝ) :
    ∃ (Z : Finset (Cell d)) (q : Cell d → ℕ),
      (∀ y ∈ Z, ∀ z ∈ Z, y ≠ z → (l:ℝ) ≤ dist y z) ∧
      (∀ z ∈ Z, infDist z ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16*l) ∧
      (∀ z, q z ∈ Finset.Icc 1 (a^2)) ∧
      (∫⁻ y, B.law (buffered B y F l a H J) ∂volume) ≤
        (↑(a^2:ℕ):ℝ≥0∞) * ∑ z ∈ Z, slice B F l a H J z (q z) := by
  obtain ⟨Z,sep,level,cover⟩ := rounded_cover B F lp ap H J
  let S := Finset.Icc 1 (a^2)
  have sn : S.Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,Nat.one_le_pow 2 a ap⟩⟩
  have sc : S.card = a^2 := by simp only [S,Nat.card_Icc,Nat.add_sub_cancel]
  let M := slice B F l a H J
  choose q hq best using fun z => Finset.exists_max_image S (M z) sn
  refine ⟨Z,q,sep,level,hq,?_⟩
  let g := fun p : Cell d × ℕ => fun y => B.law (finePiece B y F l a H J p.1 p.2)
  have low : (∫⁻ y, B.law (buffered B y F l a H J) ∂volume) ≤
      ∫⁻ y, ∑ i ∈ Z ×ˢ S, g i y ∂volume :=
    lintegral_mono fun y => (measure_mono (cover y)).trans (measure_biUnion_finset_le _ _)
  refine low.trans ?_
  rw [lintegral_finset_sum _ (fun i _ => slice_measurable B F l a H J i.1 i.2),
    Finset.sum_product,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  change ∑ j ∈ S, M z j ≤ _ * M z (q z)
  refine (Finset.sum_le_card_nsmul S (M z) _ (best z)).trans_eq ?_
  rw [sc,nsmul_eq_mul]
end FineBridge
end ORRW.Theorem11.Coupling
