import BrownianPrefixSurvival
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
/-- Round the initial part up, so the required stay is never shortened. -/
noncomputable def coarseHold (R : ℕ) : ℕ := ⌈(R:ℝ)^2/10⌉₊

theorem coarseHold_bounds (R : ℕ) :
    (R:ℝ)^2/10 ≤ coarseHold R ∧ coarseHold R ≤ R^2 ∧ coarseHold R + R^2/2 ≤ R^2 := by
  refine ⟨Nat.le_ceil _,?_,?_⟩
  · apply Nat.ceil_le.mpr
    rw [Nat.cast_pow]
    linarith [sq_nonneg (R:ℝ)]
  · apply (Nat.le_sub_iff_add_le (Nat.div_le_self (R^2) 2)).mp
    apply Nat.ceil_le.mpr
    have hi : R^2 ≤ 2*(R^2-R^2/2) := by omega
    have hr : (R:ℝ)^2 ≤ 2*((R^2-R^2/2:ℕ):ℝ) := by exact_mod_cast hi
    linarith [sq_nonneg (R:ℝ)]

variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- First avoid, then hit. The second segment is confined through a hit
and has no restrictions afterwards. Its first tick is shared with the prefix. -/
def coarseApproach (B : OccupationBrownian d Ξ) (y c : Cell d) (R l : ℕ)
    (F : Finset U) : Set Ξ :=
  (gridFrom B y 0 (coarseHold R) ⁻¹' coarsePrefix c R l F (coarseHold R)) ∩
  (gridFrom B y (coarseHold R) (R^2/2) ⁻¹'
    visitGrid (flagNeighbourhood F (16*l)) (Metric.closedBall c (1.6*R)) (R^2/2))

theorem coarse_hit_product (hd : 2 ≤ d) {R l : ℝ} (rp : 0 < R) (C p k : ℝ) :
    C * k * ((l/3)/R)^(d-2) * (p*R^d) =
      (C*p/3^(d-2)) * k * l^(d-2) * R^2 := by
  have h : R^d = R^(d-2) * R^2 := by rw [← pow_add,Nat.sub_add_cancel hd]
  rw [h,div_pow,div_pow]
  field_simp
  ring

/-- The separated point hypothesis uses the actual flag set. -/
def innerSeparated (c : Cell d) (R l k : ℕ) (F : Finset U) : Prop :=
  ∃ E : Finset U, E ⊆ F ∧ k ≤ E.card ∧ (∀ j ∈ E, dist j.val c ≤ 1.4*R) ∧
    ∀ i ∈ E, ∀ j ∈ E, i ≠ j → (l:ℝ) ≤ dist i.val j.val

theorem coarse_disjoint_targets {c : Cell d} {R l k : ℕ} {F : Finset U}
    (sp : innerSeparated c R l k F) (hk : 1 ≤ k) (lp : 3 ≤ l) :
    ∃ E : Finset (Cell d), E.Nonempty ∧ k ≤ E.card ∧
      (∀ x ∈ E, dist x c ≤ 1.4*R) ∧
      (∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 2*((l:ℝ)/3) < dist x x') ∧
      (∀ x ∈ E, Metric.closedBall x ((l:ℝ)/3) ⊆ flagNeighbourhood F (16*l)) := by
  obtain ⟨E,sub,count,loc,sep⟩ := sp
  have card : k ≤ (E.image Subtype.val).card := by
    rwa [Finset.card_image_of_injective _ Subtype.val_injective]
  have hl : (3:ℝ) ≤ l := by exact_mod_cast lp
  refine ⟨E.image Subtype.val,Finset.card_pos.mp (hk.trans card),card,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact loc j hj
  · intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    linarith only [hl,sep i hi j hj (fun e => ne (congrArg Subtype.val e))]
  · intro x hx y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j,sub hj,(Metric.mem_closedBall.mp hy).trans (by linarith)⟩
end ORRW.Theorem11.Coupling
