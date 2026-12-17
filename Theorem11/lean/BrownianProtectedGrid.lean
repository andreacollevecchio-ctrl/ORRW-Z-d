import BrownianCoarseLoss
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- Closed thickening of all flags, including those outside the trigger region. -/
def flagNeighbourhood (F : Finset U) (r : ℝ) : Set (Cell d) :=
  {x | ∃ u ∈ F, dist x u.val ≤ r}

theorem measurable_flagNeighbourhood (F : Finset U) (r : ℝ) :
    MeasurableSet (flagNeighbourhood F r) := by
  unfold flagNeighbourhood
  simp only [Set.setOf_exists, Set.setOf_and]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.inter (MeasurableSet.const _)
    (measurableSet_le (measurable_id.dist measurable_const) measurable_const)

/-- Absolute positions for the coarse initial segment. Both endpoints
must be confined and strictly outside the closed flag neighbourhood. -/
def coarsePrefix (c : Cell d) (R l : ℕ) (F : Finset U) (h : ℕ) :
    Set (Fin (h+1) → Cell d) :=
  {x | dist (x 0) c ≤ 0.4*R ∧
    ∀ i, dist (x i) c ≤ 0.7*R ∧ ∀ u ∈ F, 16*(l:ℝ) < dist (x i) u.val}

theorem measurable_coarsePrefix (c : Cell d) (R l : ℕ) (F : Finset U) (h : ℕ) :
    MeasurableSet (coarsePrefix c R l F h) := by
  unfold coarsePrefix
  simp only [Set.setOf_and, Set.setOf_forall]
  refine MeasurableSet.inter
    (measurableSet_le ((measurable_pi_apply _).dist measurable_const) measurable_const)
    (MeasurableSet.iInter fun i => MeasurableSet.inter
      (measurableSet_le ((measurable_pi_apply _).dist measurable_const) measurable_const) ?_)
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply _).dist measurable_const)

theorem coarsePrefix_endpoint {c : Cell d} {R l h : ℕ} {F : Finset U}
    (x : Fin (h+1) → Cell d) (hx : x ∈ coarsePrefix c R l F h) :
    dist (x (Fin.last h)) c ≤ 0.7*R := (hx.2 _).1

/-- The covering is required only for the inner flags.
No restriction on the locations of the covering centres is necessary. -/
def coarseFlagCover (c : Cell d) (R l : ℕ) (F : Finset U) (S : Finset (Cell d)) : Prop :=
  ∀ u ∈ F, dist u.val c < 1.3*R → ∃ x ∈ S, dist u.val x ≤ 10*l

/-- A confined path that fails the prefix condition reaches one of the
26ℓ-balls. The conclusion includes a visit at time zero. -/
theorem coarsePrefix_or_visit (B : OccupationBrownian d Ξ) {c : Cell d} {R l h : ℕ}
    {F : Finset U} {S : Finset (Cell d)} (cover : coarseFlagCover c R l F S)
    (rp : 0 < (R:ℝ)) (fit : 32*(l:ℝ) ≤ R) (time : h ≤ R^2) {y : Cell d}
    (start : y ∈ Metric.closedBall c (0.4*R)) :
    excTube B (2*R/8) R (2*R^2) 0 ⊆
      (gridFrom B y 0 h ⁻¹' coarsePrefix c R l F h) ∪ ⋃ x ∈ S, ballVisitBy B y x (26*l) h := by
  intro z hz
  by_cases hit : z ∈ ⋃ x ∈ S, ballVisitBy B y x (26*l) h
  · exact Or.inr hit
  left
  change gridFrom B y 0 h z ∈ coarsePrefix c R l F h
  have eq (i : Fin (h+1)) : gridFrom B y 0 h z i = y + B.path i.val z := by
    simp only [gridFrom,Nat.zero_add]
  have sy := Metric.mem_closedBall.mp start
  refine ⟨by simpa only [eq,Fin.val_zero,Nat.cast_zero,B.zero,add_zero] using sy,?_⟩
  intro i
  rw [eq]
  have ix : i.val ≤ h := Nat.le_of_lt_succ i.isLt
  have hb := hz i.val (by omega)
  simp only [lineTo,smul_zero,neg_zero,sub_zero] at hb
  have bd : dist (y + B.path i.val z) c ≤ 0.7*R := by
    have tri := dist_triangle (y+B.path i.val z) y c
    rw [dist_eq_norm _ y,add_sub_cancel_left] at tri
    linarith
  refine ⟨bd,?_⟩
  intro u hu
  by_contra! bad
  have close : dist u.val c < 1.3*R := by
    have tri := dist_triangle u.val (y+B.path i.val z) c
    rw [dist_comm u.val (y+B.path i.val z)] at tri
    linarith
  obtain ⟨x,hx,near⟩ := cover u hu close
  apply hit
  exact Set.mem_iUnion₂.mpr ⟨x,hx,i.val,ix,(dist_triangle _ u.val _).trans
    ((add_le_add bad near).trans (by linarith))⟩
end ORRW.Theorem11.Coupling
