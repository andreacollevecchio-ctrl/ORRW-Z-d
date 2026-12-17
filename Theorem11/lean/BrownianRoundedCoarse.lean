import BrownianBufferedGeometry
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

/-- The retained mass can be split over the stated deterministic grid.
Time, position, clearance and initial stay all use the same trajectory. -/
theorem coarseBuffered_round {B : OccupationBrownian d Ξ} {y c : Cell d}
    {R l : ℕ} {F : Finset U} {z : Ξ} (lp : 1 ≤ l) (fit : 32*(l:ℝ) ≤ R)
    (hz : z ∈ coarseBuffered B y c R l F) :
    let X := fun i : ℕ => y + B.path (i:ℝ) z
    ∃ q ∈ Finset.Icc 1 ((R^2-1)/l^2+1), let t := q*l^2
      coarseHold R < t ∧ t < R^2+l^2 ∧
      (∀ i ≤ coarseHold R, dist (X i) c ≤ 0.7*R) ∧
      (∀ i ≤ t, dist (X i) c ≤ 1.7*R ∧ ∀ u ∈ F, 14*(l:ℝ) < dist (X i) u.val) ∧
      ∃ w : Cell d, dist w c ≤ 1.6*R ∧
        Metric.infDist w ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16*l ∧
        dist (X t) w ≤ (l:ℝ)/2 := by
  intro X
  obtain ⟨n,start,top,hold,stay,w,loc,level,near⟩ := coarseBuffered_geometry lp fit hz
  obtain ⟨q,hq,left,right,_⟩ := coarse_round_index lp (by omega : 1 ≤ n) top
  exact ⟨q,hq,start.trans_le left,right.trans_le (Nat.add_le_add_right top _),hold,
    fun i hi => stay i (hi.trans right.le),w,loc,level,near _ left right.le⟩

theorem coarseBuffered_measurable (B : OccupationBrownian d Ξ) (y c : Cell d)
    (R l : ℕ) (F : Finset U) : MeasurableSet (coarseBuffered B y c R l F) :=
  Finset.measurableSet_biUnion _ fun _ _ =>
    (coarseFirstReport_measurable ..).inter (measurableSet_Gk ..)

open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
namespace OuterEntrance.Family
variable {I L : Type*}

/-- For the actual test the mesh, the cover, the upper and lower scale
conditions, the overshoot cost and the post-hit probability are all paid
here. The mass coefficient is independent of the grid and the law. -/
theorem coarse_trigger_buffered_mass (hd : 4 ≤ d) :
    ∃ (K : ℕ) (a : ℝ), 1 ≤ K ∧ 0 < a ∧
      ∀ f : Family d, 0 < f.Cv → K ≤ f.g.k₀ →
      ∀ᶠ R : ℕ in atTop,
        let l := R/f.g.Q
        1 ≤ l ∧ 32*(l:ℝ) ≤ R ∧
        ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
          (P : CoverPolicy T i R N c C) (U : Finset (Cell d))
          (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
          let D := f.test P U none
          let F := D.finalFlags (fun j : U => j.val) w
          D.hit (fun j : U => j.val) w →
          ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ),
            ENNReal.ofReal (a * (f.g.k₀:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) * (R:ℝ)^2) ≤
              ∫⁻ y, B.law (coarseBuffered B y c R l F) ∂volume := by
  obtain ⟨K,a,hk,pa,law⟩ := coarse_trigger_first_mass (I:=I) (L:=L) hd
  have tp := tubeP_pos d 0 2
  refine ⟨K,tubeP d 0 2*a,hk,mul_pos tp pa,?_⟩
  intro f cv large
  have dp : 1 ≤ d := by omega
  have qp : 0 < f.g.Q := by have := f.g.q; omega
  filter_upwards [law f cv large (1/4) (by norm_num), f.scales dp 0 le_rfl,
    eventually_ge_atTop (tubeR0 d 0 2*f.g.Q)] with R good sc far
  intro l
  have big : tubeR0 d 0 2 ≤ l := (Nat.le_div_iff_mul_le qp).mpr far
  have fit : 32*(l:ℝ) ≤ R := by
    have small : (l:ℝ) ≤ f.g.δ*R := sc.coarse
    linarith only [small, mul_le_mul_of_nonneg_right f.g.delta_le
      (Nat.cast_nonneg (α:=ℝ) R), Nat.cast_nonneg (α:=ℝ) R]
  refine ⟨(tubeR0_ge_one d 0 (by norm_num : (0:ℝ) < 2)).trans big,fit,?_⟩
  intro T i N c V P U w D F hit Ω _ B
  have bound := good T i N c V P U w hit Ω B
  rw [mul_assoc (tubeP d 0 2) a, mul_assoc (tubeP d 0 2), mul_assoc (tubeP d 0 2),
    ENNReal.ofReal_mul tp.le]
  exact (mul_le_mul' le_rfl bound).trans (coarse_buffer_volume B dp c R l F big)
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
