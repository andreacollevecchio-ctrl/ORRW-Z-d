import CoarseTangentMass
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
namespace OuterEntrance.Family
variable {I L : Type*}

/-- There is no forward mass assumption. Both the threshold and the coefficient
are fixed before the family, the test, and the comparison motion. -/
theorem coarse_trigger_raw_weights (hd : 4 ≤ d) :
    ∃ (K : ℕ) (a : ℝ), 1 ≤ K ∧ 0 < a ∧
      ∀ f : Family d, 0 < f.Cv → K ≤ f.g.k₀ →
      ∀ᶠ R : ℕ in atTop,
        let l := R/f.g.Q
        1 ≤ l ∧ 107*(l:ℝ) ≤ R ∧
        ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
          (P : CoverPolicy T i R N c C) (U : Finset (Cell d))
          (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
          let D := f.test P U none
          let F := D.finalFlags (fun j : U => j.val) w
          D.hit (fun j : U => j.val) w →
          ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ),
            Nonempty (TangentNet F l a (coarseRawCap d) f.g.k₀ (coarseRawSupport B c R l F)) := by
  obtain ⟨K,a,hK,ha,mass⟩ := coarse_trigger_buffered_mass (I:=I) (L:=L) hd
  refine ⟨K,a/4,hK,by positivity,?_⟩
  intro f cv large
  filter_upwards [mass f cv large, f.scales (by omega) 0 le_rfl] with R good sc
  intro l
  have fit : 107*(l:ℝ) ≤ R := by
    have small : (l:ℝ) ≤ f.g.δ*R := sc.coarse
    linarith only [small,mul_le_mul_of_nonneg_right f.g.delta_le
      (Nat.cast_nonneg (α:=ℝ) R), Nat.cast_nonneg (α:=ℝ) R]
  refine ⟨good.1,fit,?_⟩
  intro T i N c V P U w D F hit Ω _ B
  obtain ⟨E,sub,sz,_⟩ := f.trigger_inner_separated P U none w hit
  have nonempty : F.Nonempty :=
    (Finset.card_pos.mp ((hK.trans large).trans sz)).mono sub
  exact coarse_raw_of_buffer hd B c good.1 fit nonempty ha.le
    (good.2.2 T i N c V P U w hit Ω B)
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
