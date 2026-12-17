/-
  Task 75, part 4.  Connection to the existing fine trigger consumer.


  `fine_trigger_net_of_buffered_mass` is `fine_trigger_net_of_grid_mass` with its
  `FineGridMass … b` premise replaced by the integrated retained first-hit mass bound with
  coefficient `κ`, and `b = κ/2` in the conclusion. The constant `p` is the one supplied by
  `fine_trigger_net_of_grid_mass`, so it is fixed before the family; `κ` enters only through
  the explicit premise. The quantifier order of the fixed-rate statement is unchanged: the
  motion `B`, the numbers `D J κ a` and the mass premise come after the actual hit.
-/
import FineBufferedMass
import FineTriggerEscape
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
namespace OuterEntrance.Family
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
variable {I L : Type*}

/-- The fine trigger net from the integrated retained fine first-hit mass. -/
theorem fine_trigger_net_of_buffered_mass (hd : 4 ≤ d) :
    ∃ p : ℝ, 0 < p ∧ ∀ f : Family d, 0 < f.Cv → 1 ≤ f.g.k₁ →
      ∀ᶠ R : ℕ in atTop,
        ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
          (P : CoverPolicy T i R N c C) (U : Finset (Cell d))
          (tag : f.g.Tag) (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
          let test := f.test P U (some tag)
          let F := test.finalFlags (fun j : U => j.val) w
          let l := rScale d R
          test.hit (fun j : U => j.val) w →
          FineCoverAt F f.g.k₁ l ∧ innerSeparated c R l f.g.k₁ F ∧
          ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ)
            (D J κ : ℝ) (a : ℕ) (hD : 1 ≤ D) (_ : 20*(d:ℝ) ≤ J)
            (_ : fineLateCut d f.g.k₁ (2*D) < a),
            let par := fineEscapeParamsFor hD (J:=J) (a:=a)
              (by linarith [(show (4:ℝ) ≤ d by exact_mod_cast hd)]) (by omega)
            ENNReal.ofReal (κ * (f.g.k₁ : ℝ) ^ (1 - 2 / (d : ℝ)) * (l : ℝ) ^ (d - 2) *
                ((a * l : ℕ) : ℝ) ^ 2) ≤
              ∫⁻ y, B.law (fineBuffered B F l a (fineFar d f.g.k₁ D) J y) ∂volume →
            Nonempty (TangentNet F test.ell (3/4*p*(κ/2)) (max 1 (3/4*p*fineRawCap d))
              test.threshold (f.escapeSupportAt B.rate R c par (some tag) F)) := by
  have dp : 1 ≤ d := by omega
  obtain ⟨p, hp, grid⟩ := fine_trigger_net_of_grid_mass (I := I) (L := L) hd
  refine ⟨p, hp, ?_⟩
  intro f cv kp
  have large : Tendsto (fun R : ℕ => (rScale d R : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun R : ℕ => Nat.le_ceil ((R:ℝ)^eta d))
    exact (tendsto_rpow_atTop (eta_pos dp)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grid f cv kp, large.eventually_ge_atTop (1:ℝ)] with R hR hl
  intro T i N c C P U tag w test F l hit
  obtain ⟨cover, sep, net⟩ := hR T i N c C P U tag w hit
  refine ⟨cover, sep, ?_⟩
  intro Ξ _ B D J κ a hD hJ ha par mass
  have lp : 1 ≤ l := by exact_mod_cast hl
  have ap : 1 ≤ a := by omega
  have hJ0 : 0 ≤ J := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  exact net Ξ B D J (κ/2) a hD hJ ha
    (fine_grid_mass_of_buffered_mass B (by omega) F lp ap hJ0 mass)
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
