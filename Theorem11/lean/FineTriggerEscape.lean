import FineGridMass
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
/-- The fine trigger supplies its own cover and a nonempty separated set.
Only the integrated forward mass is required from the fine first-hit proof. -/
theorem fine_trigger_net_of_grid_mass (hd : 4 ≤ d) :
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
            (D J b : ℝ) (a : ℕ) (hD : 1 ≤ D) (_ : 20*(d:ℝ) ≤ J)
            (_ : fineLateCut d f.g.k₁ (2*D) < a),
            let par := fineEscapeParamsFor hD (J:=J) (a:=a)
              (by linarith [(show (4:ℝ) ≤ d by exact_mod_cast hd)]) (by omega)
            FineGridMass B F l a f.g.k₁ (fineFar d f.g.k₁ D) J b →
            Nonempty (TangentNet F test.ell (3/4*p*b) (max 1 (3/4*p*fineRawCap d))
              test.threshold (f.escapeSupportAt B.rate R c par (some tag) F)) := by
  have dp : 1 ≤ d := by omega
  obtain ⟨p,hp,pre⟩ := prepended_escape_comparison dp
  obtain ⟨l₀,ready⟩ := eventually_atTop.mp pre
  refine ⟨p,hp,?_⟩
  intro f cv kp
  have large : Tendsto (fun R : ℕ => (rScale d R : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun R : ℕ => Nat.le_ceil ((R:ℝ)^eta d))
    exact (tendsto_rpow_atTop (eta_pos dp)).comp tendsto_natCast_atTop_atTop
  filter_upwards [large.eventually_ge_atTop (↑(max d l₀):ℝ),
    f.positive_trigger_spend (I:=I) (L:=L) dp cv] with R h spend
  intro T i N c C P U tag w test F l hit
  have big : max d l₀ ≤ l := by exact_mod_cast h
  have pos : (0:ℝ) < rScale d R := Nat.cast_pos.mpr (by change 0 < l; omega)
  obtain ⟨S,sz,cov⟩ := f.fine_trigger_cover P U tag w pos kp (spend T i N c C P U (some tag))
  have cover : FineCoverAt F f.g.k₁ l := ⟨S,sz,fun j hj => (cov j hj).2⟩
  have sep : innerSeparated c R l f.g.k₁ F := f.trigger_inner_separated P U (some tag) w hit
  refine ⟨cover,sep,?_⟩
  intro Ξ _ B D J b a hD hJ ha par mass
  obtain ⟨E,sub,count,_⟩ := sep
  have ne : F.Nonempty := (Finset.card_pos.mp (kp.trans count)).mono sub
  exact fine_net_of_grid_mass B hd cover ne (by omega) hD hJ ha hp (ready _ (by omega)) mass
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
