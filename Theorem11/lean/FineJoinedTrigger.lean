import FineBufferSupply
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Metric Filter

namespace OuterEntrance.Family
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction
open ORRW.PolicyRecord ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
variable {I L : Type*}

/-- Combine the two trigger exports on the same word. The inclusive
cutoff also permits equality, where the open second half is used.
Both rounding proofs receive exactly the same integral. -/
theorem fine_trigger_buffer_and_grid (hd : 4 ≤ d) :
    ∃ p : ℝ, 0 < p ∧ ∀ f : Family d, 0 < f.Cv → 1 ≤ f.g.k₁ →
      ∀ᶠ R : ℕ in atTop,
        ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
          (P : CoverPolicy T i R N c C) (U : Finset (Cell d))
          (tag : f.g.Tag) (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
          let test := f.test P U (some tag)
          let F := test.finalFlags (fun j : U => j.val) w
          let l := rScale d R
          test.hit (fun j : U => j.val) w →
          ∀ (Ω : Type) [MeasurableSpace Ω] (B : OccupationBrownian d Ω)
            (D J : ℝ) (a : ℕ) (hD : 1 ≤ D) (_ : 20*(d:ℝ) ≤ J)
            (_ : fineLateCut d f.g.k₁ (2*D) < a),
            let par := fineEscapeParamsFor hD (J:=J) (a:=a)
              (by linarith [(show (4:ℝ) ≤ d by exact_mod_cast hd)]) (by omega)
            let H := fineFar d f.g.k₁ D
            let b := tubeP d 0 2 * fineRetained d
            2*fineLateCut d f.g.k₁ H ≤ a^2 →
            FineBridge.target d f.g.k₁ l a b ≤ (∫⁻ y, B.law (fineBuffered B F l a H J y) ∂volume) ∧
            FineGridMass B F l a f.g.k₁ H J b ∧
            Nonempty (TangentNet F test.ell (3/4*p*(b/2)) (max 1 (3/4*p*fineRawCap d))
              test.threshold (f.escapeSupportAt B.rate R c par (some tag) F)) := by
  obtain ⟨p,hp,finish⟩ := fine_trigger_net_of_buffered_mass (I:=I) (L:=L) hd
  obtain ⟨pos,less,_⟩ := fineRetained_spec d
  refine ⟨p,hp,?_⟩
  intro f cv kp
  obtain ⟨l₀,buffer⟩ := eventually_atTop.mp (fine_buffer_from_hit hd pos less f.g.k₁)
  have large : Tendsto (fun R : ℕ => (rScale d R : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun R : ℕ => Nat.le_ceil ((R:ℝ)^eta d))
    exact (tendsto_rpow_atTop (eta_pos (by omega : 1 ≤ d))).comp tendsto_natCast_atTop_atTop
  filter_upwards [finish f cv kp,fine_trigger_integrated_hit_mass (I:=I) (L:=L) hd f cv kp,
    large.eventually_ge_atTop (↑(max d l₀):ℝ)] with R ready incoming big
  intro T i N c C P V tag w test F l hit Ω _ B D J a hD hJ ha par H b cut
  have sz : max d l₀ ≤ l := by exact_mod_cast big
  have far : 16 < H := by
    unfold H fineFar
    linarith [show (0:ℝ) ≤ 20*d*fineLateCut d f.g.k₁ 8 by positivity]
  obtain ⟨cover,sp,endNet⟩ := ready T i N c C P V tag w hit
  have start : FineBridge.target d f.g.k₁ l a (fineHitConstant d) ≤
      ∫⁻ y, B.law (fineApproach B y F l a H J) ∂volume := by
    rcases cut.eq_or_lt with eq | lt
    · exact fine_integrated_hit_mass_inclusive B hd cover sp kp (by omega) far hJ eq.le
    · exact incoming T i N c C P V tag w hit Ω B D J a hD hJ
        (fineHitMultiplier_iff.mpr ⟨lt,ha⟩)
  have paid := buffer l (by omega) a _ kp V F cover H J far Ω B start
  have bp : 0 < b := mul_pos (tubeP_pos d 0 2) pos
  have hj : 0 ≤ J := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  exact ⟨paid,(fine_grid_both_roundings B (by omega) F (by omega) (by omega) hj bp.le paid).2,
    endNet Ω B D J b a hD hJ ha paid⟩

end OuterEntrance.Family
end ORRW.Theorem11.Coupling
