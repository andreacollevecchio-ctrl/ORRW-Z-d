import FineJoinedTrigger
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

/-- Express the improved fine-trigger bound using the earlier grid
coefficient and the same prefix constant. The cap is unchanged.
The probability law is chosen after the mesh and the constants. -/
theorem fine_joined_nets_at_rate (hd : 4 ≤ d) :
    ∃ p : ℝ, 0 < p ∧
      let b := tubeP d 0 2 * (FineBridge.hitCoeff d/2)
      ∀ f : Family d, 0 < f.Cv → 1 ≤ f.g.k₁ →
      ∀ᶠ R : ℕ in atTop, ∀ q, RealizedRate q →
        ∀ par, FineFit d f.g.k₁ par →
          f.FineNetsAt I L R q par (3*(3/4*p*b)) (max 1 (3/4*p*fineRawCap d)) := by
  obtain ⟨p,hp,finish⟩ := fine_trigger_net_of_grid_mass (I:=I) (L:=L) hd
  obtain ⟨_,_,start⟩ := fine_trigger_buffer_and_grid (I:=I) (L:=L) hd
  refine ⟨p,hp,?_⟩
  intro b f cv kp
  filter_upwards [finish f cv kp,start f cv kp] with R final paid
  rintro q ⟨Ω,ms,B,rfl⟩ ⟨D,M,T₁,hD,hM⟩ ⟨J,a,hJ,ha,late,h₁,h₂⟩
    T i N c C P V tag w test F hit
  change M = (3*J+4)*a at h₁
  change T₁ = 4*a^2 at h₂
  subst M T₁
  have grid := (paid T i N c C P V tag w hit Ω B D J a hD hJ ha late).2.1
  have net := (final T i N c C P V tag w hit).2.2 Ω B D J _ a hD hJ ha grid
  rw [(fineRetained_spec d).2.2,show 3/4*p*(3*b) = 3*(3/4*p*b) by ring] at net
  exact net

/-- Selection and normalization are linear in the fine mass at a fixed
cap. The gain survives selecting the separated flags. -/
theorem fine_joined_flux_at_rate (hd : 4 ≤ d) :
    ∃ p : ℝ, 0 < p ∧
      let b := tubeP d 0 2 * (FineBridge.hitCoeff d/2)
      let e := netEscape d (3/4*p*b) (max 1 (3/4*p*fineRawCap d))
      ∀ f : Family d, 0 < f.Cv → 1 ≤ f.g.k₁ →
      ∀ᶠ R : ℕ in atTop, ∀ q, RealizedRate q →
      ∀ par, FineFit d f.g.k₁ par →
      ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
        (P : CoverPolicy T i R N c C) (V : Finset (Cell d)) (tag : f.g.Tag)
        (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
        let test := f.test P V (some tag)
        let F := test.finalFlags (fun j : V => j.val) w
        test.hit (fun j : V => j.val) w →
        Nonempty (Flux F test.ell (3*e) f.g.k₁ (f.escapeSupportAt q R c par (some tag) F)) := by
  obtain ⟨p,hp,go⟩ := fine_joined_nets_at_rate (I:=I) (L:=L) hd
  refine ⟨p,hp,?_⟩
  intro b e f cv kp
  have bp : 0 < b := mul_pos (tubeP_pos d 0 2) (half_pos (FineBridge.hitCoeff_pos d))
  filter_upwards [go f cv kp,f.weight_scales (by omega) cv] with R nets scales
  intro q realQ par fit T i N c C P V tag w test F hit
  have lp : 0 < test.ell := lt_of_lt_of_le one_pos (scales.2.2 (some tag)).1
  obtain ⟨net⟩ := nets q realQ par fit T i N c C P V tag w hit
  have eq : 3*e = netEscape d (3*(3/4*p*b)) (max 1 (3/4*p*fineRawCap d)) := by
    unfold e netEscape
    ring
  rw [eq]
  exact flux_of_tangentNet hd lp (le_max_left _ _) (by positivity) kp
    (fun j z _ _ h => f.escapeSupportAt_mono q R c par (some tag) F j z h) net

end OuterEntrance.Family
end ORRW.Theorem11.Coupling
