import FairGateTimeChange
import NearestProposalPolygonLabels

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum ORRW.Theorem11.Coupling
open ORRW.ClippedJumpClock ORRW.JumpClockTimeChange
variable {d : ℕ} [NeZero d]
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

theorem signed_proposal_limit_of_periodic (a : ℝ≥0∞) (ha : a≤1)
    (V : Matrix (Fin d) (Fin d) ℝ) (psd : V.PosSemidef) :
    let e := cellEmbedding d
    let Γ := directionGraph e (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    (∀ H (hH : 0<H), Tendsto (proposalPolygonLaw Γ.table () (tickLaw Unit (Fin (2*Γ.Δ)) a ha) H)
      atTop (𝓝 (jumpBrownianLaw H hH V))) →
    ∀ H (hH : 0<H), Tendsto (signedProposalPolygonLaw a ha H) atTop
      (𝓝 (jumpBrownianLaw H hH ((2:ℝ) • V))) := by
  intro e Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  intro weak H hH
  let U := H/(1/2)+1
  have fit : H/(1/2)<U := lt_add_of_pos_right _ zero_lt_one
  have hU := (div_pos hH (by norm_num : (0:ℝ)<1/2)).trans fit
  obtain ⟨f,same⟩ := periodic_direction_labels e (cellEmbedding_injective d)
  have padded := (weak U hU).congr (fun n => proposalPolygonLaw_label_equiv Γ.table _ f same a ha U n)
  exact (proposal_limit_remove_halfIdle (embeddedDirections e) a ha V psd hH fit padded).congr
    (embedded_proposal_polygon_law a ha H)

end ORRW.FreshLatticeSymmetry.NN
