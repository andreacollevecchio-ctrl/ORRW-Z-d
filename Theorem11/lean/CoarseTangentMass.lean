import TangentGoodHistory
import EscapeOneMotion
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

noncomputable def coarseRawWeight (B : OccupationBrownian d Ξ) (c : Cell d)
    (R l : ℕ) (F : Finset U) (z : Cell d) : ℝ :=
  ((l:ℝ)^d)⁻¹ * (tangentWeight B c R l (coarseHold R) (R^2/2) (l^2) F z).toReal

noncomputable def coarseRawCap (d : ℕ) := (7/4:ℝ)^d * cellUnitVol d

def coarseRawSupport (B : OccupationBrownian d Ξ) (c : Cell d)
    (R l : ℕ) (F : Finset U) (j : U) (z : Cell d) (w : ℝ) : Prop :=
  dist z c ≤ 1.65 * R ∧ dist j.val c ≤ 1.8 * R ∧ w = coarseRawWeight B c R l F z

/-- Construct a net on the actual boundary with weights normalized by the
mesh volume. The witnesses include nearest flags, with clearance from all flags. -/
theorem coarse_raw_of_buffer (hd : 4 ≤ d) (B : OccupationBrownian d Ξ) (c : Cell d)
    {R l k : ℕ} (lp : 1 ≤ l) (fit : 107*(l:ℝ) ≤ R) {F : Finset U} (ne : F.Nonempty)
    {a : ℝ} (ha : 0 ≤ a)
    (mass : ENNReal.ofReal (a * (k:ℝ)^(1-2/(d:ℝ)) * (l:ℝ)^(d-2) * (R:ℝ)^2) ≤
              ∫⁻ y, B.law (coarseBuffered B y c R l F) ∂volume) :
    Nonempty (TangentNet F l (a/4) (coarseRawCap d) k (coarseRawSupport B c R l F)) := by
  have p : (0:ℝ) < l := by positivity
  have hK : (R:ℝ)^2/25 ≤ coarseHold R := by
    linarith [(coarseHold_bounds R).1,sq_nonneg (R:ℝ)]
  obtain ⟨Z,sub,sep,net⟩ := exists_tangent_net (F.image Subtype.val) c
    (1.6 * R + (l:ℝ)/4) (16 * l) p
  have tan (z : Cell d) (hz : z ∈ Z) :=
    tangent_of_infDist F ne z (ell:=l) (sub hz).2
  have pick (z : Cell d) : ∃ j : U, j ∈ F ∧ (z ∈ Z → dist z j.val = 16 * l) := by
    by_cases hz : z ∈ Z
    · obtain ⟨j,hj,eq⟩ := (tan z hz).1
      exact ⟨j,hj,fun _ => eq⟩
    · obtain ⟨j,hj⟩ := ne
      exact ⟨j,hj,fun h => (hz h).elim⟩
  choose near nice using pick
  refine ⟨⟨Z,sep,near,fun z _ => (nice z).1,fun z hz => (nice z).2 hz,
    fun z hz => (tan z hz).2,coarseRawWeight B c R l F,
    fun z _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg,
    fun z _ => weight_upper B c R p _ _ _ hK F z,?_,?_⟩⟩
  · intro z hz
    have loc : dist z c ≤ 1.6*R + (l:ℝ)/4 := (sub hz).1
    exact ⟨by linarith,by linarith [dist_triangle (near z).val z c,dist_comm z (near z).val,(nice z).2 hz],rfl⟩
  · exact aggregate_weight_lower (by omega) B c R p (by linarith)
      _ _ (l^2) (by exact Nat.one_le_pow 2 l lp) (by push_cast; nlinarith)
      (coarseHold_bounds R).2.2 hK F le_rfl (by linarith) Z net ha k
      (mass.trans (goodHit_mass_of_buffer B c R l F))
end ORRW.Theorem11.Coupling
