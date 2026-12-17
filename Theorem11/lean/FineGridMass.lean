import FineEscapeSupport
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]
open Metric

noncomputable def fineRawCap (d : ℕ) : ℝ := 2^d * cellUnitVol d

/-- The finite bound also justifies passing from the extended integral
to its real value. It uses the terminal ball alone. -/
theorem fine_grid_cap (B : OccupationBrownian d Ξ) (F : Finset U) (z : Cell d)
    {l : ℕ} (lp : 1 ≤ l) (a n : ℕ) (H J : ℝ) :
    fineGridWeight B F z l a n H J ≤ fineRawCap d := by
  have cv := cellUnitVol_pos d
  have ub : (∫⁻ x, B.law {b | (fun j => x+B.path (j.val:ℝ) b) ∈ fineTangentGrid F z l a n H J}
      ∂volume) ≤ ENNReal.ofReal ((2*(l:ℝ))^d*cellUnitVol d) := by
    rw [← cell_closedBall_volume z (by positivity : 0 ≤ 2*(l:ℝ)),
      ← integrated_endpoint_volume B n measurableSet_closedBall]
    exact lintegral_mono fun _ => measure_mono fun _ h => mem_closedBall.mpr h.1
  have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top ub
  rw [ENNReal.toReal_ofReal (by positivity),mul_pow] at le
  unfold fineGridWeight fineRawCap
  rw [inv_mul_le_iff₀ (by positivity)]
  exact le.trans_eq (by ring)

/-- The forward mass still required for the fine trigger. A single time
per point suffices, chosen separately for each fixed law. -/
def FineGridMass (B : OccupationBrownian d Ξ) (F : Finset U)
    (l a k : ℕ) (H J b : ℝ) : Prop :=
  ∃ (Z : Finset (Cell d)) (n : Cell d → ℕ),
    (∀ y ∈ Z, ∀ z ∈ Z, y ≠ z → (l:ℝ) ≤ dist y z) ∧
    (∀ z ∈ Z, infDist z ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16*l) ∧
    (∀ z ∈ Z, n z ≤ (a*l)^2 + l^2) ∧
    b * (k:ℝ)^(1-2/(d:ℝ)) ≤ ∑ z ∈ Z, fineGridWeight B F z l a (n z) H J

theorem fine_net_of_grid_mass (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a k : ℕ} (cover : FineCoverAt F m l) (ne : F.Nonempty) (big : d ≤ l)
    {D J p b : ℝ} (hD : 1 ≤ D) (hJ : 20*(d:ℝ) ≤ J) (ha : fineLateCut d m (2*D) < a)
    (hp : 0 < p) (pre : TangentPrefix d l p)
    (mass : FineGridMass B F l a k (fineFar d m D) J b) :
    let par := fineEscapeParamsFor hD (J:=J) (a:=a)
      (by linarith [(show (4:ℝ) ≤ d by exact_mod_cast hd)]) (by omega)
    Nonempty (TangentNet F l (3/4*p*b) (max 1 (3/4*p*fineRawCap d)) k
      (fun _ z w => FineSupportAt B.rate par F l z w)) := by
  intro par
  obtain ⟨Z,n,sep,level,times,total⟩ := mass
  have tan (z : Cell d) (hz : z ∈ Z) := tangent_of_infDist F ne z (level z hz)
  have pick (z : Cell d) : ∃ j : U, j ∈ F ∧ (z ∈ Z → dist z j.val = 16 * l) := by
    by_cases hz : z ∈ Z
    · obtain ⟨j,hj,eq⟩ := (tan z hz).1
      exact ⟨j,hj,fun _ => eq⟩
    · obtain ⟨j,hj⟩ := ne
      exact ⟨j,hj,fun h => (hz h).elim⟩
  choose near nice using pick
  refine ⟨⟨Z,sep,near,fun z _ => (nice z).1,fun z hz => (nice z).2 hz,
    fun z hz => (tan z hz).2,fun z => 3/4*p*fineGridWeight B F z l a (n z) (fineFar d m D) J,
    ?_,?_,?_,?_⟩⟩
  · intro z _
    unfold fineGridWeight
    positivity
  · intro z _
    exact (mul_le_mul_of_nonneg_left (fine_grid_cap B F z (by omega : 1 ≤ l) a
      (n z) (fineFar d m D) J) (by positivity)).trans (le_max_right _ _)
  · exact fun z hz => fine_support_of_grid B hd cover big hD hJ ha hp pre
      (times z hz) (tan z hz).2
  · rw [← Finset.mul_sum,mul_assoc (3/4*p)]
    exact mul_le_mul_of_nonneg_left total (by positivity)
end ORRW.Theorem11.Coupling
