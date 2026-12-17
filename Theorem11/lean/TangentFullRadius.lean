import CatalogueFamily
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

namespace Family
variable {d : ℕ} (f : Family d)

/-- The strict inequality excludes the point of tangency, and hence
the lattice displacement has norm at least the inverse operator scale. -/
theorem tangent_lattice_gap {y p : Cell d} (ly : y ∈ f.lattice) (lp : p ∈ f.lattice)
    (ne : y-p ≠ 0) : 1 ≤ ‖f.e.symm.toContinuousLinearMap‖ * ‖y-p‖ := by
  obtain ⟨a,ha⟩ := ly
  obtain ⟨b,hb⟩ := lp
  have eq : f.e.symm (y-p) = latticePoint (a-b) := by rw [map_sub,ha,hb,latticePoint_sub]
  have nz : a-b ≠ 0 := by
    intro e
    rw [e,latticePoint_zero] at eq
    exact ne (f.e.symm.injective (eq.trans (map_zero _).symm))
  have lower := one_le_norm_latticePoint nz
  rw [← eq] at lower
  exact lower.trans (f.e.symm.toContinuousLinearMap.le_opNorm _)

set_option maxHeartbeats 1100000 in
/-- Expand squared distances at the two concentric directions. Strict
interiority buys strictly more than one sixty-third of the displacement
squared in the deficit of the larger squared radius. -/
theorem tangent_deficit {k h : Cell d} {ℓ : ℝ} (sphere : ‖h‖ = 16*ℓ)
    (inside : ‖k-(63/64:ℝ) • h‖ < 63*ℓ/4) :
    k ≠ 0 ∧ ‖k-h‖^2 + ‖k‖^2/63 < (16*ℓ)^2 := by
  have sq : ‖k-(63/64:ℝ) • h‖^2 < (63*ℓ/4)^2 := by
    nlinarith only [inside,norm_nonneg (k-(63/64:ℝ) • h)]
  constructor
  · intro eq
    rw [eq,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num :
      (0:ℝ) < 63/64),sphere] at inside
    linarith
  · rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 63/64),sphere] at sq
    rw [norm_sub_sq_real,sphere]
    linarith only [sq]

theorem strict_clearance {a b ℓ M : ℝ} (one : 1 ≤ ℓ)
    (big : 2016*M^2 ≤ ℓ) (low : 1 ≤ M*b)
    (deficit : a^2 + b^2/63 < (16*ℓ)^2) : a < 16*ℓ-1/ℓ^2 := by
  have ep := zero_lt_one.trans_le one
  have inv : 1/ℓ^2 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one)
  have far : 0 < 16*ℓ-1/ℓ^2 := by linarith
  have gain : 2016/ℓ ≤ b^2 := by
    rw [div_le_iff₀ ep]
    nlinarith only [show 1 ≤ (M*b)^2 by nlinarith only [low],
      mul_le_mul_of_nonneg_right big (sq_nonneg b)]
  have expand : (16*ℓ-1/ℓ^2)^2 = (16*ℓ)^2 - 32/ℓ + (1/ℓ^2)^2 := by
    field_simp
    ring
  have sq : a^2 < (16*ℓ-1/ℓ^2)^2 := by
    rw [expand]
    have frac : (32:ℝ)/ℓ = (2016/ℓ)/63 := by ring
    linarith only [deficit,gain,frac,sq_nonneg (1/ℓ^2)]
  exact lt_of_not_ge fun le => (not_le.mpr sq) (pow_le_pow_left₀ far.le le 2)

theorem full_translation {u z y p : Cell d} {ℓ : ℝ} (one : 1 ≤ ℓ)
    (big : 2016*‖f.e.symm.toContinuousLinearMap‖^2 ≤ ℓ)
    (ly : y ∈ f.lattice) (lp : p ∈ f.lattice)
    (sphere : dist z u = 16*ℓ) (start : dist p u < ℓ)
    (inside : dist y (p+(63*ℓ/4) • ((16*ℓ)⁻¹ • (z-u))) < 63*ℓ/4) :
    dist y (u+(y-p)) < ℓ ∧ dist (u+(y-p)) z < 16*ℓ-1/ℓ^2 ∧
    dist (u+(y-p)) u ≤ 32*ℓ ∧ dist y u ≤ 33*ℓ := by
  have ep := zero_lt_one.trans_le one
  have coeff : 63*ℓ/4*(16*ℓ)⁻¹ = 63/64 := by field_simp; ring
  rw [smul_smul,coeff,dist_eq_norm,sub_add_eq_sub_sub] at inside
  obtain ⟨ne,deficit⟩ := tangent_deficit (show ‖z-u‖ = 16*ℓ by rwa [← dist_eq_norm]) inside
  have clear : dist (u+(y-p)) z < 16*ℓ-1/ℓ^2 := by
    rw [dist_eq_norm,show u+(y-p)-z = y-p-(z-u) by abel]
    exact strict_clearance one big (f.tangent_lattice_gap ly lp ne) deficit
  have shift : dist y (u+(y-p)) = dist p u := by
    rw [dist_eq_norm,dist_eq_norm,show y-(u+(y-p)) = p-u by abel]
  have reach : dist (u+(y-p)) u ≤ 32*ℓ := by
    linarith only [dist_triangle (u+(y-p)) z u,clear,sphere,
      show 0 ≤ 1/ℓ^2 by positivity]
  exact ⟨shift.trans_lt start,clear,reach,by
    linarith only [dist_triangle y (u+(y-p)) u,shift,start,reach]⟩
end Family

end OuterEntrance
end ORRW.Theorem11.Coupling
