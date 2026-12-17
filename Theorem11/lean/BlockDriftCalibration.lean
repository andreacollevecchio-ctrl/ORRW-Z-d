import CanonicalChronologicalBlocks
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowTiling
namespace OuterEntrance
variable {d : ℕ} {Ω H Ξ : Type*} {I L : Type*}

/-- The block duration, drift and error allowances precede the choice of holes. -/
structure DriftChoice (g : Mesh d) where
  a : ℝ
  ζ : ℝ
  κ : ℝ
  ε : ℝ
  apos : 0 < a
  small : 17*a ≤ 4
  cut : a ≤ tailCut d ζ
  z1 : ζ ≤ 1/(400*blockCP d)
  z2 : ζ ≤ 1/100
  kpos : 0 < κ
  ksmall : κ ≤ a/20
  tube : κ ≤ tubeP d 2 g.ξ/2
  epos : 0 < ε
  error : ε+ε ≤ ζ*a

theorem driftChoice_exists (hd : 4 ≤ d) (g : Mesh d) : Nonempty (DriftChoice g) := by
  let z := min (1/(400*blockCP d)) (1/100)
  have hz : 0 < z := by have := blockCP_pos hd; unfold z; positivity
  let a := min (4/17) (tailCut d z)
  have ha : 0 < a := lt_min (by norm_num) (tailCut_pos (by omega : 1 ≤ d) hz)
  have ht := tubeP_pos d 2 g.ξ
  refine ⟨⟨a,z,min (a/20) (tubeP d 2 g.ξ/2),z*a/2,ha,?_,min_le_right ..,min_le_left ..,
    min_le_right ..,lt_min (by positivity) (by positivity),min_le_left ..,min_le_right ..,
    by positivity,by linarith⟩⟩
  linarith only [show a ≤ 4/17 from min_le_left ..]

/-- Uniform over the full range of possible block lengths and smooth radii. -/
theorem block_power_error {a r ρ : ℝ} (ap : 0 < a) (small : a ≤ 1) (rp : 0 < r)
    (grow : 200/a ≤ r^(0.016:ℝ)) (hr : r ≤ ρ) (m : ℕ) (hm : (m:ℝ) ≤ a*ρ^2) :
    (m:ℝ)^(0.492:ℝ) ≤ a*ρ/200 := by
  have hp := rp.trans_le hr
  have m2 := hm.trans (mul_le_of_le_one_left (sq_nonneg _) small)
  have b : 200 ≤ ρ^(0.016:ℝ)*a := (div_le_iff₀ ap).mp
    (grow.trans (Real.rpow_le_rpow rp.le hr (by norm_num)))
  have g := mul_le_mul_of_nonneg_right b (Real.rpow_nonneg hp.le (0.984:ℝ))
  rw [mul_right_comm _ a,← Real.rpow_add hp] at g
  norm_num at g
  calc
    _ ≤ (ρ^2)^(0.492:ℝ) := Real.rpow_le_rpow (by positivity) m2 (by norm_num)
    _ = ρ^(0.984:ℝ) := by
      rw [← Real.rpow_two,← Real.rpow_mul hp.le]; norm_num
    _ ≤ _ := by linarith only [g]

theorem block_tail_error {r ε : ℝ} (ep : 0 < ε) (one : 1 ≤ r) (big : 1/ε ≤ r)
    (m : ℕ) (hm : r ≤ m) : (m:ℝ)^(-6:ℝ) ≤ ε := by
  have mp := one.trans hm
  calc
    _ ≤ (m:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le mp (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_neg_one,← one_div]
      apply (div_le_iff₀ (zero_lt_one.trans_le mp)).mpr
      rw [mul_comm]
      exact (div_le_iff₀ ep).mp (big.trans hm)

namespace Family
def DriftFit (f : Family d) (a : ℝ) : Prop :=
  2*f.Lh ≤ a*f.D^2 ∧ 200*(1+f.g.holes*(2*f.Lh+1)) ≤ a*f.D

theorem drift_fit_exists (g : Mesh d) (e : Cell d ≃L[ℝ] Cell d)
    (Cv Lmin Dmin a κ : ℝ) (hv : 0 < Cv) (ha : 0 < a) :
    ∃ f : Family d, f.g = g ∧ f.e = e ∧ f.Cv = Cv ∧ Dmin ≤ f.D ∧ f.Lh < f.D ∧
      f.Calibrated Lmin a κ ∧ f.DriftFit a := by
  let Lh := max 1 Lmin
  let M := max (2*Lh) (200*(1+g.holes*(2*Lh+1)))
  let D := max Dmin (max (Lh+1) (M/a))
  have l : 1 ≤ Lh := le_max_left ..
  have dl : Lh+1 ≤ D := (le_max_left ..).trans (le_max_right ..)
  have da : M/a ≤ D := (le_max_right ..).trans (le_max_right ..)
  have one : 1 ≤ D := by linarith
  have size : M ≤ a*D := by rw [mul_comm]; exact (div_le_iff₀ ha).mp da
  have len : 2*Lh ≤ a*D^2 := ((le_max_left ..).trans size).trans
    (mul_le_mul_of_nonneg_left (by nlinarith) ha.le)
  let A := Pstar d + 5 + (((d*g.holes+1:ℕ):ℝ) + 1)
  let Cl := max 0 (lemmaClog a (blockCost d Cv A κ g.ξ))
  let K := 3*(1+D^2/(1/100:ℝ)^2)*Cl+3
  let f : Family d := ⟨g,e,Cv,Lh,D,Cl,K+1,hv.le,l,by linarith,le_max_left ..,
    show K < K+1 by linarith⟩
  exact ⟨f,rfl,rfl,rfl,le_max_left ..,show Lh < D by linarith,
    ⟨hv,le_max_right ..,one,show 1 ≤ a*D^2 by linarith,le_max_right ..⟩,
    len,(le_max_right ..).trans size⟩
end Family
end OuterEntrance
end ORRW.Theorem11.Coupling
