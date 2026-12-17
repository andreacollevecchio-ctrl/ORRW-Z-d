import FineReturnTube
import TangentHorizon
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation

variable {d : ℕ}

/-- All deterministic costs used at a fine hit. The hole clearance
is fixed after the mesh. The starting scale may depend on the escape
time and radius, while the price depends only on d and δ. -/
structure ReturnFit (g : Mesh d) (par : FineEscapeParams) (R r : ℕ) : Prop where
  pos : 1 ≤ R
  small : (par.M₁+26)*(r:ℝ) ≤ g.ξ*R
  low : r^2 ≤ par.T₁*r^2
  high : par.T₁*r^2 ≤ R^2
  error : ((par.T₁*r^2:ℕ):ℝ)^(0.492:ℝ) ≤ r
  cost : ((par.T₁*r^2:ℕ):ℝ)^(-6:ℝ) ≤ 1 / ((2*g.holes+2:ℕ):ℝ) / 2
  short : r^2 ≤ bandStart R^2
  long : bandStart R^2 ≤ R^2
  switch : ((bandStart R^2:ℕ):ℝ)^(0.492:ℝ) ≤ g.ξ*R
  early : ((bandStart R^2:ℕ):ℝ)^(-6:ℝ) +
    2*d*Real.exp (-(5/(11*d)*((g.ξ*R)^2/((bandStart R^2:ℕ):ℝ)))) ≤ tubeP d 2 (2*g.δ)/8
  tube : tubeR0 d 2 (2*g.δ) ≤ R
  wide : ((2*R^2:ℕ):ℝ)^(0.492:ℝ) ≤ (2*g.δ)*R/8
  holes : ∃ m0 : ℕ, HoleParams d g.holes par.D₁ r R m0 (tubeP d 2 (2*g.δ))

theorem return_fit (hd : 4 ≤ d) (g : Mesh d) :
    ∃ Dmin : ℝ, 500 ≤ Dmin ∧ ∀ par : FineEscapeParams, Dmin ≤ par.D₁ → 1 ≤ par.T₁ →
      ∀ᶠ R : ℕ in atTop, ReturnFit g par R (rScale d R) := by
  have hd1 : 1 ≤ d := by omega
  have hδ : 0 < 2*g.δ := by linarith [g.delta_pos]
  have hp := tubeP_pos d 2 (2*g.δ)
  obtain ⟨D,lo,go⟩ := annulus_hole_budget d g.holes hd hδ hp
  refine ⟨D,lo,?_⟩
  intro par far wait
  have tp : 0 < (par.T₁:ℝ) := Nat.cast_pos.mpr wait
  have budget := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<10)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have cut := budget.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < 1/((2*g.holes+2:ℕ):ℝ)/2))
  obtain ⟨M,ready⟩ := eventually_atTop.mp ((tangent_horizon par.T₁ 0 tp le_rfl 0).and cut)
  obtain ⟨R₀,_,size⟩ := rScale_between hd1 M
  filter_upwards [go par.D₁ far, bandStart_cost hd1 g.pos hp, eventually_ge_atTop R₀,
    eventually_ge_atTop 1,ring_radius_eventually hd1 (par.M₁+26) g.ξ
      (by linarith [par.M₁_pos]) g.pos,ring_radius_eventually hd1 par.T₁ 1 tp.le one_pos]
      with R hole switch big one narrow time
  let r := rScale d R
  obtain ⟨track,m0,_,uniform⟩ := hole
  obtain ⟨tube,params⟩ := uniform 2 (by norm_num) le_rfl
  obtain ⟨a,b⟩ := bandStart_range hd1 one
  obtain ⟨ge,lt⟩ := size R big
  obtain ⟨h,c⟩ := ready r ge
  have eq : ⌈(par.T₁:ℝ)*(r:ℝ)^2⌉₊ = par.T₁*r^2 := by
    rw [← Nat.cast_pow,← Nat.cast_mul,Nat.ceil_natCast]
  rw [eq] at h
  have high : par.T₁*r^2 ≤ R^2 := by
    rw [one_mul] at time
    have e := mul_le_mul time (Nat.cast_le.mpr lt.le : (r:ℝ) ≤ R)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [mul_assoc,← sq,← sq] at e
    exact_mod_cast e
  have err := Real.rpow_le_rpow_of_exponent_le h.one (show (0.986:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at err
  exact ⟨one,narrow,Nat.le_mul_of_pos_left _ wait,high,h.error.le.trans err,
    h.failure.trans (le_of_lt c),Nat.pow_le_pow_left a 2,Nat.pow_le_pow_left b 2,
    switch.1,switch.2,tube,track,m0,params⟩

end ORRW.Theorem11.Coupling.OuterEntrance
