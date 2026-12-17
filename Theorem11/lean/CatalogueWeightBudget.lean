import CatalogueControllerInduction
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open OuterEntrance
variable {d : ℕ} {I L : Type*} [MeasurableSpace L]
open ORRW.ControllerTriggers
namespace OuterEntrance.Family

/-- Fixed, scale-independent sufficient inequalities for the list-trial
construction. We use the smaller exponent eta d on both scales. -/
structure WeightConstants (f : Family d) where
  c₀ : ℝ
  H : ℝ
  C : ℝ
  c : ℝ
  escape : Option f.g.Tag → ℝ
  factor : Option f.g.Tag → ℝ
  cv : 0 < f.Cv
  c₀pos : 0 < c₀
  H0 : 0 ≤ H
  Cpos : 0 < C
  cpos : 0 < c
  slack : (d*f.g.holes + 4*d*f.g.holes + 2 : ℕ) + (Pstar d+1) + 5 ≤ f.Cv
  large : ∀ a, 2*((⌈4/eta d⌉₊:ℝ)+1) ≤ escape a * Real.sqrt (f.threshold a)
  factor0 : ∀ a, 0 ≤ factor a
  factor1 : ∀ a, factor a ≤ 1
  margin : ∀ a, 3 * (4 / c₀ + 2) ≤ weightedTrialLambda H C c * eta d *
    (factor a * (escape a / 2 * Real.sqrt (f.threshold a)))

variable (f : Family d)

theorem weight_scales (hd : 1 ≤ d) (cv : 0 < f.Cv) :
    ∀ᶠ R : ℕ in atTop, 1 < (R:ℝ) ∧ 2 ≤ f.Cv * Real.log R ∧
      ∀ a : Option f.g.Tag, 1 ≤ (f.scale R a:ℝ) ∧
      eta d * Real.log R ≤ Real.log (f.scale R a) ∧
      3 ≤ f.Cv * (f.scale R a:ℝ)^2 * Real.log (f.scale R a) := by
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ep := eta_pos hd
  filter_upwards [eventually_ge_atTop f.g.Q,
    ring_radius_eventually hd (2*f.g.Q) 1 (by positivity) one_pos,
    logs.eventually_ge_atTop (2/f.Cv), logs.eventually_ge_atTop (3/(f.Cv * eta d))]
    with R big small lg lge
  simp only [Function.comp_apply] at lg lge
  have rp : (1:ℝ) < R := by exact_mod_cast (show 1 < R by have := f.g.q; omega)
  have qp : (0:ℝ) < 2*f.g.Q := by
    have q : (2:ℝ) ≤ f.g.Q := by exact_mod_cast f.g.q
    linarith
  rw [one_mul] at small
  have co := le_of_mul_le_mul_left (small.trans (f.coarse_scale R big)) qp
  refine ⟨rp,by linarith only [(div_le_iff₀ cv).mp lg],?_⟩
  intro a
  have major : (rScale d R:ℝ) ≤ f.scale R a := by
    unfold scale
    split
    · exact le_rfl
    · exact co
  have one := (one_le_rScale hd rp.le).trans major
  have cmp := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans rp) (eta d))
    ((Nat.le_ceil _).trans major)
  rw [Real.log_rpow (zero_lt_one.trans rp)] at cmp
  refine ⟨one,cmp,?_⟩
  have three : 3 ≤ f.Cv * Real.log (f.scale R a) := by
    linarith only [(div_le_iff₀ (mul_pos cv ep)).mp lge, mul_le_mul_of_nonneg_left cmp cv.le]
  exact three.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right cv.le (one_le_pow₀ one)) (Real.log_nonneg one))

set_option maxHeartbeats 1400000 in
/-- The real-scale rounding, logarithm comparisons, cap, sphere grid and
denominator are supplied here. The remaining assertions concern raw flux
and observed trial laws for a common snapped grid. -/
theorem trialInputs_of_weighted_estimates (hd : 1 ≤ d) (b : f.WeightConstants) :
    ∀ᶠ R : ℕ in atTop,
    ∃ n : ℕ, ∃ point : Cell d → Fin n → Cell d,
    (∀ a : Option f.g.Tag, ∀ x z : Cell d, dist z x = 16*(f.scale R a:ℝ) →
        ∃ j, dist (point x j) z ≤ (1/(f.scale R a:ℝ)^2)/2 ∧
          dist (point x j) x = 16*(f.scale R a:ℝ)) ∧
    ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (x : Cell d)
      (P : CoverPolicy T i R N x (f.tests R x))
      (U : Finset (Cell d)), f.Enumerates R x U →
    ∀ (μ : Measure (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L))
      (supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop),
    (∀ a w, f.validTag P a w → (f.test P U a).hit (fun j : U => j.val) w →
      let D := f.test P U a
      let flags := D.finalFlags (fun j : U => j.val) w
      Nonempty (Flux flags D.ell (b.escape a) D.threshold (supports a flags))) →
    (∀ l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2),
      Ready (fun j : U => j.val) (fun j : U => point j.val) (f.test P U) supports b.escape l →
      ListTrials μ (fun j : U => j.val) (fun j : U => point j.val) (f.test P U l.1) l
        (f.extra P l) (visitCap f.Cv R) b.H (b.c₀ * (R:ℝ)^2 / 2) b.C b.c (b.factor l.1)) →
    Nonempty (f.TrialInputs P U μ f.g.holes (2*f.g.holes+2) (2*129^d) (Pstar d+1)) := by
  filter_upwards [f.weight_scales hd b.cv, f.snap_grid hd, f.scales hd 0 le_rfl] with R dt grid sc
  obtain ⟨n,count,point,snap⟩ := grid
  refine ⟨n,point,snap,?_⟩
  intro T i N x P U enum μ supports flux trials
  let B : Budget (Option f.g.Tag) (f.test P U) b.escape :=
    ⟨R,f.Cv,b.c₀,b.H,b.C,b.c,(fun _ => eta d),b.factor,dt.1,b.cv,b.c₀pos,b.H0,
      b.Cpos,b.cpos,dt.2.1,fun a => (dt.2.2 a).1,fun _ => (eta_pos hd).le,
      fun a => (dt.2.2 a).2.1,fun a => (dt.2.2 a).2.2,fun _ => rfl,
      b.factor0,b.factor1,b.margin⟩
  exact f.trialInputs_of_flux P sc U enum μ _ n count point snap supports b.escape B
    rfl b.slack b.large flux trials
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
