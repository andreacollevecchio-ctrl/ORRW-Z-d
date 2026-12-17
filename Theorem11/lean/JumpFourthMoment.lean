import DirectJumpVariance

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11 ORRW.Theorem11.Coupling ORRW.Theorem11.TypeSynchronization
variable {d : ℕ} [NeZero d]

noncomputable def jumpMoment (a : ℝ≥0∞) (ha : a≤1) (l : Fin d) (n k : ℕ) : ℝ :=
  ∫ ω,(W d n ω l)^k ∂law d a ha

theorem integrable_jump_pow (a : ℝ≥0∞) (ha : a≤1) (l : Fin d) (n k : ℕ) :
    Integrable (fun ω => (W d n ω l)^k) (law d a ha) :=
  ORRW.NearestNeighbourVariance.bdd_int (((measurable_pi_apply l).comp (measurable_W n)).pow_const k)
    (fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (W_bound n ω l) _)

private theorem indep_sum_fourth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (a : ℝ≥0∞) (ha : a≤1) (l : Fin d) (n : ℕ) (U Y : Ω → ℝ)
    (hu : IdentDistrib U (fun ω => W d n ω l) μ (law d a ha))
    (hy : IdentDistrib Y (fun ω => W d n ω l) μ (law d a ha)) (ind : IndepFun U Y μ) :
    (∫ ω,(U ω+Y ω)^4 ∂μ) = 2*jumpMoment a ha l n 4 + 6*(variance d a ha n l)^2 := by
  let p (k : ℕ) (x : ℝ) := x^k
  have pm (k) : Measurable (p k) := measurable_id.pow_const k
  have intU (k) : Integrable (p k ∘ U) μ := (hu.symm.comp (pm k)).integrable_snd (integrable_jump_pow a ha l n k)
  have intY (k) : Integrable (p k ∘ Y) μ := (hy.symm.comp (pm k)).integrable_snd (integrable_jump_pow a ha l n k)
  let Z (i j : ℕ) := (p i ∘ U) * (p j ∘ Y)
  have intZ (i j) : Integrable (Z i j) μ := (ind.comp (pm i) (pm j)).integrable_mul (intU i) (intY j)
  have moment (i j) : (∫ ω,Z i j ω ∂μ) = jumpMoment a ha l n i * jumpMoment a ha l n j := by
    change (∫ ω, ((p i ∘ U) * (p j ∘ Y)) ω ∂μ) = _
    rw [(ind.comp (pm i) (pm j)).integral_mul_of_integrable (intU i) (intY j)]
    exact congrArg₂ (·*·) (hu.comp (pm i)).integral_eq (hy.comp (pm j)).integral_eq
  have eq (ω) : (U ω+Y ω)^4 = (Z 4 0 ω + Z 0 4 ω) + (4*Z 3 1 ω + 4*Z 1 3 ω) + 6*Z 2 2 ω := by
    simp [Z,p,Function.comp_def]; ring
  have ix := (intZ 4 0).add (intZ 0 4)
  have iy := ((intZ 3 1).const_mul 4).add ((intZ 1 3).const_mul 4)
  change Integrable (fun ω => Z 4 0 ω + Z 0 4 ω) μ at ix
  change Integrable (fun ω => 4*Z 3 1 ω + 4*Z 1 3 ω) μ at iy
  have ixy : Integrable (fun ω => (Z 4 0 ω + Z 0 4 ω) + (4*Z 3 1 ω + 4*Z 1 3 ω)) μ := ix.add iy
  simp_rw [eq]
  rw [integral_add ixy ((intZ 2 2).const_mul 6),integral_add ix iy,integral_add (intZ 4 0) (intZ 0 4),
    integral_add ((intZ 3 1).const_mul 4) ((intZ 1 3).const_mul 4)]
  simp_rw [integral_const_mul,moment]
  have m₂ : jumpMoment a ha l n 2=variance d a ha n l := rfl
  have m₀ : jumpMoment a ha l n 0=1 := by simp [jumpMoment]
  have m₁ : jumpMoment a ha l n 1=0 := by
    simpa [jumpMoment] using ORRW.NearestNeighbourVariance.mean_zero (fresh_tickLaw_symm a ha) n l
  rw [m₀,m₁,m₂]; ring

private theorem fourth_perturb (x y : ℝ) : x^4 ≤ 3/2*y^4+14641*(x-y)^4 := by
  have tri : |x| ≤ |y|+|x-y| := by simpa [add_comm] using abs_add_le (x-y) y
  by_cases h : |x-y| ≤ |y|/10
  · have small : |x| ≤ 11/10*|y| := by linarith
    have pow := pow_le_pow_left₀ (abs_nonneg _) small 4
    rw [mul_pow] at pow
    have abs4 (z : ℝ) : |z|^4=z^4 := (show Even 4 by decide).pow_abs z
    rw [abs4,abs4] at pow
    nlinarith [show (0:ℝ)≤y^4 by positivity,show (0:ℝ)≤(x-y)^4 by positivity]
  · have big : |x| ≤ 11*|x-y| := by linarith
    have pow := pow_le_pow_left₀ (abs_nonneg _) big 4
    rw [mul_pow] at pow
    have abs4 (z : ℝ) : |z|^4=z^4 := (show Even 4 by decide).pow_abs z
    rw [abs4,abs4] at pow
    nlinarith [show (0:ℝ)≤y^4 by positivity]

/-- A balanced split contracts the fourth-moment term after division by the
square of the total horizon. -/
theorem jump_fourth_double (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (l : Fin d)
    (K H : ℝ) (hK : 0≤K) (tail : DirectJumpTail a ha l K H) (n : ℕ) (hn : 1≤n) :
    jumpMoment a ha l (n+n) 4 ≤ 3*jumpMoment a ha l n 4 + 9*(variance d a ha n l)^2 +
      14641*(K^4+16*H)*((n+n:ℕ):ℝ)^2 := by
  let m := ((n+n:ℕ):ℝ)
  let μ := jumpRowsLaw d a ha (n+n)
  let X := rowCoord l (n+n)
  let U := rowCoord l n ∘ proposalPrefix (A := JumpRow d) n (Nat.le_add_right n n)
  let Y := rowCoord l n ∘ proposalSuffix (A := JumpRow d) n n le_rfl
  let S := fun v => U v+Y v
  let err := directJumpError l n n
  have m1 : 1 ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ n+n by omega)
  have mp : 0<m := by linarith
  obtain ⟨hx,hu,hy,ind⟩ := directJump_marginals a ha ap l n n
  have ex : (∫ v,(X v)^4 ∂μ) = jumpMoment a ha l (n+n) 4 := (hx.comp (measurable_id.pow_const 4)).integral_eq
  have es : (∫ v,(S v)^4 ∂μ) = 2*jumpMoment a ha l n 4 + 6*(variance d a ha n l)^2 :=
    indep_sum_fourth a ha l n U Y hu hy ind
  have is : Integrable (fun v => (S v)^4) μ := by
    have mU : Measurable U := (measurable_rowCoord l n).comp (show Measurable (proposalPrefix (A := JumpRow d) n (Nat.le_add_right n n)) from measurable_pi_lambda _ fun _ => measurable_pi_apply _)
    have mY : Measurable Y := (measurable_rowCoord l n).comp (show Measurable (proposalSuffix (A := JumpRow d) n n le_rfl) from measurable_pi_lambda _ fun _ => measurable_pi_apply _)
    refine ORRW.NearestNeighbourVariance.bdd_int (c := m^4) ((mU.add mY).pow_const 4) ?_
    · intro v
      have b : |S v| ≤ m := (abs_add ..).trans (by
        dsimp [U,Y,m,Function.comp_def]; push_cast
        linarith [rowCoord_bound l n (proposalPrefix n (Nat.le_add_right n n) v),rowCoord_bound l n (proposalSuffix n n le_rfl v)])
      simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) b 4
  let B := {v | K*m^(0.06:ℝ)< |err v|}
  have ms : MeasurableSet B := measurableSet_lt measurable_const (directJumpError_meas l n n).abs
  let g := fun v => K^4*m^2 + B.indicator (fun _ => (2*m)^4) v
  have ig : Integrable g μ := (integrable_const _).add ((integrable_const _).indicator ms)
  have point (v) : (err v)^4 ≤ g v := by
    have abs4 (z : ℝ) : |z|^4=z^4 := (show Even 4 by decide).pow_abs z
    by_cases bad : v ∈ B
    · have worst := pow_le_pow_left₀ (abs_nonneg _) (directJumpError_bound l n n v) 4
      change |err v|^4 ≤ (2*m)^4 at worst
      rw [abs4] at worst
      simp only [g,Set.indicator_of_mem bad]
      exact worst.trans (le_add_of_nonneg_left (by positivity))
    · have ok : |err v|≤K*m^(0.06:ℝ) := le_of_not_gt bad
      have le : m^(0.06:ℝ) ≤ Real.sqrt m := by
        rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le m1; norm_num
      have pow := pow_le_pow_left₀ (abs_nonneg _) (ok.trans (mul_le_mul_of_nonneg_left le hK)) 4
      rw [abs4,mul_pow,show Real.sqrt m^4=m^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt mp.le]] at pow
      simpa [g,bad] using pow
  have ix : Integrable (fun v => (X v)^4) μ :=
    (hx.symm.comp (measurable_id.pow_const 4)).integrable_snd (integrable_jump_pow a ha l (n+n) 4)
  have cmp := integral_mono ix ((is.const_mul (3/2)).add (ig.const_mul 14641)) (fun v =>
    (fourth_perturb (X v) (S v)).trans (by
      change 3/2*(S v)^4 + 14641*(err v)^4 ≤ _
      exact add_le_add_left (mul_le_mul_of_nonneg_left (point v) (by norm_num)) _))
  change (∫ v,(X v)^4 ∂μ) ≤ ∫ v,3/2*(S v)^4+14641*g v ∂μ at cmp
  rw [ex,integral_add (is.const_mul _) (ig.const_mul _),integral_const_mul,integral_const_mul,es] at cmp
  have gmass : (∫ v,g v ∂μ) = K^4*m^2 + μ.real B*(2*m)^4 := by
    dsimp only [g]; rw [integral_add (integrable_const _) ((integrable_const _).indicator ms),
      integral_const,integral_indicator_const _ ms]
    simp [smul_eq_mul]
  rw [gmass] at cmp
  have prob : μ.real B*m^2 ≤ H := (le_div_iff₀ (sq_pos_of_pos mp)).mp (tail n n hn hn)
  change _ ≤ _ + _ + _*m^2
  nlinarith only [cmp,mul_le_mul_of_nonneg_right prob (sq_nonneg m)]

/-- The normalized dyadic fourth moments are uniformly bounded, including
uniformity in the reinforcement parameter for fixed restart-tail constants. -/
theorem jump_fourth_dyadic (K H : ℝ) (hK : 0≤K) (hH : 0≤H) :
    ∃ B : ℝ, 0≤B ∧ ∀ (a : ℝ≥0∞) (ha : a≤1), 0<a → ∀ l : Fin d,
      DirectJumpTail a ha l K H → ∀ k : ℕ,
        jumpMoment a ha l (2^k) 4 ≤ B*((2^k : ℕ):ℝ)^2 := by
  obtain ⟨A,A0,lin⟩ := linearVarianceBound 1 (K+2*Real.sqrt H) (by norm_num) (by positivity)
  let J := 14641*(K^4+16*H)
  let B := max 1 (9*A^2+4*J)
  have B1 : 1 ≤ B := le_max_left _ _
  refine ⟨B,by linarith,?_⟩
  intro a ha ap l tail
  have line (n : ℕ) (hn : 1≤n) : variance d a ha n l ≤ A*n :=
    lin (fun t => variance d a ha t l) n (fun t => (variance_range a ha t l).1)
      (fun t _ => by simpa using (variance_range a ha t l).2)
      (fun i j hi hj _ => stdRestart_of_directJumpTail a ha ap l K H hK hH tail i j hi hj) n hn le_rfl
  intro k
  induction k with
  | zero =>
    have one : jumpMoment a ha l 1 4 ≤ 1 := by
      have hb (ω) : (W d 1 ω l)^4 ≤ (1:ℝ) := by
        simpa [(show Even 4 by decide).pow_abs] using pow_le_pow_left₀ (abs_nonneg _) (by simpa using W_bound 1 ω l : |W d 1 ω l|≤(1:ℝ)) 4
      simpa [jumpMoment] using integral_mono (integrable_jump_pow a ha l 1 4) (integrable_const (1:ℝ)) hb
    simpa using one.trans B1
  | succ k ih =>
    let n : ℕ := 2^k
    have hn : 1 ≤ n := Nat.one_le_two_pow
    have rec := jump_fourth_double a ha ap l K H hK tail n hn
    have sq := pow_le_pow_left₀ (variance_range a ha n l).1 (line n hn) 2
    have bud := mul_le_mul_of_nonneg_right (show 9*A^2+4*J ≤ B from le_max_right _ _) (sq_nonneg (n:ℝ))
    rw [show (2:ℕ)^(k+1)=n+n by dsimp [n]; rw [pow_succ]; omega]
    change jumpMoment a ha l n 4 ≤ B*(n:ℝ)^2 at ih
    change _ ≤ 3*_ + 9*_ + J*_ at rec
    push_cast at rec ⊢
    nlinarith only [ih,rec,bud,sq]

#print axioms jump_fourth_double
#print axioms jump_fourth_dyadic
end ORRW.FreshLatticeSymmetry.NN
