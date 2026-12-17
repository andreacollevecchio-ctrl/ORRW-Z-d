import LatticeStoppedProposalLaw
import LatticeJumpVarianceRate
import Mathlib.Probability.IdentDistrib

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11 ORRW.NearestNeighbourVariance
variable {d : ℕ} [NeZero d]

/-- The signed endpoint error when the genuine-jump path is replaced at jump
`i` by a fresh walk using exactly the unread rows. -/
noncomputable def restartError (l : Fin d) (i j : ℕ) (ω : Stream d) : ℝ :=
  W d (i+j) ω l - (W d i ω l + W d j (unread i ω) l)

omit [NeZero d] in
private theorem coord_meas (n : ℕ) (l : Fin d) : Measurable (fun ω => W d n ω l) :=
  (measurable_pi_apply l).comp (measurable_W n)

private theorem coord_lp (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ) (l : Fin d) :
    MemLp (fun ω => W d n ω l) 2 (law d a ha) :=
  MemLp.of_bound (coord_meas n l).aestronglyMeasurable n (Eventually.of_forall fun ω => W_bound n ω l)

private theorem coord_var (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ) (l : Fin d) :
    ProbabilityTheory.variance (fun ω => W d n ω l) (law d a ha) = variance d a ha n l :=
  variance_of_integral_eq_zero (coord_meas n l).aemeasurable (mean_zero (fresh_tickLaw_symm a ha) n l)

omit [NeZero d] in
theorem restartError_meas (l : Fin d) (i j : ℕ) : Measurable (restartError l i j) :=
  (coord_meas (i+j) l).sub ((coord_meas i l).add ((coord_meas j l).comp (measurable_unread i)))

omit [NeZero d] in
theorem restartError_bound (l : Fin d) (i j : ℕ) (ω : Stream d) :
    |restartError l i j ω| ≤ 2*((i+j:ℕ):ℝ) := by
  unfold restartError
  have e := abs_sub (W d (i+j) ω l) (W d i ω l + W d j (unread i ω) l)
  have f := abs_add (W d i ω l) (W d j (unread i ω) l)
  have h := W_bound (i+j) ω l
  push_cast at h ⊢
  linarith [W_bound i ω l,W_bound j (unread i ω) l]

/-- Any coupling with the three correct jump marginals can be used, including
the construction with a separate infinite proposal row for each jump. -/
theorem jump_stddev_of_coupling {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ℝ≥0∞) (ha : a ≤ 1) (l : Fin d) (i j : ℕ) (X U Y : Ω → ℝ)
    (hx : IdentDistrib X (fun ω => W d (i+j) ω l) μ (law d a ha))
    (hu : IdentDistrib U (fun ω => W d i ω l) μ (law d a ha))
    (hy : IdentDistrib Y (fun ω => W d j ω l) μ (law d a ha)) (ind : IndepFun U Y μ) :
    |Real.sqrt (variance d a ha (i+j) l) - Real.sqrt (variance d a ha i l + variance d a ha j l)| ≤
      Real.sqrt (∫ ω, (X ω-(U ω+Y ω))^2 ∂μ) := by
  have h := independentSpliceVariance (hx.symm.memLp_snd (coord_lp a ha (i+j) l))
    (hu.symm.memLp_snd (coord_lp a ha i l)) (hy.symm.memLp_snd (coord_lp a ha j l)) ind
  rwa [hx.variance_eq,hu.variance_eq,hy.variance_eq,coord_var,coord_var,coord_var] at h

/-- This estimate for the genuine-jump second moments has no coupling hypothesis. -/
theorem jump_stddev_difference (a : ℝ≥0∞) (ha : a ≤ 1) (ap : 0<a)
    (l : Fin d) (i j : ℕ) :
    |Real.sqrt (variance d a ha (i+j) l) -
      Real.sqrt (variance d a ha i l + variance d a ha j l)| ≤
        Real.sqrt (∫ ω, (restartError l i j ω)^2 ∂law d a ha) := by
  let P := law d a ha
  let Y := fun ω => W d j ω l
  have yM : Measurable Y := coord_meas j l
  have mp := unread_preserving (d := d) a ha ap i
  have eqLaw : IdentDistrib (Y ∘ unread i) Y P P :=
    ⟨(yM.comp mp.measurable).aemeasurable,yM.aemeasurable,by rw [← Measure.map_map yM mp.measurable,mp.map_eq]⟩
  have measZ : Measurable (fun z : Zd d => (z l : ℝ)) := fun _ _ => (Set.to_countable _).measurableSet
  have ind := (jump_indep_unread (d := d) a ha ap i).comp measZ yM
  have est := independentSpliceVariance (coord_lp a ha (i+j) l) (coord_lp a ha i l)
    (eqLaw.symm.memLp_snd (coord_lp a ha j l)) ind
  rw [eqLaw.variance_eq,coord_var,coord_var,coord_var] at est
  exact est

/-- At total jump horizon `i+j`, a displacement of order `(i+j)^0.06` suffices
outside an event of probability at most `H/(i+j)^2`. -/
def JumpRestartTail (a : ℝ≥0∞) (ha : a ≤ 1) (l : Fin d) (K H : ℝ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
    (law d a ha).real {ω | K*((i+j:ℕ):ℝ)^(0.06:ℝ) < |restartError l i j ω|} ≤
      H/((i+j:ℕ):ℝ)^2

/-- Convert an endpoint error bound outside a rare event into a root mean
square bound on any probability space used for the splice. -/
theorem restart_rms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (err : Ω → ℝ) (mf : Measurable err) (n K H : ℝ) (n1 : 1≤n) (hK : 0≤K) (hH : 0≤H)
    (bound : ∀ ω, |err ω| ≤ 2*n)
    (tail : μ.real {ω | K*n^(0.06:ℝ) < |err ω|} ≤ H/n^2) :
    Real.sqrt (∫ ω,(err ω)^2 ∂μ) ≤ (K+2*Real.sqrt H)*n^(0.06:ℝ) := by
  let s := n^(0.06:ℝ)
  let B := {ω | K*s < |err ω|}
  have np : 0<n := by linarith
  have s1 : 1 ≤ s := Real.one_le_rpow n1 (by norm_num)
  have ms : MeasurableSet B := measurableSet_lt measurable_const mf.abs
  have lp : MemLp err 2 μ := MemLp.of_bound mf.aestronglyMeasurable
    (2*n) (Eventually.of_forall (bound))
  have mom := spliceSecondMoment (μ := μ) (X := err) (Y := fun _ => 0) (lp.sub (memLp_const 0)) B ms (K*s) (2*n)
    (fun ω h => by simpa using (le_of_not_gt h : |err ω| ≤ K*s))
    (fun ω _ => by simpa only [sub_zero] using bound ω)
  simp only [sub_zero] at mom
  have prob : μ.real B ≤ H/n^2 := tail
  have bad : μ.real B * n^2 ≤ H := (le_div_iff₀ (sq_pos_of_pos np)).mp prob
  have mom' : (∫ ω, (err ω)^2 ∂μ) ≤ (K*s)^2 + (2*Real.sqrt H*s)^2 := by
    have hs : 1 ≤ s^2 := by nlinarith [sq_nonneg (s-1)]
    have mul := mul_le_mul_of_nonneg_left hs hH
    rw [mul_one] at mul
    calc
      _ ≤ (K*s)^2 + μ.real B * (2*n)^2 := mom
      _ ≤ (K*s)^2 + 4*H := by linarith only [bad]
      _ ≤ _ := by nlinarith only [mul,show (2*Real.sqrt H*s)^2=4*H*s^2 by rw [mul_pow,mul_pow,Real.sq_sqrt hH]; ring]
  change Real.sqrt _ ≤ (K+2*Real.sqrt H)*s
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  have cross := mul_nonneg (show 0 ≤ K*s by positivity) (show 0 ≤ 2*Real.sqrt H*s by positivity)
  exact mom'.trans (by nlinarith only [cross])

theorem stdRestart_of_tail (a : ℝ≥0∞) (ha : a ≤ 1) (ap : 0<a)
    (l : Fin d) (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) (tail : JumpRestartTail a ha l K H) :
    StdRestart (fun n => variance d a ha n l) (K+2*Real.sqrt H) := by
  intro i j hi hj
  apply (jump_stddev_difference a ha ap l i j).trans
  exact restart_rms _ _ (restartError_meas l i j) _ _ _ (by exact_mod_cast (show 1 ≤ i+j by omega))
    hK hH (restartError_bound l i j) (tail i j hi hj)

/-- One coordinate's probability estimate gives the same scalar variance and
the same error constant on every coordinate. The cutoff and error constant
are chosen before the reinforcement parameter. -/
theorem variance_window_of_jump_tail (l : Fin d) (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ 0 ≤ D ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a → JumpRestartTail a ha l K H →
        ∃ q : ℝ, 0.9/(d:ℝ) ≤ q ∧ q ≤ 1.1/(d:ℝ) ∧ (a=1 → q=1/(d:ℝ)) ∧
          ∀ (n : ℕ) (j : Fin d), 1 ≤ n →
            |variance d a ha n j-n*q| ≤ D*(n:ℝ)^(0.56:ℝ) := by
  obtain ⟨a₀,D,h0,h1,D0,win⟩ := variance_window_of_restart (d := d) (K+2*Real.sqrt H) (by positivity)
  refine ⟨a₀,D,h0,h1,D0,?_⟩
  intro a ha low tail
  have ap : 0<a := lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2⁻¹) (h0.trans low)
  obtain ⟨q,hl,hr,one,rate⟩ := win a ha low l (stdRestart_of_tail a ha ap l K H hK hH tail)
  refine ⟨q,hl,hr,one,?_⟩
  intro n j hn
  have eq : variance d a ha n j = variance d a ha n l := diag_eq (fresh_tickLaw_symm a ha) n l j
  rw [eq]; exact rate n hn

#print axioms jump_stddev_of_coupling
#print axioms jump_stddev_difference
#print axioms stdRestart_of_tail
#print axioms variance_window_of_jump_tail
end ORRW.FreshLatticeSymmetry.NN
