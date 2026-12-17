import FreshLatticeJumpSymmetry
import SpliceInitialScales

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal Classical
namespace ORRW.FreshLatticeSymmetry
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.JumpClock ORRW.Theorem11.Coupling
namespace NN
variable {d : ℕ}
abbrev Stream (d : ℕ) := ℕ → Rows Unit (Dir d)
noncomputable abbrev law (d : ℕ) [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) :=
  rowProc (tickLaw Unit (Dir d) a ha)

instance [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) : IsProbabilityMeasure (law d a ha) := by
  unfold law rowProc; infer_instance

def proposalStep (k : ℕ) (ω : Stream d) := ORRW.NearestNeighbourVariance.stepVec (ω k ()).1

private theorem eval_law {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (k : ℕ) : MeasurePreserving (fun ω : ℕ → A => ω k) (Measure.infinitePi (fun _ : ℕ => ν)) ν := by
  refine ⟨measurable_pi_apply _,?_⟩
  ext s ms
  rw [Measure.map_apply (measurable_pi_apply _) ms]
  have eq : (fun ω : ℕ → A => ω k) ⁻¹' s = Set.pi (↑({k} : Finset ℕ)) (fun _ => s) := by ext; simp
  rw [eq,Measure.infinitePi_pi _ (fun _ _ => ms)]
  simp

private theorem rows_indep {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν] :
    iIndepFun (fun k (ω : ℕ → A) => ω k) (Measure.infinitePi (fun _ : ℕ => ν)) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro F s ms
  have eq : (⋂ k ∈ F, (fun ω : ℕ → A => ω k) ⁻¹' s k) = Set.pi (↑F) s := by
    ext; simp [Set.mem_pi]
  rw [eq,Measure.infinitePi_pi _ ms]
  exact Finset.prod_congr rfl fun k hk => ((eval_law ν k).measure_preimage (ms k hk).nullMeasurableSet).symm

private theorem label_law [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) (k : ℕ) :
    MeasurePreserving (fun ω : Stream d => (ω k ()).1) (law d a ha)
      (PMF.uniformOfFintype (Dir d)).toMeasure := by
  let U := (PMF.uniformOfFintype (Dir d)).toMeasure
  let β := (PMF.bernoulli a ha).toMeasure
  have fst : MeasurePreserving Prod.fst (U.prod β) U :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  exact fst.comp ((coordinateLaw (U.prod β) ()).comp (eval_law (tickLaw Unit (Dir d) a ha) k))

/-- The unfiltered direction proposals form a concrete SRW on the same probability space,
for every reinforcement parameter. -/
theorem proposal_srw [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) :
    ORRW.NearestNeighbourVariance.SRWModel (law d a ha) (proposalStep (d := d)) := by
  let U := (PMF.uniformOfFintype (Dir d)).toMeasure
  refine ⟨fun k => (measurable_of_countable (ORRW.NearestNeighbourVariance.stepVec (d := d))).comp
    (label_law a ha k).measurable,?_,?_,?_⟩
  · intro k ω j
    simp only [proposalStep,ORRW.NearestNeighbourVariance.stepVec,Pi.single_apply]
    split_ifs <;> norm_num
  · exact (rows_indep (tickLaw Unit (Dir d) a ha)).comp
      (fun _ r => ORRW.NearestNeighbourVariance.stepVec (r ()).1) (fun _ => measurable_of_countable _)
  · intro k f
    let g := fun p : Dir d => f (ORRW.NearestNeighbourVariance.stepVec p)
    have mp := label_law (d := d) a ha k
    have integral : (∫ ω, f (proposalStep k ω) ∂law d a ha) = ∫ p, g p ∂U := by
      dsimp only [U]
      rw [← mp.map_eq]
      exact (integral_map mp.measurable.aemeasurable (measurable_of_countable g).aestronglyMeasurable).symm
    rw [integral,integral_fintype _ (.of_finite),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    change U.real {p} * g p = _
    have mass : U.real {p} = 1/(2*(d:ℝ)) := by
      rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [PMF.uniformOfFintype_apply,Fintype.card_prod,mul_comm]
    rw [mass]

def passes (d n : ℕ) : Set (Stream d) := {ω | ∀ k < n, (ω k ()).2 = true}

theorem passes_measurable (d n : ℕ) : MeasurableSet (passes d n) := by
  have e : passes d n = ⋂ k : Fin n, {ω : Stream d | (ω k ()).2 = true} := by
    ext ω
    simp only [passes,Set.mem_setOf_eq,Set.mem_iInter]
    exact ⟨fun h k => h k k.isLt,fun h k hk => h ⟨k,hk⟩⟩
  rw [e]
  exact MeasurableSet.iInter fun k => (measurable_snd.comp ((measurable_pi_apply ()).comp
    (measurable_pi_apply (k:ℕ)))) (measurableSet_singleton true)

theorem passes_mass [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ) :
    law d a ha (passes d n) = a^n := by
  let ν := tickLaw Unit (Dir d) a ha
  let E : Set (Rows Unit (Dir d)) := {r | (r ()).2 = true}
  have coin : ν E = a := by
    let U := (PMF.uniformOfFintype (Dir d)).toMeasure
    let β := (PMF.bernoulli a ha).toMeasure
    have snd : MeasurePreserving Prod.snd (U.prod β) β :=
      ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
    have mp := snd.comp (coordinateLaw (U.prod β) ())
    have e := mp.measure_preimage (measurableSet_singleton true).nullMeasurableSet
    change ν E = β {true} at e
    rw [e,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.bernoulli_apply]
    rfl
  have eq : passes d n = Set.pi (↑(range n)) (fun _ => E) := by ext; simp [passes,Set.mem_pi,E]
  change Measure.infinitePi (fun _ : ℕ => ν) _ = _
  rw [eq,Measure.infinitePi_pi _ (fun _ _ => (Set.to_countable E).measurableSet)]
  simp [coin]

private theorem accepted (r : Rows Unit (Dir d)) (s : State (Zd d) Unit) (pass : (r ()).2=true) :
    (tick (latticeTable d) r s).1 = s.1+stepVec (r ()).1 ∧
    jump (vertex s) (vertex (tick (latticeTable d) r s)) = 1 := by
  rcases s with ⟨x,⟨⟩,H⟩
  have pos : (tick (latticeTable d) r (x,(),H)).1 = x+stepVec (r ()).1 := by
    simp [tick,localTick,latticeTable,pass]
  refine ⟨pos,?_⟩
  apply if_neg
  intro e
  have z := congrArg (fun v : Zd d × Unit => v.1) e
  change x=(tick (latticeTable d) r (x,(),H)).1 at z
  rw [pos] at z
  exact stepVec_ne_zero _ (by simpa using z.symm)

private theorem run_pass (s : State (Zd d) Unit) (ω : Stream d) (n : ℕ) (ok : ω ∈ passes d n) :
    (run (latticeTable d) s (prefixRows ω n)).1 = s.1+∑ k ∈ range n, stepVec (ω k ()).1 ∧
    jcAt (latticeTable d) s ω n = n := by
  induction n with
  | zero => simp [prefixRows,run,jcAt,jumpCount]
  | succ n ih =>
    obtain ⟨x,c⟩ := ih (fun k hk => ok k (by omega))
    have h := accepted (ω n) (run (latticeTable d) s (prefixRows ω n)) (ok n (by omega))
    have eq : prefixRows ω (n+1) = prefixRows ω n ++ [ω n] := by simp [prefixRows,List.range_succ]
    constructor
    · rw [eq,Finset.sum_range_succ,← add_assoc,← x]
      simpa [run,List.foldl_append] using h.1
    · change jumpCount _ _ _ = n+1
      rw [eq,jumpCount_append]
      change jcAt _ s ω n + (jump _ _ + 0) = _
      rw [c,h.2,Nat.add_zero]

/-- The two walks agree through the last passing proposal, on the genuine-jump clock. -/
theorem jump_eq_proposals (ω : Stream d) (n : ℕ) (pass : ω ∈ passes d n) :
    W d n ω = ∑ k ∈ range n, proposalStep k ω := by
  let T := latticeTable d
  let s := start0 d
  obtain ⟨pos,card⟩ := run_pass s ω n pass
  have reached : ∃ t, n ≤ jcAt T s ω t := ⟨n,card.ge⟩
  have clock : genTime T s ω n = n := by
    unfold genTime
    apply le_antisymm (Nat.sInf_le (s := {t | n ≤ jcAt T s ω t}) card.ge)
    let t := genTime T s ω n
    exact (genTime_spec reached).1.trans (by simpa [jcAt,prefixRows] using jumpCount_le_length T s (prefixRows ω t))
  funext j
  change ((genState T s ω n).1 j : ℝ) = _
  rw [genState,if_pos reached,clock,pos]
  simp only [s,start0,zero_add,Finset.sum_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  simp [stepVec,proposalStep,ORRW.NearestNeighbourVariance.stepVec,Pi.single_apply]

/-- Finite-horizon variance on the genuine-jump clock. -/
noncomputable def variance (d : ℕ) [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ) (j : Fin d) :=
  ∫ ω, (W d n ω j)^2 ∂law d a ha

/-- Coupling to the unfiltered independent proposals gives an explicit finite-scale error. -/
theorem variance_calibration [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ) (j : Fin d) :
    |variance d a ha n j - n*(1/(d:ℝ))| ≤ (n:ℝ)^2*(1-a.toReal^n) := by
  let P := law d a ha
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (law d a ha))
  let X := fun ω : Stream d => W d n ω j
  let Y := fun ω : Stream d => ∑ k ∈ range n, proposalStep k ω j
  let E := passes d n
  have mE := passes_measurable d n
  have srw := proposal_srw (d := d) a ha
  have mx : Measurable X := (measurable_pi_apply j).comp (measurable_W n)
  have my : Measurable Y := Finset.measurable_sum _ (fun k _ => (measurable_pi_apply j).comp (srw.meas k))
  have bx (ω) : |X ω| ≤ n := W_bound n ω j
  have by' (ω) : |Y ω| ≤ n := calc
    |Y ω| ≤ ∑ k ∈ range n, |proposalStep k ω j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range n, (1:ℝ) := Finset.sum_le_sum fun k _ => srw.bdd k ω j
    _ = n := by simp
  have square_bound {x : ℝ} (h : |x| ≤ n) : x^2 ≤ (n:ℝ)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  have ix : Integrable (fun ω => (X ω)^2) P := ORRW.NearestNeighbourVariance.bdd_int (mx.pow_const 2)
    (fun ω => by rw [abs_of_nonneg (sq_nonneg _)]; exact square_bound (bx ω))
  have iy : Integrable (fun ω => (Y ω)^2) P := ORRW.NearestNeighbourVariance.bdd_int (my.pow_const 2)
    (fun ω => by rw [abs_of_nonneg (sq_nonneg _)]; exact square_bound (by' ω))
  have limit (ω) : |(X ω)^2-(Y ω)^2| ≤ Eᶜ.indicator (fun _ => (n:ℝ)^2) ω := by
    by_cases ok : ω ∈ E
    · have eq : X ω = Y ω := by simpa [X,Y,Finset.sum_apply] using congrFun (jump_eq_proposals ω n ok) j
      simp [eq,Set.indicator_of_not_mem (show ω ∉ Eᶜ from fun h => h ok)]
    · rw [Set.indicator_of_mem (show ω ∈ Eᶜ from ok)]
      exact abs_le.mpr ⟨by linarith [square_bound (by' ω),sq_nonneg (X ω)],
        by linarith [square_bound (bx ω),sq_nonneg (Y ω)]⟩
  have mass : P.real Eᶜ = 1-a.toReal^n := by
    rw [measureReal_compl (μ := P) mE,measureReal_univ_eq_one,measureReal_def]
    change 1-(law d a ha (passes d n)).toReal = _
    rw [passes_mass,ENNReal.toReal_pow]
  change |(∫ ω, (X ω)^2 ∂P)-_| ≤ _
  rw [← ORRW.NearestNeighbourVariance.srw_variance srw j n]
  change |(∫ ω, (X ω)^2 ∂P)-(∫ ω, (Y ω)^2 ∂P)| ≤ _
  rw [← integral_sub ix iy]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ ω, Eᶜ.indicator (fun _ => (n:ℝ)^2) ω ∂P := integral_mono (ix.sub iy).abs
      (integrable_const _ |>.indicator mE.compl) limit
    _ = _ := by rw [integral_indicator_const _ mE.compl,smul_eq_mul,mass,mul_comm]

theorem variance_one [NeZero d] (n : ℕ) (j : Fin d) :
    variance d 1 le_rfl n j = n*(1/(d:ℝ)) := by
  have h := variance_calibration (1:ℝ≥0∞) le_rfl n j
  simpa [sub_eq_zero] using h

#print axioms variance_calibration
#print axioms variance_one

#print axioms proposal_srw
#print axioms jump_eq_proposals
#print axioms passes_mass
end NN
end ORRW.FreshLatticeSymmetry
