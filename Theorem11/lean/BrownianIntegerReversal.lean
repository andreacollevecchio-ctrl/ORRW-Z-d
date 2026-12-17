import GaussianEndpoint
import BrownianTubeProbability
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {Ξ Ψ : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ψ]

/-- The increment law depends only on the absolute time difference and the rate.
Both orientations of the time interval are allowed. -/
theorem increment_law_of_rate_eq (B : OccupationBrownian d Ξ) (C : OccupationBrownian d Ψ)
    (hq : B.rate = C.rate) {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : |t-s| = |b-a|) :
    B.law.map (fun z => B.path t z - B.path s z) =
      C.law.map (fun z => C.path b z - C.path a z) := by
  haveI := B.probability
  haveI := C.probability
  apply ORRW.BrownianPathLaw.measure_ext_of_inner_marginals
  intro u
  have meas : Measurable (fun v : Cell d => ⟪v,u⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  rw [Measure.map_map meas ((B.measurablePath t).sub (B.measurablePath s)),
    Measure.map_map meas ((C.measurablePath b).sub (C.measurablePath a))]
  simp only [Function.comp_def,real_inner_comm u]
  rw [B.gaussian u s t hs ht, C.gaussian u a b ha hb,hq]
  have e : (⟨|t-s|, abs_nonneg _⟩ : ℝ≥0) = ⟨|b-a|, abs_nonneg _⟩ := NNReal.eq he
  rw [e]

theorem unit_law_product (B : OccupationBrownian d Ξ) (n : ℕ) :
    B.law.map (fun z (i : Fin n) => unitInc B i z) =
      Measure.pi (fun i : Fin n => B.law.map (unitInc B i)) := by
  haveI := B.probability
  have hi : iIndepFun (fun i : Fin n => unitInc B i) B.law :=
    B.independent n (fun j : ℕ => (j : ℝ)) (fun _ _ h => Nat.cast_le.mpr h) (by simp)
  have hm : ∀ i : Fin n, Measurable (unitInc B i) := fun i =>
    (B.measurablePath _).sub (B.measurablePath _)
  exact (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hi

theorem integer_path_law_of_rate_eq (B : OccupationBrownian d Ξ) (C : OccupationBrownian d Ψ)
    (hq : B.rate = C.rate) (n : ℕ) :
    B.law.map (fun z (j : Fin (n+1)) => B.path (j.val:ℝ) z) =
      C.law.map (fun z (j : Fin (n+1)) => C.path (j.val:ℝ) z) := by
  have eq : B.law.map (fun z (i : Fin n) => unitInc B i z) =
      C.law.map (fun z (i : Fin n) => unitInc C i z) := by
    rw [unit_law_product,unit_law_product]
    congr 1
    funext i
    exact increment_law_of_rate_eq B C hq (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) rfl
  have h := congrArg (Measure.map (pastMap (d := d) n n)) eq
  have mb : Measurable (fun z (i : Fin n) => unitInc B i z) :=
    measurable_pi_lambda _ fun i => (B.measurablePath _).sub (B.measurablePath _)
  have mc : Measurable (fun z (i : Fin n) => unitInc C i z) :=
    measurable_pi_lambda _ fun i => (C.measurablePath _).sub (C.measurablePath _)
  rw [Measure.map_map (measurable_pastMap n n) mb,Measure.map_map (measurable_pastMap n n) mc] at h
  convert h using 2
  · funext z j
    exact path_eq_sum B n z j.val (by omega)
  · funext z j
    exact path_eq_sum C n z j.val (by omega)

/-- Permuting and reversing the signs preserves the joint law of unit increments. -/
theorem reversed_increments_law (B : OccupationBrownian d Ξ) (n : ℕ) :
    B.law.map (fun z (i : Fin n) => -unitInc B i.rev z) =
      B.law.map (fun z (i : Fin n) => unitInc B i z) := by
  haveI := B.probability
  have hi : iIndepFun (fun i : Fin n => unitInc B i) B.law :=
    B.independent n (fun j : ℕ => (j : ℝ)) (fun _ _ h => Nat.cast_le.mpr h) (by simp)
  have hr : iIndepFun (fun (i : Fin n) z => -unitInc B i.rev z) B.law :=
    (hi.precomp Fin.rev_involutive.injective).comp (fun _ x => -x) (fun _ => measurable_neg)
  have hm : ∀ i : Fin n, Measurable (fun z => -unitInc B i.rev z) := fun i =>
    ((B.measurablePath _).sub (B.measurablePath _)).neg
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hr,unit_law_product]
  congr 1
  funext i
  simp only [unitInc,neg_sub]
  apply increment_law_of_rate_eq B B rfl <;> try positivity
  push_cast
  rw [show (i.rev.val:ℝ) - (i.rev.val + 1) = -1 by ring,add_sub_cancel_left,abs_neg]

/-- Reversal at a deterministic integer time, recentered at the last point. -/
theorem reversal_law (B : OccupationBrownian d Ξ) (n : ℕ) :
    B.law.map (fun b (j : Fin (n + 1)) => B.path ((n - j.val : ℕ) : ℝ) b - B.path (n : ℝ) b) =
      B.law.map (fun b (j : Fin (n + 1)) => B.path (j.val : ℝ) b) := by
  have mr : Measurable (fun z (i : Fin n) => -unitInc B i.rev z) :=
    measurable_pi_lambda _ fun i => ((B.measurablePath _).sub (B.measurablePath _)).neg
  have mf : Measurable (fun z (i : Fin n) => unitInc B i z) :=
    measurable_pi_lambda _ fun i => (B.measurablePath _).sub (B.measurablePath _)
  have h := congrArg (Measure.map (pastMap (d := d) n n)) (reversed_increments_law B n)
  rw [Measure.map_map (measurable_pastMap n n) mr,Measure.map_map (measurable_pastMap n n) mf] at h
  convert h using 2
  · funext z j
    rw [path_eq_sum B n z _ (Nat.sub_le _ _),path_eq_sum B n z n le_rfl,← Finset.sum_sub_distrib]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if i.rev.val < n-j.val then unitInc B i.rev z else 0) -
        (if i.rev.val < n then unitInc B i.rev z else 0) =
      if i.val < j.val then -unitInc B i.rev z else 0
    rw [if_pos i.rev.isLt]
    have e := Fin.val_rev i
    by_cases hi : i.val < j.val
    · rw [if_neg (by omega : ¬i.rev.val < n-j.val),if_pos hi,zero_sub]
    · rw [if_pos (by omega : i.rev.val < n-j.val),if_neg hi,sub_self]
  · funext z j
    exact path_eq_sum B n z j.val (by omega)
end ORRW.Theorem11.Coupling
