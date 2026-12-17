import PredictableWindowDeviation

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
variable {A : Type*} {L : Type*}

/-- The fraction of selected ticks is measured before reading the current row. -/
private theorem score_counts (pick : List A → Prop) (gate : A → Bool) (p rs : List A)
    (s h : ℕ) (fit : s+h≤rs.length) :
    windowScore pick (fun r => if gate r then -1 else 1) p s h rs =
      (rc (fun j => pick (p++rs.take j)) s h : ℝ) -
      2*rc (fun j => pick (p++rs.take j) ∧ (rs[j]?).any gate) s h := by
  induction rs generalizing p s h with
  | nil => have h0 : h=0 := by simpa using (show h≤0 by simpa using (Nat.le_add_left h s).trans fit)
           simp [h0,rc,windowScore]
  | cons r rs ih =>
    cases s with
    | succ s =>
      rw [show windowScore pick (fun r => if gate r then -1 else 1) p (s+1) h (r::rs) =
        windowScore pick (fun r => if gate r then -1 else 1) (p++[r]) s h rs by simp [windowScore], ih _ _ _ (by simp at fit; omega)]
      simp only [rc,Nat.succ_add,List.take_succ_cons,List.getElem?_cons_succ,List.append_assoc,List.singleton_append]
    | zero =>
      cases h with
      | zero => simp [windowScore,rc]
      | succ h =>
        simp only [windowScore,if_true,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
        rw [ih _ _ _ (by simp at fit; omega)]
        simp only [rc,Nat.zero_add,Finset.sum_range_succ',List.take_succ_cons,List.getElem?_cons_succ,
          List.take_zero,List.append_nil,List.getElem?_cons_zero,Option.any_some,List.append_assoc,List.singleton_append,
          Nat.cast_add]
        by_cases hp : pick p <;> cases hg : gate r <;> simp [hp,hg] <;> ring

def gatePhase (idle : Bool) (r : Rows Unit (L×Bool)) : Bool :=
  if idle then !(r ()).1.2 else (r ()).1.2

open private ORRW.Theorem11.Coupling.gate_row_law from HalfIdleProposalLaw
private theorem gate_exp [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (a : ℝ≥0∞) (ha : a≤1) (idle : Bool) (t : ℝ) :
    (∫ r, Real.exp (t * (if gatePhase (L := L) idle r then -1 else 1)) ∂tickLaw Unit (L×Bool) a ha) ≤ Real.exp (t^2/2) := by
  let F := fun r : Rows Unit (L×Bool) => Real.exp (t*(if gatePhase idle r then -1 else 1))
  have mp := ORRW.Theorem11.Coupling.gate_row_law (L := L) a ha
  change (∫ r,F r ∂_) ≤ _
  rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (measurable_of_countable F).aestronglyMeasurable,
    integral_prod _ Integrable.of_finite]
  apply le_trans _ (Real.cosh_le_exp_half_sq t)
  simp only [F,gatePhase,gateRow,integral_const,measureReal_univ_eq_one,one_smul]
  unfold fairGate
  rw [PMF.integral_eq_sum,show (Finset.univ : Finset Bool) = {true,false} by decide,
    Finset.sum_insert (by decide),Finset.sum_singleton]
  cases idle <;> simp [PMF.uniformOfFintype_apply,smul_eq_mul,Real.cosh_eq] <;> ring_nf <;> rfl

/-- The probability that the number of active (or idle) selected proposals is
deficient by at least ε h / 2, on one complete window of h padded proposals. -/
theorem fair_gate_selected_tail [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (a : ℝ≥0∞) (ha : a≤1) (pick : List (Rows Unit (L×Bool)) → Prop) (idle : Bool)
    (ε : ℝ) (ep : 0≤ε) (N s h : ℕ) (fit : s+h≤N) :
    (iid (tickLaw Unit (L×Bool) a ha) N).real {w |
      let p := List.ofFn w
      (ε*h ≤ (rc (fun j => pick (p.take j)) s h : ℝ) -
        2*rc (fun j => pick (p.take j) ∧ (p[j]?).any (gatePhase idle)) s h)} ≤
      Real.exp (-(ε^2)*(h:ℝ)/2) := by
  have bd := predictable_window_deviation (tickLaw Unit (L×Bool) a ha) pick
    (fun r => if gatePhase idle r then -1 else 1) ε ep (gate_exp a ha idle ε) N s h fit []
  have eq (w : Fin N → Rows Unit (L×Bool)) := score_counts pick (gatePhase idle) [] (List.ofFn w) s h (by simpa using fit)
  simp only [List.nil_append] at eq
  simpa only [eq] using bd

#print axioms fair_gate_selected_tail
end ORRW.Theorem11.Coupling
