import HalfIdleReadyClock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Moments.Basic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
variable {A : Type*}

/-- Signed sum on a finite window. At each selected tick the decision sees only
the rows preceding that tick. The first s rows are observed but incur no score. -/
noncomputable def windowScore (pick : List A → Prop) (sign : A → ℝ) (past : List A) (s h : ℕ) :
    List A → ℝ
  | [] => 0
  | r :: rs =>
    if s = 0 then
      if h = 0 then 0 else
        (if pick past then sign r else 0) + windowScore pick sign (past++[r]) 0 (h-1) rs
    else windowScore pick sign (past++[r]) (s-1) h rs

private theorem score_zero (pick : List A → Prop) (sign : A → ℝ) (p : List A) (s : ℕ) (rs : List A) :
    windowScore pick sign p s 0 rs = 0 := by
  induction rs generalizing p s with
  | nil => rfl
  | cons r rs ih => cases s <;> simp [windowScore,ih]

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
private theorem split_integral (ν : Measure A) [IsProbabilityMeasure ν] (n : ℕ) (F : List A → ℝ) :
    (∫ w, F (List.ofFn w) ∂iid ν (n+1)) = ∫ r, ∫ w, F (r::List.ofFn w) ∂iid ν n ∂ν := by
  let g := fun w : Fin (n+1) → A => (w 0,fun i : Fin n => w i.succ)
  have mp : MeasurePreserving g (iid ν (n+1)) (ν.prod (iid ν n)) := by
    convert measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) (0 : Fin (n+1)) using 1
  let cost := fun p : A × (Fin n → A) => F (p.1::List.ofFn p.2)
  calc
    _ = ∫ p, cost p ∂ν.prod (iid ν n) := by
      rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (measurable_of_countable cost).aestronglyMeasurable]
      simp [g,cost,List.ofFn_succ]
    _ = _ := integral_prod cost Integrable.of_finite

private theorem window_mgf (ν : Measure A) [IsProbabilityMeasure ν] (pick : List A → Prop)
    (sign : A → ℝ) (t : ℝ) (one : (∫ r, Real.exp (t*sign r) ∂ν) ≤ Real.exp (t^2/2))
    (n : ℕ) (p : List A) (s h : ℕ) (fit : s+h≤n) :
    (∫ w, Real.exp (t*windowScore pick sign p s h (List.ofFn w)) ∂iid ν n) ≤ Real.exp (h*t^2/2) := by
  induction n generalizing p s h with
  | zero =>
    have hz : h=0 := by omega
    simp [hz,score_zero]
  | succ n ih =>
    cases h with
    | zero => simp [score_zero]
    | succ h =>
      rw [split_integral ν n (fun rs => Real.exp (t*windowScore pick sign p s (h+1) rs))]
      cases s with
      | succ s =>
        simp only [windowScore,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
        exact (integral_mono (μ := ν) Integrable.of_finite (integrable_const _)
          (fun r => ih (p++[r]) s (h+1) (by omega))).trans_eq (by simp)
      | zero =>
        let factor := fun r => Real.exp (t*(if pick p then sign r else 0))
        have step (r : A) : (∫ w, Real.exp (t * windowScore pick sign p 0 (h+1) (r::List.ofFn w)) ∂iid ν n)
            ≤ factor r * Real.exp (h*t^2/2) := by
          simp only [windowScore,if_true,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
            mul_add,Real.exp_add,integral_const_mul]
          exact mul_le_mul_of_nonneg_left (ih _ 0 h (by omega)) (Real.exp_pos _).le
        have localbd : (∫ r, factor r ∂ν) ≤ Real.exp (t^2/2) := by
          by_cases choose : pick p
          · simpa [factor,choose] using one
          · simp [factor,choose]; positivity
        apply (integral_mono Integrable.of_finite Integrable.of_finite step).trans
        rw [integral_mul_const]
        apply (mul_le_mul_of_nonneg_right localbd (Real.exp_pos _).le).trans_eq
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring

/-- One-sided deviation for a history-selected symmetric score. Both the
initial history and the window endpoints are arbitrary. -/
theorem predictable_window_deviation (ν : Measure A) [IsProbabilityMeasure ν] (pick : List A → Prop)
    (sign : A → ℝ) (ε : ℝ) (ep : 0 ≤ ε)
    (one : (∫ r, Real.exp (ε*sign r) ∂ν) ≤ Real.exp (ε^2/2))
    (N s h : ℕ) (fit : s+h ≤ N) (past : List A) :
    (iid ν N).real {w | ε*h ≤ windowScore pick sign past s h (List.ofFn w)} ≤
      Real.exp (-(ε^2)*(h:ℝ)/2) := by
  let X := fun w : Fin N → A => windowScore pick sign past s h (List.ofFn w)
  have mg : mgf X (iid ν N) ε ≤ _ := window_mgf ν pick sign ε one N past s h fit
  apply (measure_ge_le_exp_mul_mgf (μ := iid ν N) (X := X) (ε*h) ep Integrable.of_finite).trans
  apply (mul_le_mul_of_nonneg_left mg (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add]; congr 1; ring

#print axioms predictable_window_deviation
end ORRW.Theorem11.Coupling
