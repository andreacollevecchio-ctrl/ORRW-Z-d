import PeriodicGreenBrownianRealization
import MarkedReturnBound

/-! # Domination of finite proposal path laws with initially marked edges

For a fixed nonnegative observable of the vertex path, each extra initial edge
costs at most one factor a⁻¹. At the first proposal of this edge the marked
walk takes the true-coin transition for both coin values. After that crossing,
the two mark sets agree. On other proposals the extra edge is transported.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock

variable {G I L : Type*} [AddCommGroup G]
local notation "S" => G × I × Marks G I
local notation "V" => G × I
local notation "Row" => Rows I L

/-- Chronological proposal vertices after the respective ticks, including holds. -/
noncomputable def proposalVertices (T : Table G I L) (s : S) : List Row → List V
  | [] => []
  | r :: rs => let y := tick T r s
               vertex y :: proposalVertices T y rs

variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

private noncomputable def traceMean (T : Table G I L) (ν : Measure Row) (s : S) (n : ℕ)
    (f : List V → ℝ) := ∫ w : Fin n → Row, f (proposalVertices T s (List.ofFn w)) ∂words ν n

omit [Fintype I] [Fintype L] [Nonempty L] [MeasurableSingletonClass L] in
private theorem traceMean_nonneg (T : Table G I L) (ν : Measure Row) (s : S) (n : ℕ)
    {f : List V → ℝ} (hf : ∀ v, 0 ≤ f v) : 0 ≤ traceMean T ν s n f :=
  integral_nonneg fun _ => hf _

private noncomputable def afterStep (T : Table G I L) (ν : Measure Row) (n : ℕ)
    (f : List V → ℝ) (s : S) := traceMean T ν s n (fun v => f (vertex s :: v))


private theorem traceMean_succ (T : Table G I L) (a : ℝ≥0∞) (ha : a ≤ 1) (s : S) (n : ℕ)
    (f : List V → ℝ) :
    let ν := tickLaw I L a ha
    let cost := afterStep T ν n f
    traceMean T ν s (n+1) f = ∫ l,
      a.toReal * cost (tick T (fun _ => (l,true)) s) +
      (1-a.toReal) * cost (tick T (fun _ => (l,false)) s) ∂(PMF.uniformOfFintype L).toMeasure := by
  intro ν cost
  let P := (PMF.uniformOfFintype L).toMeasure
  let Q := (PMF.bernoulli a ha).toMeasure
  let step (r : Row × (Fin n → Row)) := f (proposalVertices T s (r.1 :: List.ofFn r.2))
  let F (z : L × Bool) := cost (tick T (fun _ => z) s)
  have split : MeasurePreserving (fun w : Fin (n+1) → Row => (w 0,fun j : Fin n => w j.succ))
      (words ν (n+1)) (ν.prod (words ν n)) := by
    convert measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) (0 : Fin (n+1)) using 1
  have row : MeasurePreserving (fun r : Row => r s.2.1) ν (P.prod Q) := coordinateLaw _ _
  calc
    _ = ∫ z, step z ∂ν.prod (words ν n) := by
      rw [← split.map_eq, integral_map split.measurable.aemeasurable
        (measurable_of_countable step).aestronglyMeasurable]
      unfold traceMean
      apply integral_congr_ae
      filter_upwards with w
      simp [step,List.ofFn_succ]
    _ = ∫ r, F (r s.2.1) ∂ν := by
      rw [integral_prod step Integrable.of_finite]
      rfl
    _ = ∫ z, F z ∂P.prod Q := by
      rw [← row.map_eq, integral_map row.measurable.aemeasurable
        (measurable_of_countable F).aestronglyMeasurable]
    _ = _ := by
      rw [integral_prod F Integrable.of_finite]
      apply integral_congr_ae
      filter_upwards with l
      dsimp only [Q]
      rw [PMF.integral_eq_sum, show (Finset.univ : Finset Bool) = {true,false} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [PMF.bernoulli_apply, Bool.cond_true, Bool.cond_false, smul_eq_mul,
        ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top, ENNReal.toReal_one,F]

private theorem traceMean_insert (T : Table G I L) (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ)
    (x : G) (i : I) (H : Marks G I) (e : Sym2 V) (f : List V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    let ν := tickLaw I L a ha
    a.toReal * traceMean T ν (x,i,insert e H) n f ≤ traceMean T ν (x,i,H) n f := by
  let ν := tickLaw I L a ha
  have a0 := ENNReal.toReal_nonneg (a := a)
  have a1 : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  intro ν'
  change a.toReal * traceMean T ν _ n f ≤ traceMean T ν _ n f
  induction n generalizing x i H e f with
  | zero =>
    simpa [traceMean,proposalVertices] using mul_le_of_le_one_left (hf []) a1
  | succ n ih =>
    let cost := afterStep T ν n f
    have pos (s : S) : 0 ≤ cost s := traceMean_nonneg T ν s n (fun v => hf _)
    have small (x : G) (i : I) (H : Marks G I) (e : Sym2 V) :
        a.toReal * cost (x,i,insert e H) ≤ cost (x,i,H) :=
      ih x i H e _ (fun v => hf ((x,i)::v))
    rw [traceMean_succ T a ha, traceMean_succ T a ha, ← integral_const_mul]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro l
    change a.toReal * (a.toReal * cost _ + (1-a.toReal) * cost _) ≤
      a.toReal * cost _ + (1-a.toReal) * cost _
    have combine {p q r s : ℝ} (one : a.toReal*p ≤ r) (two : a.toReal*q ≤ s) :
        a.toReal*(a.toReal*p+(1-a.toReal)*q) ≤ a.toReal*r+(1-a.toReal)*s := by
      nlinarith only [mul_le_mul_of_nonneg_left one a0, mul_le_mul_of_nonneg_left two (sub_nonneg.mpr a1)]
    cases table : T i l with
    | none =>
      simpa [tick,localTick,table] using combine (small x i H e) (small x i H e)
    | some y =>
      rcases y with ⟨g,j⟩
      let edge : Sym2 V := s((0,i),(g,j))
      let shift := Sym2.map (fun v : V => (v.1-g,v.2))
      let crossed := (insert edge H).image shift
      by_cases same : edge = e
      · subst e
        have spend : a.toReal * (a.toReal*cost (x+g,j,crossed) +
            (1-a.toReal)*cost (x+g,j,crossed)) = a.toReal*cost (x+g,j,crossed) := by ring
        by_cases old : edge ∈ H
        · have drop : insert edge H = H := Finset.insert_eq_of_mem old
          have bound := spend.le.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr a1) (pos (x+g,j,crossed))))
          simp only [crossed,drop] at bound
          rw [drop]
          dsimp only [edge] at old
          simpa [tick,localTick,table,shift,old] using bound
        · dsimp only [edge] at old
          simpa [tick,localTick,table,edge,crossed,shift,old] using
            spend.le.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr a1) (pos (x,i,H))))
      · have transCost := small (x+g) j crossed (shift e)
        dsimp only [edge] at same
        by_cases old : s((0,i),(g,j)) ∈ H
        · have equal : insert edge H = H := Finset.insert_eq_of_mem old
          simp only [crossed,equal] at transCost
          simpa [tick,localTick,table,old,edge,shift,Finset.insert_comm] using combine transCost transCost
        · simpa [tick,localTick,table,old,same,edge,crossed,shift,Finset.insert_comm] using
            combine transCost (small x i H e)

/-- Uniform finite-path domination for nonnegative tests, including tests of
the entire vertex history. The exponent is the number of initial edges. -/
theorem finite_mark_path_domination (T : Table G I L) (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ)
    (v : V) (H : Marks G I) (f : List V → ℝ) (hf : ∀ path, 0 ≤ f path) :
    let ν := tickLaw I L a ha
    a.toReal^H.card * (∫ w : Fin n → Row, f (proposalVertices T (v.1,v.2,H) (List.ofFn w)) ∂words ν n)
      ≤ ∫ w : Fin n → Row, f (proposalVertices T (v.1,v.2,∅) (List.ofFn w)) ∂words ν n := by
  intro ν
  change a.toReal^H.card * traceMean T ν (v.1,v.2,H) n f ≤ traceMean T ν (v.1,v.2,∅) n f
  induction H using Finset.induction_on with
  | empty => simp
  | @insert e H fresh ih =>
    rw [Finset.card_insert_of_not_mem fresh, pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (traceMean_insert T a ha n v.1 v.2 H e f hf) (by positivity)).trans ih

omit [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem last_vertex (T : Table G I L) (s : S) (rows : List Row) :
    (proposalVertices T s rows).getLastD (vertex s) = vertex (run T s rows) := by
  induction rows generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simpa only [proposalVertices,List.getLastD_cons] using ih (tick T r s)

theorem finite_mark_endpoint_domination (T : Table G I L) (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ)
    (v : V) (H : Marks G I) (x : G) :
    let μ := words (tickLaw I L a ha) n
    a.toReal^H.card * μ.real {w | (run T (v.1,v.2,H) (List.ofFn w)).1 = x} ≤
      μ.real {w | (run T (v.1,v.2,∅) (List.ofFn w)).1 = x} := by
  classical
  intro μ
  let f := fun path : List V => if (path.getLastD v).1 = x then (1:ℝ) else 0
  have comparison := finite_mark_path_domination T a ha n v H f (fun path => by dsimp [f]; positivity)
  have eval (F : Marks G I) :
      (∫ w : Fin n → Row, f (proposalVertices T (v.1,v.2,F) (List.ofFn w)) ∂μ) =
        μ.real {w | (run T (v.1,v.2,F) (List.ofFn w)).1 = x} := by
    let event := {w : Fin n → Row | (run T (v.1,v.2,F) (List.ofFn w)).1 = x}
    have id (w : Fin n → Row) : f (proposalVertices T (v.1,v.2,F) (List.ofFn w)) =
        event.indicator (fun _ => (1:ℝ)) w := by
      have := last_vertex T (v.1,v.2,F) (List.ofFn w)
      simpa only [f,Set.indicator_apply,event,Set.mem_setOf_eq,
        show vertex (v.1,v.2,F) = v from Prod.mk.eta] using
        congrArg (fun z : V => if z.1=x then (1:ℝ) else 0) this
    simp_rw [id]
    rw [integral_indicator (Set.to_countable _).measurableSet]
    simp [event,Measure.real]
  exact (by simpa only [← eval] using comparison)

#print axioms finite_mark_path_domination
#print axioms finite_mark_endpoint_domination
end ORRW.Theorem11.Coupling
