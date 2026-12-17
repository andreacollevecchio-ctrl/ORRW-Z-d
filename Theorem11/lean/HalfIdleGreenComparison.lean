import HalfIdleProposalLaw

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
variable {G L : Type*} [AddCommGroup G]
private noncomputable def visitsBefore (T : Table G Unit L) (x : G) (s : G × Unit × Marks G Unit) :
    List (Rows Unit L) → ℝ
  | [] => 0
  | r::p => (if s.1=x then 1 else 0) + visitsBefore T x (tick T r s) p

private theorem visits_nonneg (T : Table G Unit L) (x : G) (s) (p) : 0 ≤ visitsBefore T x s p := by
  induction p generalizing s with
  | nil => rfl
  | cons r p ih =>
    exact add_nonneg (by split <;> norm_num) (ih (tick T r s))

private theorem visits_take (T : Table G Unit L) (x : G) (s) (p) (k : ℕ) :
    visitsBefore T x s (p.take k) ≤ visitsBefore T x s p := by
  induction p generalizing s k with
  | nil => simp
  | cons r p ih =>
    cases k with
    | zero => exact visits_nonneg T x s _
    | succ k => exact add_le_add_left (ih (tick T r s) k) _

private theorem gated_visits {A : Type*} (T : Table G Unit L) (x : G) (s) (p : List A)
    (g : A → Bool) (w : A → Rows Unit L) :
    visitsBefore T x s ((p.filter g).map w) ≤
      visitsBefore (halfIdleTable T) x s (p.map fun j => gateRow (g j) (w j)) := by
  induction p generalizing s with
  | nil => exact le_rfl
  | cons j p ih =>
    cases ok : g j with
    | false =>
      simp only [List.filter_cons,ok,List.map_cons,visitsBefore,tick_gate,ok,Bool.false_eq_true,if_false]
      exact (ih s).trans (le_add_of_nonneg_left (show (0:ℝ) ≤ (if s.1=x then 1 else 0) by split <;> norm_num))
    | true =>
      simp only [List.filter_cons_of_pos ok,List.map_cons,visitsBefore,tick_gate,ok,if_true]
      exact add_le_add_left (ih _) _

variable [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
private noncomputable def visitMean (T : Table G Unit L) (x : G) (s) (a : ℝ≥0∞) (ha : a≤1) (n : ℕ) :=
  ∫ w, visitsBefore T x s (List.ofFn w) ∂iid (tickLaw Unit L a ha) n

private theorem fixed_gates_dominate (T : Table G Unit L) (x : G) (s) (a : ℝ≥0∞) (ha : a≤1) {n k : ℕ}
    (g : Fin n → Bool) (enough : k ≤ ((List.finRange n).filter g).length) :
    visitMean T x s a ha k ≤
    ∫ w, visitsBefore (halfIdleTable T) x s (List.ofFn fun j => gateRow (g j) (w j)) ∂iid (tickLaw Unit L a ha) n := by
  let active := (List.finRange n).filter g
  let pick : Fin k ↪ Fin n :=
    ⟨fun j => active.get (Fin.castLE enough j),fun _ _ eq => Fin.castLE_injective enough (((List.nodup_finRange n).filter g).get_inj_iff.mp eq)⟩
  have mp : MeasurePreserving (fun (w : Fin n → Rows Unit L) (j : Fin k) => w (pick j))
      (iid (tickLaw Unit L a ha) n) (iid (tickLaw Unit L a ha) k) := selectRows _ pick
  let cost := fun w : Fin k → Rows Unit L => visitsBefore T x s (List.ofFn w)
  change (∫ w, cost w ∂_) ≤ _
  rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (measurable_of_countable cost).aestronglyMeasurable]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro w
  have take : List.ofFn (fun j : Fin k => w (pick j)) = (active.map w).take k := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_take,List.length_map,Nat.min_eq_left (show k ≤ active.length from enough)]
    · intro j hj hj'
      simp [pick]
  change visitsBefore T x s (List.ofFn (fun j : Fin k => w (pick j))) ≤ _
  rw [take]
  apply (visits_take T x s _ _).trans
  simpa [active,List.finRange] using gated_visits T x s (List.finRange n) g w

private theorem flip_gate_law (n : ℕ) :
    MeasurePreserving (fun g : Fin n → Bool => fun j => !(g j)) (iid fairGate n) (iid fairGate n) := by
  have neg : MeasurePreserving Bool.not fairGate fairGate := by
    have m : Measurable Bool.not := measurable_of_countable _
    refine ⟨m,Measure.ext_of_singleton fun b => ?_⟩
    have pre : Bool.not ⁻¹' {b} = {!b} := by ext c; cases c <;> cases b <;> simp
    rw [Measure.map_apply m (measurableSet_singleton _),pre]
    unfold fairGate
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp only [PMF.uniformOfFintype_apply]
  exact measurePreserving_pi _ _ fun _ => neg

/-- Averaging a fair gate schedule with its complement gives a finite-horizon
comparison. At least one schedule retains k of the first 2k proposals. -/
private theorem visits_compare (T : Table G Unit L) (x : G) (s) (a : ℝ≥0∞) (ha : a≤1) (k : ℕ) :
    visitMean T x s a ha k ≤ 2 * visitMean (halfIdleTable T) x s a ha (2*k) := by
  let n := 2*k
  let cost := fun w : Fin n → Rows Unit (L×Bool) => visitsBefore (halfIdleTable T) x s (List.ofFn w)
  let F := fun g : Fin n → Bool => ∫ w, cost (fun j => gateRow (g j) (w j)) ∂iid (tickLaw Unit L a ha) n
  have pos (g) : 0 ≤ F g := integral_nonneg fun w => visits_nonneg _ _ _ _
  have pair (g : Fin n → Bool) : visitMean T x s a ha k ≤ F g + F (fun j => !g j) := by
    have lengths := List.length_eq_length_filter_add (l := List.finRange n) g
    rw [List.length_finRange] at lengths
    by_cases good : k ≤ ((List.finRange n).filter g).length
    · exact (fixed_gates_dominate T x s a ha g good).trans (le_add_of_nonneg_right (pos _))
    · have other : k ≤ ((List.finRange n).filter (fun j => !g j)).length := by dsimp [n] at *; omega
      exact (fixed_gates_dominate T x s a ha _ other).trans (le_add_of_nonneg_left (pos _))
  have same : (∫ g, F (fun j => !g j) ∂iid fairGate n) = ∫ g,F g ∂iid fairGate n  := by
    have law := (flip_gate_law n).map_eq
    conv_rhs => rw [← law,integral_map (flip_gate_law n).measurable.aemeasurable
      (measurable_of_countable F).aestronglyMeasurable]
  have mean : (∫ g, F g ∂iid fairGate n) = visitMean (halfIdleTable T) x s a ha n := by
    have mp := gate_word_law (L := L) a ha n
    change _ = ∫ w, cost w ∂_
    rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (measurable_of_countable cost).aestronglyMeasurable,
      integral_prod _ Integrable.of_finite]
  have averaged := integral_mono (μ := iid fairGate n) (integrable_const _) Integrable.of_finite pair
  rw [integral_const,measureReal_univ_eq_one,one_smul,integral_add Integrable.of_finite Integrable.of_finite,same,mean] at averaged
  simpa [two_mul,n] using averaged

omit [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem visits_sum (T : Table G Unit L) (x : G) (s) (p : List (Rows Unit L)) :
    visitsBefore T x s p =
      ∑ t ∈ Finset.range p.length, if (run T s (p.take t)).1=x then (1:ℝ) else 0 := by
  induction p generalizing s with
  | nil => simp [visitsBefore]
  | cons r p ih =>
    rw [visitsBefore,ih,List.length_cons,Finset.sum_range_succ']
    simp [run,add_comm]

private theorem visitMean_green {d : ℕ} (T : Table (Cell d) Unit L) (x : Cell d)
    (a : ℝ≥0∞) (ha : a≤1) (n : ℕ) :
    visitMean T x (0,(),∅) a ha (n+1) = proposalGreenSum T () x n (n+1) a ha := by
  let ν := tickLaw Unit L a ha
  unfold visitMean proposalGreenSum
  simp_rw [visits_sum,List.length_ofFn]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro t _
  exact integral_indicator_one (μ := words ν (n+1))
    (s := {w | pos T () (List.ofFn w) t = x}) (Set.to_countable _).measurableSet

/-- A Green estimate for a proposal table with half its labels unused controls
the table with those unused copies erased. All visit times and fresh initial states
agree with the controller's GreenBound convention. -/
theorem greenBound_of_halfIdle {d : ℕ} (T : Table (Cell d) Unit L) (a : ℝ≥0∞) (ha : a≤1)
    (G₀ : ℝ) (n : ℕ) (bound : GreenBound (halfIdleTable T) a ha G₀ (2*n+1)) :
    GreenBound T a ha (2*G₀) n := by
  rintro ⟨⟩ x M hM
  rw [greenSum_prefix T () x (Nat.le_succ n) hM, ← visitMean_green]
  have cmp := visits_compare T x (0,(),∅) a ha (n+1)
  rw [show 2*(n+1)=2*n+1+1 by omega, visitMean_green (halfIdleTable T) x a ha (2*n+1)] at cmp
  calc
    _ ≤ _ := cmp
    _ ≤ 2*(G₀/(1+‖x‖)^2) := mul_le_mul_of_nonneg_left (bound () x _ le_rfl) (by norm_num)
    _ = (2*G₀)/(1+‖x‖)^2 := by ring

#print axioms greenBound_of_halfIdle
end ORRW.Theorem11.Coupling
