import InfiniteGreenVisits

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock
variable {d : ℕ} {I L : Type*}

/-- At the first tick reaching jump number m, the counter equals m exactly. -/
private theorem count_at_inverse (T : Table (Cell d) I L) (i : I) (ω : ℕ → Rows I L)
    (fin : ∀ x : Cell d, {t | (streamVertex T i ω t).1 = x}.Finite) (m : ℕ) :
    let C := fun t => countAt T i (fun k w => w k) t ω
    C (invClock C m) = m := by
  intro C
  have low : (m : ℝ) ≤ C (invClock C m) := Nat.sInf_mem (s := {n : ℕ | (m:ℝ) ≤ C n})
    (countAt_unbounded_of_finite_visits T i ω fin m)
  apply le_antisymm _ low
  cases h : invClock C m with
  | zero => exact (countAt_zero T i _ ω).le.trans (Nat.cast_nonneg m)
  | succ s =>
    have before : C s < m := by
      apply lt_of_not_ge
      intro hit
      have earlier : invClock C m ≤ s := Nat.sInf_le (s := {n : ℕ | (m:ℝ) ≤ C n}) hit
      omega
    let k := jumpCount T (0,i,∅) (List.ofFn fun j : Fin s => ω j)
    have integral : C s = (k:ℝ) := rfl
    have strictly : k < m := by exact_mod_cast (integral ▸ before : (k:ℝ) < m)
    have bound : C s + 1 ≤ m := by rw [integral]; exact_mod_cast strictly
    exact (countAt_step T i _ s ω).trans bound

/-- The fresh genuine-jump Green series on the actual iid stream has the same upper bound
as the proposal Green series. A visit at a tick is charged to at most one jump index. -/
theorem genuineJump_green_of_finite_bounds [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (K : ℝ) (green : ∀ n, GreenBound T a ha K n) (i : I) (x : Cell d) :
    let μ := Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha)
    let C := fun (ω : ℕ → Rows I L) t => countAt T i (fun k w => w k) t ω
    (∑' m : ℕ, μ {ω | (streamVertex T i ω (invClock (C ω) m)).1=x}) ≤ ENNReal.ofReal (K/(1+‖x‖)^2) := by
  intro μ C
  let E (t : ℕ) := {ω : ℕ → Rows I L | (streamVertex T i ω t).1 = x}
  let H (m t : ℕ) := E t ∩ {ω : ℕ → Rows I L | C ω t = m}
  have hitMeas (t : ℕ) : MeasurableSet (E t) := by
    let f := fun w : Fin t → Rows I L => (run T (0,i,∅) (List.ofFn w)).1
    have mf : Measurable f := measurable_of_countable _
    have mr : Measurable (fun (ω : ℕ → Rows I L) (j : Fin t) => ω j) :=
      measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact (mf.comp mr) (measurableSet_singleton x)
  have mh (m t : ℕ) : MeasurableSet (H m t) :=
    (hitMeas t).inter (measurableSet_eq_fun (countAt_measurable T i _ (fun _ => measurable_pi_apply _) t)
      measurable_const)
  have charge (m : ℕ) : μ {ω | (streamVertex T i ω (invClock (C ω) m)).1 = x} ≤ ∑' t, μ (H m t) := by
    apply le_trans (measure_mono_ae (t := ⋃ t, H m t) ?_) (measure_iUnion_le _)
    filter_upwards [stream_finite_cell_visits T a ha K green i] with ω fin visit
    exact mem_iUnion.mpr ⟨invClock (C ω) m,visit,count_at_inverse T i ω fin m⟩
  have once (t : ℕ) : (∑' m, μ (H m t)) ≤ μ (E t) := by
    have disj : Pairwise (fun m l => Disjoint (H m t) (H l t)) := by
      intro m l ne
      apply Set.disjoint_left.mpr
      intro ω hm hl
      exact ne (Nat.cast_injective (hm.2.symm.trans hl.2 : (m:ℝ)=l))
    rw [← measure_iUnion disj (fun m => mh m t)]
    exact measure_mono (iUnion_subset (fun m => inter_subset_left))
  calc
    _ ≤ ∑' m, ∑' t, μ (H m t) := ENNReal.tsum_le_tsum charge
    _ = ∑' t, ∑' m, μ (H m t) := ENNReal.tsum_comm
    _ ≤ ∑' t, μ (E t) := ENNReal.tsum_le_tsum once
    _ ≤ _ := streamGreen_of_finite_bounds T a ha K green i x

/-- The fresh walk from an arbitrary manuscript vertex, using its actual starting
state for both the counter and the recorded cell at the inverse clock. -/
theorem freshJump_green_from_vertex [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (K : ℝ) (green : ∀ n, GreenBound T a ha K n)
    (v : Cell d × I) (x : Cell d) :
    let μ := Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha)
    let prefixRows := fun (ω : ℕ → Rows I L) (t : ℕ) => List.ofFn fun j : Fin t => ω j
    let C := fun ω t => (jumpCount T (v.1,v.2,∅) (prefixRows ω t) : ℝ)
    (∑' m : ℕ, μ {ω | (run T (v.1,v.2,∅) (prefixRows ω (invClock (C ω) m))).1=x}) ≤
      ENNReal.ofReal (K/(1+‖x-v.1‖)^2) := by
  intro μ prefixRows C
  let C₀ := fun (ω : ℕ → Rows I L) t => countAt T v.2 (fun k w => w k) t ω
  have start : (v.1,v.2,(∅ : Marks (Cell d) I)) = translate v.1 (0,v.2,∅) := by simp [translate]
  have clock : C = C₀ := by
    funext ω t
    change (jumpCount T (v.1,v.2,∅) (prefixRows ω t) : ℝ) = _
    rw [start,jumpCount_translate]
    rfl
  rw [clock]
  apply le_trans (le_of_eq ?_) (genuineJump_green_of_finite_bounds T a ha K green v.2 (x-v.1))
  apply tsum_congr
  intro m
  congr 1
  ext ω
  change (run T (v.1,v.2,∅) _).1=x ↔ _
  rw [start,translatedRun]
  change v.1 + (streamVertex T v.2 ω (invClock (C₀ ω) m)).1 = x ↔
    (streamVertex T v.2 ω (invClock (C₀ ω) m)).1=x-v.1
  rw [eq_sub_iff_add_eq,add_comm]

#print axioms freshJump_green_from_vertex
#print axioms genuineJump_green_of_finite_bounds
end ORRW.Theorem11.Coupling
