import JumpProposalTraceVariance

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal BigOperators
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum
open ORRW.Theorem11.JumpClock
open private ORRW.FreshLatticeSymmetry.NN.measurable_prefixCount from IndependentJumpRows
variable {d : ℕ} [NeZero d]
local instance : MeasurableSpace (JumpWord d) := ⊤
local instance : MeasurableSingletonClass (JumpWord d) := ⟨fun _ => trivial⟩

/-- Charge visits on the genuine-jump clock to visits on the chronological
proposal clock, on the integer lattice and with the same weight at each cell. -/
theorem jump_green_from_proposal_green (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (g : Zd d → ℝ)
    (nonneg : ∀ x, 0≤g x) (green : ∀ x,
      (∑' t : ℕ, (law d a ha) {ω | tickPosition ω t=x}) ≤ ENNReal.ofReal (g x))
    (n : ℕ) (x : Zd d) :
    (∑ t ∈ Finset.range n, (law d a ha).real {ω | Wpos d t ω=x}) ≤ g x := by
  let μ := law d a ha
  let T := latticeTable d
  let s := start0 d
  let E := fun t => {ω : Stream d | tickPosition ω t=x}
  let D := fun m t => E t ∩ {ω : Stream d | jcAt T s ω t=m}
  have meas (t m : ℕ) : MeasurableSet (D m t) := by
    have pos := (measurable_of_countable (fun p : JumpWord d => (run T s p).1)).comp
      (ORRW.FreshLatticeSymmetry.NN.measurable_prefixCount t)
    have count := (measurable_of_countable (fun p : JumpWord d => jumpCount T s p)).comp
      (ORRW.FreshLatticeSymmetry.NN.measurable_prefixCount t)
    exact (pos (measurableSet_singleton x)).inter (count (measurableSet_singleton m))
  have charge (m : ℕ) : μ {ω | Wpos d m ω=x} ≤ ∑' t : ℕ, μ (D m t) := by
    apply le_trans (measure_mono_ae (t := ⋃ t, D m t) ?_) (measure_iUnion_le _)
    filter_upwards [jump_times_finite a ha ap] with ω hit
    intro h
    apply Set.mem_iUnion.mpr
    refine ⟨cut m ω,?_,le_antisymm (jcAt_genTime_le (hit s m)) (genTime_spec (hit s m)).1⟩
    change (genState (latticeTable d) (start0 d) ω m).1 = x at h
    rw [genState,if_pos (hit (start0 d) m)] at h
    exact h
  have once (t : ℕ) : (∑' m : ℕ, μ (D m t)) ≤ μ (E t) := by
    have dis : Pairwise (fun k j => Disjoint (D k t) (D j t)) := fun k j ne =>
      Set.disjoint_left.mpr fun _ hk hj => ne (hk.2.symm.trans hj.2)
    rw [← measure_iUnion dis (meas t)]
    exact measure_mono (iUnion_subset (fun m => inter_subset_left))
  have bd : (∑ t ∈ Finset.range n, μ {ω | Wpos d t ω=x}) ≤ ENNReal.ofReal (g x) := calc
    _ ≤ ∑' t, μ {ω | Wpos d t ω=x} := ENNReal.sum_le_tsum _
    _ ≤ ∑' m, ∑' t, μ (D m t) := ENNReal.tsum_le_tsum charge
    _ = ∑' t, ∑' m, μ (D m t) := ENNReal.tsum_comm
    _ ≤ _ := (ENNReal.tsum_le_tsum once).trans (green x)
  apply (ENNReal.ofReal_le_ofReal_iff (nonneg x)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
  simpa only [ofReal_measureReal (measure_ne_top _ _)] using bd

/-- The uniform variance rate from two proposal-clock estimates alone.
The same site kernel controls fresh expected visits and the ordinary-window trace.
Both estimates refer to the actual nearest-neighbour proposal stream. -/
theorem uniform_tail_of_proposal_windows (C B : ℝ) (hC : 0≤C) (hB : 0≤B) (n₀ : ℕ) :
    UniformJumpTail d (fun a ha =>
      (∀ n, n₀ ≤ n → ∃ g : Zd d → ℝ, (∀ x, 0≤g x) ∧
        (∀ x, (∑' t : ℕ, (law d a ha) {ω | tickPosition ω t=x}) ≤ ENNReal.ofReal (g x)) ∧
        (law d a ha).real {ω | ¬∀ s, s+freshH (3*n)≤3*n →
          (7:ℝ)/10*freshH (3*n) ≤ rc (fun t => (∑ x ∈ jumpTraceCells (tickPosition ω) t,g x) ≤
            C*Real.log n) s (freshH (3*n))} ≤ B/(n:ℝ)^2)) := by
  obtain ⟨start,transfer⟩ := eventually_atTop.1 (jump_trace_from_regular_ticks (d := d))
  obtain ⟨c,D,half,clt,d0,rate⟩ := uniform_tail_of_jump_trace (d := d) C (B+4) hC (by linarith) (max n₀ start)
  let δ := ((1:ℝ)/2)^300
  have δpos : 0<δ := by dsimp [δ]; positivity
  let a₀ := max c (ENNReal.ofReal (1-δ))
  refine ⟨a₀,D,half.trans (le_max_left ..),max_lt clt (ENNReal.ofReal_lt_one.mpr (by linarith)),d0,?_⟩
  intro a ha low input
  have ca : c ≤ a := (le_max_left ..).trans low
  have ap : 0<a := lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2⁻¹) (half.trans ca)
  have threshold := (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ha)).mp
    ((le_max_right ..).trans low)
  have close : 1-a.toReal ≤ δ := by linarith
  apply rate a ha ca
  intro n hn
  obtain ⟨g,g0,green,window⟩ := input n ((le_max_left ..).trans hn)
  refine ⟨g,jump_green_from_proposal_green a ha ap g g0 green n,?_⟩
  apply (transfer n ((le_max_right ..).trans hn) a ha ap close g g0 (C*Real.log n)).trans
  rw [add_div]
  exact add_le_add_right window _

theorem variance_rate_of_proposal_windows (C B : ℝ) (hC : 0≤C) (hB : 0≤B) (n₀ : ℕ) :
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ 0≤D ∧
    ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a →
      (∀ n, n₀ ≤ n → ∃ g : Zd d → ℝ, (∀ x, 0≤g x) ∧
        (∀ x, (∑' t : ℕ, (law d a ha) {ω | tickPosition ω t=x}) ≤ ENNReal.ofReal (g x)) ∧
        (law d a ha).real {ω | ¬∀ s, s+freshH (3*n)≤3*n →
          (7:ℝ)/10*freshH (3*n) ≤ rc (fun t => (∑ x ∈ jumpTraceCells (tickPosition ω) t,g x) ≤
            C*Real.log n) s (freshH (3*n))} ≤ B/(n:ℝ)^2) →
      ∃ q : ℝ, 0.9/d ≤ q ∧ q ≤ 1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        ∀ (n : ℕ) (k : Fin d), 1≤n → |variance d a ha n k - n*q| ≤ D*(n:ℝ)^(0.56:ℝ) :=
  variance_of_uniform_jump_tail (uniform_tail_of_proposal_windows C B hC hB n₀)

#print axioms uniform_tail_of_proposal_windows
#print axioms jump_green_from_proposal_green
#print axioms variance_rate_of_proposal_windows
end ORRW.FreshLatticeSymmetry.NN
