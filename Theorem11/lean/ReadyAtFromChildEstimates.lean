import SpliceGreenInduction

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerWindowPredicates
variable {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- The ordinary trace-window probability used in the variance argument, on a real-cell
table. The cutoff is uniform in the row law and start. The proof uses the child policy
estimate and the geometric step bound. -/
theorem readyAt_windows_of_child_estimates {T : Table (Cell d) I L}
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (hd : 1 ≤ d)
    (J : ℝ) (hJ : 0 ≤ J) (step : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ J)
    (K Cv : ℝ) (hK : 0 ≤ K) (hCv : 0 < Cv) :
    ∀ᶠ m : ℕ in atTop, ∀ (ν : Measure (Rows I L)) [IsProbabilityMeasure ν],
      SpliceChildAt T ν m K Cv → ∀ i,
      (words ν m).real {w | ¬∀ b, b+freshH m ≤ m → (7:ℝ)/10 * freshH m ≤
        rc (ReadyAt (pos T i (List.ofFn w)) K m) b (freshH m)} ≤ (m:ℝ)^(-1000:ℝ) := by
  classical
  let P := 2*(1000+(d:ℝ))+1
  let Ccov := latticeCoverConstant e J
  have cc : 0 ≤ Ccov := by unfold Ccov latticeCoverConstant; positivity
  obtain ⟨room,room'⟩ := fresh_exponent_room hd
  filter_upwards [fresh_premise_of_child_policies e lat J hJ step Cv (Pstar d) P hCv room',
    fresh_union_cost d Ccov P cc room, fresh_tiling_scale, fresh_potential_log K hK,
    eventually_ge_atTop 1600] with m cover unionCost tile far big
  intro ν _ child i
  obtain ⟨Cf,hu,hR,hh,hρ,hKc,hp,hM,policy⟩ := child
  let μ := words ν m
  let Bad := freshCentreBad T i K m
  obtain ⟨U,card,sites,each⟩ := cover ν i K Cf hu hR hh hρ hKc hp hM (policy i)
  have fb : 0 < freshB m := by
    have r : 0 < Real.sqrt (m:ℝ)/40 := by positivity
    exact_mod_cast r.trans_le (freshB_ge big)
  have fh : 0 < freshh (freshB m) := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast fb) _)
  have sub : {w : Fin m → Rows I L | ¬∀ b, b+freshH m ≤ m → (7:ℝ)/10 * freshH m ≤ rc (ReadyAt (pos T i (List.ofFn w)) K m) b (freshH m)} ⊆ ⋃ u ∈ U, Bad u := by
    intro w fail
    by_contra ok
    apply fail
    intro b fit
    have tests : ∀ u ∈ (U : Set (Cell d)), OrdinaryTest (RelaxedAt (pos T i (List.ofFn w)) K (freshB m))
        (fun t => pos T i (List.ofFn w) t ∈ Metric.ball u (freshB m:ℝ)) (m+1) (freshh (freshB m)) (3/4) := by
      intro u mem s hit hs
      have good : w ∉ Bad u := fun f => ok (Set.mem_iUnion₂.mpr ⟨u,mem,f⟩)
      exact (Classical.not_not.mp good) s (le_of_lt (by simpa [Metric.mem_ball,dist_eq_norm] using hit)) hs
    exact fresh_window_ready (pos T i (List.ofFn w)) U K m (freshB m) (freshh (freshB m)) (freshH m) (m+1)
      fb fh tile le_rfl far (sites w) tests b (by omega)
  apply (real_mono' μ sub).trans
  exact (fresh_window_failure μ U Bad _ each).trans
    ((mul_le_mul_of_nonneg_right card (by positivity)).trans unionCost)

#print axioms readyAt_windows_of_child_estimates
end ORRW.Theorem11.Coupling
