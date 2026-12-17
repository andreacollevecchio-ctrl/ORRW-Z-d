import NearestPeriodicDirectionLabels

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ} {L K : Type*}

private theorem label_uniform (f : L ≃ K) [Fintype L] [Fintype K] [Nonempty L] [Nonempty K]
    [MeasurableSpace L] [MeasurableSpace K] [MeasurableSingletonClass L] [MeasurableSingletonClass K] :
    MeasurePreserving f (PMF.uniformOfFintype L).toMeasure (PMF.uniformOfFintype K).toMeasure := by
  have mf : Measurable f := measurable_of_countable _
  refine ⟨mf,Measure.ext_of_singleton fun k => ?_⟩
  have pre : f ⁻¹' {k} = {f.symm k} := by ext y; exact f.apply_eq_iff_eq_symm_apply
  rw [Measure.map_apply mf (measurableSet_singleton _),pre,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply,Fintype.card_congr f]

private def labelRow (f : L ≃ K) (r : Rows Unit L) : Rows Unit K := fun i => (f (r i).1,(r i).2)

private theorem label_run (S : Table (Cell d) Unit K) (T : Table (Cell d) Unit L)
    (f : L ≃ K) (same : ∀ l, S () (f l) = T () l) (p : List (Rows Unit L)) (z) :
    run S z (p.map (labelRow f)) = run T z p := by
  induction p generalizing z with
  | nil => rfl
  | cons r p ih =>
    have one : tick S (labelRow f r) z = tick T r z := by
      obtain ⟨x,⟨⟩,H⟩ := z
      simp [tick,localTick,labelRow,same]
    change run S (tick S (labelRow f r) z) _ = run T (tick T r z) p
    rw [one,ih]

variable [Fintype L] [Fintype K] [Nonempty L] [Nonempty K] [MeasurableSpace L] [MeasurableSpace K]
  [MeasurableSingletonClass L] [MeasurableSingletonClass K]

/-- Changing the numbering of a uniform label preserves every finite Green sum. -/
theorem green_sum_label_equiv (S : Table (Cell d) Unit K) (T : Table (Cell d) Unit L)
    (f : L ≃ K) (same : ∀ l, S () (f l) = T () l)
    (a : ℝ≥0∞) (ha : a≤1) (x : Cell d) (n M : ℕ) :
    proposalGreenSum S () x n M a ha = proposalGreenSum T () x n M a ha := by
  have row : MeasurePreserving (labelRow f) (tickLaw Unit L a ha) (tickLaw Unit K a ha) :=
    measurePreserving_pi _ _ fun _ => (label_uniform f).prod (MeasurePreserving.id (PMF.bernoulli a ha).toMeasure)
  have word := measurePreserving_pi _ _ fun _ : Fin M => row
  unfold proposalGreenSum
  apply Finset.sum_congr rfl
  intro t _
  let A := {w : Fin M → Rows Unit K | pos S () (List.ofFn w) t = x}
  have pre : (fun (v : Fin M → Rows Unit L) j => labelRow f (v j)) ⁻¹' A =
      {w | pos T () (List.ofFn w) t=x} := by
    ext w
    change (run S (0,(),∅) ((List.ofFn (fun j => labelRow f (w j))).take t)).1=x ↔ _
    rw [show List.ofFn (fun j => labelRow f (w j)) = (List.ofFn w).map (labelRow f) by simp [List.map_ofFn,Function.comp_def],
      ← List.map_take,label_run S T f same]
    rfl
  exact congrArg ENNReal.toReal ((word.measure_preimage (s := A) (A.to_countable.measurableSet.nullMeasurableSet)).symm.trans
    (congrArg (words (tickLaw Unit L a ha) M) pre))

/-- Green bounds on the project's 4d-label periodic graph supply the 2d-label
nearest-neighbour proposal bound, with an explicit doubled horizon and constant. -/
theorem nearest_green_of_periodic [NeZero d] (e : Zd d →+ Cell d) (inj : Function.Injective e)
    (a : ℝ≥0∞) (ha : a≤1) (G : ℝ) (n : ℕ) :
    let Γ := directionGraph e inj
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    GreenBound Γ.table a ha G (2*n+1) → GreenBound (embeddedDirections e) a ha (2*G) n := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  intro green
  obtain ⟨f,same⟩ := periodic_direction_labels e inj
  apply greenBound_of_halfIdle
  rintro ⟨⟩ x M supplied
  rw [← green_sum_label_equiv Γ.table _ f same]
  exact green () x M supplied

/-- The graph is labelled once in the original coordinates. Its original labels
are retained when the controller changes coordinates by W. -/
theorem normalized_green_of_periodic [NeZero d] (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (a : ℝ≥0∞) (ha : a≤1) (G : ℝ) (n : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    GreenBound (changeCoordinates W Γ.table) a ha G (2*n+1) →
      GreenBound (embeddedDirections (normalizedEmbedding W inv)) a ha (2*G) n := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  intro green
  obtain ⟨f,same⟩ := periodic_direction_labels (cellEmbedding d) (cellEmbedding_injective d)
  have coords (p : Dir d × Bool) : changeCoordinates W Γ.table () (f p) =
      halfIdleTable (embeddedDirections (normalizedEmbedding W inv)) () p := by
    unfold changeCoordinates
    rw [show Γ.table () (f p) = _ from same p]
    rcases p with ⟨l,b⟩
    cases b <;> rfl
  apply greenBound_of_halfIdle
  rintro ⟨⟩ x M supplied
  rw [← green_sum_label_equiv _ _ f coords]
  exact green () x M supplied

#print axioms green_sum_label_equiv
#print axioms nearest_green_of_periodic
#print axioms normalized_green_of_periodic
end ORRW.FreshLatticeSymmetry.NN
