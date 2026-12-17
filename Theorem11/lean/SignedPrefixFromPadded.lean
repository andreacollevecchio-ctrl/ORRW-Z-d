import ControllerActiveWindows

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
variable {L : Type*} [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

open private ORRW.Theorem11.Coupling.flip_gate_law from HalfIdleGreenComparison
open private ORRW.Theorem11.Coupling.gateOf ORRW.Theorem11.Coupling.ungate from HalfIdleReadyClock

/-- A bad event on the first k signed proposals is dominated by the padded
bad event with a factor two whenever every sufficiently long retained prefix
carries failure to that event. The factor follows from complementary fair masks. -/
theorem signed_prefix_event_le_padded (a : ℝ≥0∞) (ha : a≤1) (k : ℕ)
    (A : Set (List (Rows Unit L))) (B : Set (List (Rows Unit (L×Bool))))
    (sub : ∀ p : List (Rows Unit (L×Bool)), p.length=2*k → k≤(activeProposals p).length →
      (activeProposals p).take k ∈ A → p ∈ B) :
    (iid (tickLaw Unit L a ha) k).real {w | List.ofFn w ∈ A} ≤
      2*(iid (tickLaw Unit (L×Bool) a ha) (2*k)).real {w | List.ofFn w ∈ B} := by
  let n := 2*k
  let ν := tickLaw Unit L a ha
  let S := {w : Fin k → Rows Unit L | List.ofFn w ∈ A}
  let D := {w : Fin n → Rows Unit (L×Bool) | List.ofFn w ∈ B}
  let cost := D.indicator (fun _ => (1:ℝ))
  let F := fun g : Fin n → Bool => ∫ w, cost (fun j => gateRow (g j) (w j)) ∂iid ν n
  have pos (g) : 0 ≤ F g := integral_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have fixed (g : Fin n → Bool) (enough : k≤((List.finRange n).filter g).length) :
      (iid ν k).real S ≤ F g := by
    let active := (List.finRange n).filter g
    let pick : Fin k ↪ Fin n :=
      ⟨fun j => active.get (Fin.castLE enough j),fun _ _ eq => Fin.castLE_injective enough (((List.nodup_finRange n).filter g).get_inj_iff.mp eq)⟩
    have mp : MeasurePreserving (fun (w : Fin n → Rows Unit L) (j : Fin k) => w (pick j))
        (iid (tickLaw Unit L a ha) n) (iid (tickLaw Unit L a ha) k) := selectRows _ pick
    rw [← integral_indicator_one S.to_countable.measurableSet, ← mp.map_eq,
      integral_map mp.measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro w
    have take : List.ofFn (fun j : Fin k => w (pick j)) = (active.map w).take k := by
      apply List.ext_getElem
      · simp only [List.length_ofFn,List.length_take,List.length_map,Nat.min_eq_left (show k ≤ active.length from enough)]
      · intro j hj hj'
        simp [pick]
    let padded := List.ofFn (fun j => gateRow (g j) (w j))
    have extract : activeProposals padded = active.map w := by
      have asList : padded=(List.finRange n).map (fun j => gateRow (g j) (w j)) := by
        simp [padded,List.finRange,List.map_ofFn,Function.comp_def]
      rw [asList,activeProposals,List.filter_map,List.map_map]
      rfl
    by_cases mem : (fun j => w (pick j)) ∈ S
    · have inA : List.ofFn (fun j => w (pick j)) ∈ A := mem
      rw [take,←extract] at inA
      have inB := sub padded (by simp [padded,n]) (by simpa [extract,active] using enough) inA
      have hd : (fun j => gateRow (g j) (w j)) ∈ D := inB
      simp only [mem,Set.indicator_of_mem,cost,hd,Pi.one_apply,le_refl]
    · simp only [Set.indicator_of_not_mem mem]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have pair (g : Fin n → Bool) : (iid ν k).real S ≤ F g + F (fun j => !g j) := by
    have lengths := List.length_eq_length_filter_add (l := List.finRange n) g
    rw [List.length_finRange] at lengths
    by_cases good : k ≤ ((List.finRange n).filter g).length
    · exact (fixed g good).trans (le_add_of_nonneg_right (pos _))
    · have other : k ≤ ((List.finRange n).filter (fun j => !g j)).length := by dsimp [n] at *; omega
      exact (fixed _ other).trans (le_add_of_nonneg_left (pos _))
  have same : (∫ g, F (fun j => !g j) ∂iid fairGate n) = ∫ g,F g ∂iid fairGate n  := by
    have law := (ORRW.Theorem11.Coupling.flip_gate_law n).map_eq
    conv_rhs => rw [← law,integral_map (ORRW.Theorem11.Coupling.flip_gate_law n).measurable.aemeasurable
      (measurable_of_countable F).aestronglyMeasurable]
  have mean : (∫ g, F g ∂iid fairGate n) = (iid (tickLaw Unit (L×Bool) a ha) n).real D := by
    have mp := gate_word_law (L := L) a ha n
    rw [← integral_indicator_one D.to_countable.measurableSet]
    change _ = ∫ w, cost w ∂_
    rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (measurable_of_countable cost).aestronglyMeasurable,
      integral_prod _ Integrable.of_finite]
  have averaged := integral_mono (μ := iid fairGate n) (integrable_const _) Integrable.of_finite pair
  rw [integral_const,measureReal_univ_eq_one,one_smul,integral_add Integrable.of_finite Integrable.of_finite,same,mean] at averaged
  change (iid ν k).real S ≤ 2*(iid (tickLaw Unit (L×Bool) a ha) n).real D
  rwa [two_mul]

#print axioms signed_prefix_event_le_padded
end ORRW.Theorem11.Coupling
