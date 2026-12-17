import PolicyOuterWeakBudget
import PolicyOffsetRetryBridge

/-! Exact bad-event formulation of the weak retry estimate, including the
last tick at which comparison is allowed. No change of comparator. -/
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.PolicyRecord ORRW.Theorem11.Occupation ORRW.ParentWindowTiling
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

def weakRetryExcess (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (Tstop : (Fin (N+1+(hScale (R:ℝ)+1)) → Row) → ℕ)
    (region : Set (Cell d))
    (σ : (Fin (N+1+(hScale (R:ℝ)+1)) → Row) → ℕ)
    (w : Fin (N+1+(hScale (R:ℝ)+1)) → Row) (m : ℕ) :
    Set (Fin (N+1+(hScale (R:ℝ)+1)) → Row) :=
  {v | v ∈ stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w} ∧
    ∃ j ≤ m, σ w+j ≤ Tstop v ∧
      (∀ k < j, policyPath T i R N c C P v (σ w+k) ∈ region) ∧
      (m:ℝ)^(0.49:ℝ) < ‖recordedOffset T (policyAt P ((List.ofFn w).take (σ w))).1
        ((List.ofFn v).drop (σ w)) j‖}

/-- Exact reformulation in terms of the excess event rather than an
arbitrary exceptional set D. The clock is still the original clock. -/
theorem policyOffsetRetryWeak_iff_excess [MeasurableSpace L] [Fintype I] [Fintype L]
    [Nonempty L] [MeasurableSingletonClass L] (T : Table (Cell d) I L) (i : I)
    (R N : ℕ) (c : Cell d) (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (ν : Measure Row) [IsProbabilityMeasure ν]
    (Tstop : (Fin (N+1+(hScale (R:ℝ)+1)) → Row) → ℕ) (region : Set (Cell d)) (r : ℕ) :
    PolicyOffsetRetryWeak T i R N c C P ν Tstop region r ↔
    ∀ σ : (Fin (N+1+(hScale (R:ℝ)+1)) → Row) → ℕ,
      occupationStop (fun s w => policyHist R w s) σ →
      ∀ w, σ w < Tstop w → policyPath T i R N c C P w (σ w) ∈ region →
        (words ν (N+1+(hScale (R:ℝ)+1)))
          (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0 →
        ∀ m : ℕ, r^2 ≤ m → m ≤ 4*R^2 →
          (ProbabilityTheory.cond (words ν (N+1+(hScale (R:ℝ)+1)))
            (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w})).real
              (weakRetryExcess T i R N c C P Tstop region σ w m) ≤ (m:ℝ)^(-7:ℝ) := by
  constructor
  · intro weak σ hσ w live start mass m hm hmR
    obtain ⟨D,hD,hclose⟩ := weak σ hσ w live start mass m hm hmR
    let Q := ProbabilityTheory.cond (words ν (N+1+(hScale (R:ℝ)+1)))
      (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w})
    haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure mass
    have incl : weakRetryExcess T i R N c C P Tstop region σ w m ⊆ D := by
      rintro v ⟨hv,j,hj,ht,hr,he⟩
      by_contra h
      exact (not_lt_of_ge (hclose v hv h j hj ht hr)) he
    exact (measureReal_mono (μ := Q) incl).trans hD
  · intro excess σ hσ w live start mass m hm hmR
    refine ⟨weakRetryExcess T i R N c C P Tstop region σ w m,
      excess σ hσ w live start mass m hm hmR, ?_⟩
    intro v hv hn j hj ht hr
    by_contra! h
    exact hn ⟨hv,j,hj,ht,hr,h⟩

/-- A constant deterministic entrance cut is an occupation stopping rule. -/
theorem occupationStop_const {Ω H : Type*} (history : ℕ → Ω → H) (e : ℕ) :
    occupationStop history (fun _ => e) := fun _ _ _ => rfl

/-- Full support of the individual row measures gives positive mass of any
observed atom, since it contains the particular full word. -/
theorem observedAtom_pos_of_row_pos {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] {N : ℕ} (σ : (Fin N → A) → ℕ) (w : Fin N → A)
    (rowpos : ∀ j : Fin N, ν {w j} ≠ 0) :
    (Measure.pi (fun _ : Fin N => ν))
      (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0 := by
  have sub : ({w} : Set (Fin N → A)) ⊆
      stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w} := by simp
  have eq : ({w} : Set (Fin N → A)) = Set.pi Set.univ (fun j => {w j}) := by
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  have hn : (Measure.pi (fun _ : Fin N => ν)) {w} ≠ 0 := by
    rw [eq, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => rowpos j)
  exact ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hn) (measure_mono sub))

end ORRW.Theorem11.Coupling
