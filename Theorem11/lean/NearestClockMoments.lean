import PeriodicNearestGreenTransfer
import HalfIdleClockMoment

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
open private label_uniform labelRow from PeriodicNearestGreenTransfer
open private embedState embedMarks embedded_tick from EmbeddedNearestProposal
variable {d : ℕ} {L K : Type*}
private theorem label_count (S : Table (Cell d) Unit K) (T : Table (Cell d) Unit L)
    (f : L ≃ K) (same : ∀ l, S () (f l) = T () l) (p : List (Rows Unit L)) (z) :
    jumpCount S z (p.map (labelRow f)) = jumpCount T z p := by
  induction p generalizing z with
  | nil => rfl
  | cons r p ih =>
    have one : tick S (labelRow f r) z = tick T r z := by
      obtain ⟨x,⟨⟩,H⟩ := z
      simp [tick,localTick,labelRow,same]
    simp only [List.map_cons,jumpCount,one,ih]

private theorem label_moment [Fintype L] [Fintype K] [Nonempty L] [Nonempty K]
    [MeasurableSpace L] [MeasurableSpace K] [MeasurableSingletonClass L] [MeasurableSingletonClass K]
    (S : Table (Cell d) Unit K) (T : Table (Cell d) Unit L)
    (f : L ≃ K) (same : ∀ l,S () (f l)=T () l) (a : ℝ≥0∞) (ha : a≤1) (n : ℕ) (z : ℝ) :
    clockMoment S a ha n z = clockMoment T a ha n z := by
  have row : MeasurePreserving (labelRow f) (tickLaw Unit L a ha) (tickLaw Unit K a ha) :=
    measurePreserving_pi _ _ fun _ => (label_uniform f).prod (MeasurePreserving.id (PMF.bernoulli a ha).toMeasure)
  let rename := fun (w : Fin n → Rows Unit L) (j : Fin n) => labelRow f (w j)
  have word : MeasurePreserving rename (iid (tickLaw Unit L a ha) n) (iid (tickLaw Unit K a ha) n) :=
    measurePreserving_pi _ _ fun _ => row
  let F := fun w : Fin n → Rows Unit K => (freshCount S () (List.ofFn w)-z)^2
  change (∫ w,F w ∂_) = _
  rw [← word.map_eq,integral_map word.measurable.aemeasurable (measurable_of_countable F).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with w
  have eq : List.ofFn (rename w) = (List.ofFn w).map (labelRow f) := by simp [rename,List.map_ofFn,Function.comp_def]
  simp only [F,freshCount,eq,label_count S T f same]

private theorem embedded_count (e : Zd d →+ Cell d) (inj : Function.Injective e)
    (s : State (Zd d) Unit) (p : List (Rows Unit (Dir d))) :
    jumpCount (embeddedDirections e) (embedState e s) p = jumpCount (latticeTable d) s p := by
  have reflect (s z : State (Zd d) Unit) : vertex (embedState e s)=vertex (embedState e z) ↔ vertex s=vertex z := by
    change (e s.1,s.2.1)=(e z.1,z.2.1) ↔ (s.1,s.2.1)=(z.1,z.2.1)
    simp [inj.eq_iff]
  induction p generalizing s with
  | nil => rfl
  | cons r p ih =>
    by_cases h : vertex s=vertex (tick (latticeTable d) r s) <;>
      simp only [jumpCount,embedded_tick e inj,ih,jump,reflect,h,if_true,if_false]

/-- The clock's centered second moment on the signed integer table is controlled
by the physical periodic table at twice the proposal horizon, with the same
centering. Both relabelling and the spatial embedding preserve all jumps. -/
theorem signed_clockMoment_of_periodic [NeZero d] (e : Zd d →+ Cell d) (inj : Function.Injective e)
    (a : ℝ≥0∞) (ha : a≤1) (k : ℕ) (z : ℝ) :
    let Γ := directionGraph e inj
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    clockMoment (latticeTable d) a ha k z ≤ 2*clockMoment Γ.table a ha (2*k) z := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  obtain ⟨f,same⟩ := periodic_direction_labels e inj
  rw [label_moment Γ.table _ f same]
  have eq : clockMoment (latticeTable d) a ha k z = clockMoment (embeddedDirections e) a ha k z := by
    apply integral_congr_ae
    filter_upwards with w
    have h := embedded_count e inj (0,(),∅) (List.ofFn w)
    simpa [freshCount,embedState,embedMarks] using congrArg (fun t : ℕ => ((t:ℝ)-z)^2) h.symm
  exact eq.le.trans (clockMoment_of_halfIdle (embeddedDirections e) a ha k z)

#print axioms signed_clockMoment_of_periodic
end ORRW.FreshLatticeSymmetry.NN
