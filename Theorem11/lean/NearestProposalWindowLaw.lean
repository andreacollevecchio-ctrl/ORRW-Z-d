import EmbeddedNearestProposal

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum
variable {d : ℕ} [NeZero d] {E : Type*} [NormedAddCommGroup E]

/-- Any test decided by the first m ticks has the same probability on the embedded
finite word and on the original stream. The endpoint at tick m is included. -/
theorem embedded_observation_law (e : Zd d →+ E) (inj : Function.Injective e)
    (a : ℝ≥0∞) (ha : a ≤ 1) (m : ℕ) (P : (ℕ → E) → Prop)
    (locality : ∀ Y Z : ℕ → E, (∀ t ≤ m, Y t = Z t) → (P Y ↔ P Z)) :
    (law d a ha).real {ω | P (e ∘ tickPosition ω)} =
      (words (tickLaw Unit (Dir d) a ha) m).real
        {w | P (pos (embeddedDirections e) () (List.ofFn w))} := by
  let U := {w : Fin m → Rows Unit (Dir d) | P (pos (embeddedDirections e) () (List.ofFn w))}
  have same : {ω | P (e ∘ tickPosition ω)} = restr m ⁻¹' U := by
    ext ω
    exact locality _ _ fun t ht => (embedded_prefix_position e inj ω ht).symm
  have mp : MeasurePreserving (restr (d := d) m) (law d a ha) (words (tickLaw Unit (Dir d) a ha) m) :=
    ⟨measurable_pi_lambda _ (fun _ => measurable_pi_apply _),
      ORRW.Theorem11.JumpClock.coordinate_law _ _⟩
  rw [same]
  exact congrArg ENNReal.toReal (mp.measure_preimage (U.to_countable.measurableSet.nullMeasurableSet))

private theorem readyCount_congr (Y Z : ℕ → E) (K : ℝ) (m s h : ℕ)
    (fit : s+h ≤ m) (agree : ∀ t ≤ m, Y t = Z t) :
    rc (ReadyAt Y K m) s h = rc (ReadyAt Z K m) s h := by
  unfold rc
  apply Finset.sum_congr rfl
  intro i hi
  have t : s+i ≤ m := by have := Finset.mem_range.mp hi; omega
  have trace : traceSet Y (s+i) = traceSet Z (s+i) := by
    apply Finset.image_congr
    intro k hk
    exact agree k (by have := Finset.mem_range.mp hk; omega)
  simp only [ReadyAt,trace,agree _ t]

/-- Equality of the full-trace ordinary-window failure probabilities, with holds
and all overlapping complete windows included. -/
theorem embedded_ready_windows (e : Zd d →+ E) (inj : Function.Injective e)
    (a : ℝ≥0∞) (ha : a ≤ 1) (m : ℕ) (K : ℝ) :
    (law d a ha).real {ω | ¬∀ s, s+freshH m ≤ m → (7:ℝ)/10*freshH m ≤
      rc (ReadyAt (e ∘ tickPosition ω) K m) s (freshH m)} =
    (words (tickLaw Unit (Dir d) a ha) m).real {w | ¬∀ s, s+freshH m ≤ m →
      (7:ℝ)/10*freshH m ≤ rc (ReadyAt (pos (embeddedDirections e) () (List.ofFn w)) K m) s (freshH m)} := by
  apply embedded_observation_law e inj a ha m (fun Y => ¬∀ s, s+freshH m ≤ m →
    (7:ℝ)/10*freshH m ≤ rc (ReadyAt Y K m) s (freshH m))
  intro Y Z agree
  apply not_congr
  exact forall_congr' fun s => forall_congr' fun fit => by rw [readyCount_congr Y Z K m s _ fit agree]

/-- The controller's Green estimate gives the finite proposal occupation bound
of the variance theorem with identical constant in these coordinates. -/
theorem embedded_green_sum (e : Zd d →+ Cell d) (inj : Function.Injective e)
    (a : ℝ≥0∞) (ha : a ≤ 1) (G : ℝ) (g0 : 0 ≤ G)
    (bound : ∀ n, GreenBound (embeddedDirections e) a ha G n) (x : Zd d) (N : ℕ) :
    (∑ t ∈ Finset.range N, (law d a ha).real {ω | tickPosition ω t=x}) ≤ G/(1+‖e x‖)^2 := by
  cases N with
  | zero => simp [div_nonneg g0 (sq_nonneg _)]
  | succ n =>
    apply le_trans _ (bound n () (e x) (n+1) le_rfl)
    unfold proposalGreenSum
    apply le_of_eq (Finset.sum_congr rfl ?_)
    intro t ht
    have eq := embedded_observation_law e inj a ha (n+1) (fun Y => Y t=e x)
      (fun Y Z agree => by dsimp only; rw [agree t (Finset.mem_range.mp ht).le])
    simpa only [Function.comp_apply,inj.eq_iff] using eq

#print axioms embedded_observation_law
#print axioms embedded_ready_windows
#print axioms embedded_green_sum
end ORRW.FreshLatticeSymmetry.NN
