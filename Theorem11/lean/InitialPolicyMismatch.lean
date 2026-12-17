import PeriodicCatalogueOccupation
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
open OuterEntrance JumpClock
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Charge only the unread segment, even at a stopping history close to the end. -/
theorem stopped_first_mismatch (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
    {N : ℕ} (σ : (Fin N → Rows I L) → ℕ) (stop : ProposalStoppingRule σ)
    (w : Fin N → Rows I L) (le : σ w ≤ N)
    (posA : (words (tickLaw I L a ha) N)
      (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0)
    (s : St (Cell d) I) (m : ℕ) :
    ∃ D, (cond (words (tickLaw I L a ha) N)
      (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w})).real D ≤
        1-a.toReal^(min m (N-σ w)) ∧
      ∀ v ∉ D, ∀ j ≤ m, σ w+j ≤ N →
        recordedOffset T s ((List.ofFn v).drop (σ w)) j = 0 := by
  let k := min m (N-σ w)
  have fit : σ w+k ≤ N := by unfold k; omega
  let E := {u : Fin k → Rows I L | ∃ t ≤ k, recordedOffset T s (List.ofFn u) t ≠ 0}
  refine ⟨proposalSuffix (σ w) k fit ⁻¹' E,?_,?_⟩
  · have h := fresh_event_conditional (tickLaw I L a ha) σ stop w fit posA E
      (Set.to_countable _).measurableSet
    unfold Measure.real
    rw [h]
    have hp : a^k ≤ 1 := pow_le_one₀ (zero_le _) ha
    simpa [ENNReal.toReal_sub_of_le hp ENNReal.one_ne_top] using
      ENNReal.toReal_mono (show 1-a^k ≠ ⊤ from ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
        (suffix_discrepancy_mass T a ha s k)
  · intro v hv j jm jN
    have jk : j ≤ k := by unfold k; omega
    have eq : recordedOffset T s (List.ofFn (proposalSuffix (σ w) k fit v)) j = 0 :=
      by_contra fun ne => hv ⟨j,jk,ne⟩
    have eqt := congrArg (List.take j) (suffix_take v (σ w) k fit)
    simp only [List.take_take,min_eq_left jk] at eqt
    unfold recordedOffset pos at eq ⊢
    rwa [eqt]

theorem initial_policy_offset (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d)
    (C : Conc (Cell d)) (P : CoverPolicy T i R N c C)
    (a : ℝ≥0∞) (ha : a ≤ 1) (B : ℕ) (bound : 4*R^2 ≤ B)
    (near : 1-a.toReal ≤ 1/(B:ℝ)^201)
    (τ : (Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L) → ℕ)
    (term : ∀ v, τ v ≤ N+2) (region : Set (Cell d)) (r : ℕ) (hr : 1 ≤ r) :
    PolicyOffsetRetry T i R N c C P (tickLaw I L a ha) τ region r := by
  intro σ hσ w live _ mass m lo hi
  obtain ⟨D,hD,ok⟩ := stopped_first_mismatch T a ha σ
    (stoppingRule_of_policyOccupationStop R σ hσ) w (by have := term w; omega) mass
    (policyAt P ((List.ofFn w).take (σ w))).1 m
  refine ⟨D,hD.trans ?_,?_⟩
  · have one : 1 ≤ m := (Nat.one_le_pow 2 r hr).trans lo
    have ar : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
    have bern := one_add_mul_sub_le_pow (a:=a.toReal) (by linarith [ENNReal.toReal_nonneg (a:=a)]) m
    have lt := pow_le_pow_of_le_one (ENNReal.toReal_nonneg (a:=a)) ar
      (min_le_left m (N+1+(hScale (R:ℝ)+1)-σ w))
    have cost := ORRW.ControllerInductionOrder.splice_mismatch one (hi.trans bound) near
    have bigger : 1/(m:ℝ)^200 ≤ (m:ℝ)^(-100:ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ m by exact_mod_cast one) (show -((200:ℕ):ℝ) ≤ -100 by norm_num)
      rwa [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, ← one_div] at h
    linarith only [lt,bern,cost,bigger]
  · intro v _ hv j jm endj _
    rw [ok v hv j jm (by have := term v; omega),norm_zero]
    positivity
end ORRW.Theorem11.Coupling
