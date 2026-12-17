import PolicyObservedRecord

/-! An actual controller (no intervention at any entry). It departs at each
live state until its budget is exhausted, so its physical prefix can be
constructed by specifying ordinary proposal rows. -/
open scoped Classical
namespace ORRW.PolicyRecord
open ORRW.ChildRestriction ORRW.Theorem11.Occupation
variable {W S : Type*}

noncomputable def greedyLivePolicy (C : ChildTest W S) : (n : ℕ) → (s : S) → ChildPolicy C n s
  | 0, s => .finish (C.enter_refl s)
  | n+1, s =>
    if live : ¬ C.failed s ∧ ¬ C.capped s then
      .depart (C.enter_refl s) live (fun r => greedyLivePolicy C n (C.depart s r))
    else .finish (C.enter_refl s)

/-- Even beyond termination the baseline policyAt follows ordinary departures. -/
theorem greedyLivePolicy_at (C : ChildTest W S) (n : ℕ) (s : S) (p : List W) :
    policyAt (greedyLivePolicy C n s) p = p.foldl C.depart s := by
  induction n generalizing s p with
  | zero => rfl
  | succ n ih =>
    by_cases live : ¬ C.failed s ∧ ¬ C.capped s
    · cases p with
      | nil => simp [greedyLivePolicy, live, policyAt]
      | cons r p => simp [greedyLivePolicy,live,policyAt,List.foldl_cons,ih]
    · simp [greedyLivePolicy,live,policyAt]

/-- The actual finite decision tree has not terminated before any cut
at which all earlier departure states were live. -/
theorem greedyLivePolicy_depth_ge (C : ChildTest W S) (n : ℕ) (s : S)
    (w : Fin n → W) (k : ℕ) (fit : k ≤ n)
    (live : ∀ t < k, ¬ C.failed (((List.ofFn w).take t).foldl C.depart s) ∧
      ¬ C.capped (((List.ofFn w).take t).foldl C.depart s)) :
    k ≤ policyDepth (greedyLivePolicy C n s) w := by
  induction n generalizing s k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have h0 : ¬ C.failed s ∧ ¬ C.capped s := by
        simpa using live 0 (Nat.zero_lt_succ k)
      have htail : ∀ t < k,
          ¬ C.failed (((List.ofFn (Fin.tail w)).take t).foldl C.depart (C.depart s (w 0))) ∧
          ¬ C.capped (((List.ofFn (Fin.tail w)).take t).foldl C.depart (C.depart s (w 0))) := by
        intro t ht
        have h := live (t+1) (by omega)
        rw [List.ofFn_succ, List.take_succ_cons, List.foldl_cons] at h
        exact h
      have h := ih (C.depart s (w 0)) (Fin.tail w) k (by omega) htail
      simpa [greedyLivePolicy,h0,policyDepth] using Nat.succ_le_succ h
end ORRW.PolicyRecord
