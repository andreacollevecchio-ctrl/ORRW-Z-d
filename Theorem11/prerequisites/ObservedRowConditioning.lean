import ObservedRowController

/-! Conditioning on the auxiliary data and exterior proposal stream for a controller
that can inspect every consumed row, including the exit row. The test uses the existing
child policy type: each admissible exterior transition carries a witness for the
controller's state and row histories. The induced policy selects its decisions from
observed rows. The product law and the Fubini bound are those of Task 41. -/

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators Classical ENNReal
namespace ORRW.ObservedRowController.Conditioning
open ORRW.ChildRestriction ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Occupation ORRW.Theorem11.Coupling

variable {G I L Ξ : Type*} [AddCommGroup G]

/-- In the entry relation the auxiliary witness also carries the row history.
The driven walk itself supplies that history at each actual controller call. -/
def entrySetup (M : SetupR G I L Ξ) : Setup G I L (Ξ × List (Rows I L)) where
  T := M.T
  child := M.child
  parent := M.parent
  sub := M.sub
  pc := fun p h z => M.pc p.1 h p.2 z
  pc_mem := fun p h z => M.pc_mem p.1 h p.2 z
  pc_marked := fun p h z => M.pc_marked p.1 h p.2 z

section Record
variable (M : SetupR G I L Ξ) (ξ : Ξ) (inS outS : ℕ → Rows I L)
noncomputable def visitsR (s₀ : St G I) (t : ℕ) : ℕ :=
  ((range t).filter fun s => (driveR M ξ inS outS s₀ s).s.1 ∈ M.child).card

theorem visits_succR (s₀ : St G I) (t : ℕ) :
    visitsR M ξ inS outS s₀ (t + 1) = visitsR M ξ inS outS s₀ t +
      (if (driveR M ξ inS outS s₀ t).s.1 ∈ M.child then 1 else 0) := by
  unfold visitsR
  rw [Finset.range_succ, Finset.filter_insert]
  by_cases h : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child
  · rw [if_pos h, if_pos h, Finset.card_insert_of_not_mem (by simp)]
  · rw [if_neg h, if_neg h]
    rfl

/-- The `j`-th child departure uses the array `inS j`: the interior counter is the number of earlier
child ticks. -/
theorem kin_eqR (s₀ : St G I) (t : ℕ) :
    (driveR M ξ inS outS s₀ t).kin = visitsR M ξ inS outS s₀ t := by
  induction t with
  | zero => simp [driveR, visitsR]
  | succ t ih =>
    rw [visits_succR, ← ih, driveR_succ]
    unfold stepDR
    by_cases h : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child <;> simp [h]

/-- **The parent state at the `j`-th child departure depends only on the observed past**: the
auxiliary data, the exterior stream and the interior arrays `0, …, j-1`. -/
theorem drive_congrR (s₀ : St G I) (inS' : ℕ → Rows I L) (j : ℕ) (hin : ∀ k < j, inS k = inS' k) :
    ∀ t, visitsR M ξ inS outS s₀ t ≤ j →
      driveR M ξ inS outS s₀ t = driveR M ξ inS' outS s₀ t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hv
    rw [visits_succR] at hv
    have hv' : visitsR M ξ inS outS s₀ t ≤ j := le_trans (Nat.le_add_right _ _) hv
    have ih' := ih hv'
    rw [driveR_succ, driveR_succ, ← ih']
    unfold stepDR
    by_cases h : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child
    · have hk : (driveR M ξ inS outS s₀ t).kin < j := by
        rw [kin_eqR]
        rw [if_pos h] at hv
        omega
      rw [if_pos h, if_pos h, hin _ hk]
    · rw [if_neg h, if_neg h]

/-! ## 3. Exterior excursions, entry, initial approach, final absence -/

theorem Ext_stepR (s₀ : St G I) (t : ℕ) (h : (driveR M ξ inS outS s₀ t).s.1 ∉ M.child) :
    Ext (entrySetup M) (driveR M ξ inS outS s₀ t).s (driveR M ξ inS outS s₀ (t + 1)).s := by
  rw [driveR_succ]
  unfold stepDR
  rw [if_neg h]
  by_cases hp : (tick M.T (outS (driveR M ξ inS outS s₀ t).kout) (driveR M ξ inS outS s₀ t).s).1 ∈ M.parent
  · simp only [if_pos hp]
    exact Ext.tickIn h hp
  · simp only [if_neg hp]
    exact Ext.ctrl (ξ,_) _ h hp

/-- The exterior chain between two ticks at which the record is outside the child. -/
theorem ext_chainR (s₀ : St G I) (a b : ℕ) (hab : a ≤ b)
    (hout : ∀ s, a ≤ s → s < b → (driveR M ξ inS outS s₀ s).s.1 ∉ M.child) :
    Relation.ReflTransGen (Ext (entrySetup M)) (driveR M ξ inS outS s₀ a).s (driveR M ξ inS outS s₀ b).s := by
  induction b, hab using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ b hab ih =>
    exact (ih (fun s h1 h2 => hout s h1 (by omega))).tail
      (Ext_stepR M ξ inS outS s₀ b (hout b hab (by omega)))

/-- **Initial approach.**  If the start is outside the child and `t₀` is the first tick at a child
site, the first interior state is reached from the start by exterior steps. -/
theorem initial_approachR (s₀ : St G I) (t₀ : ℕ)
    (hout : ∀ s, s < t₀ → (driveR M ξ inS outS s₀ s).s.1 ∉ M.child) :
    Relation.ReflTransGen (Ext (entrySetup M)) s₀ (driveR M ξ inS outS s₀ t₀).s :=
  ext_chainR M ξ inS outS s₀ 0 t₀ (Nat.zero_le _) (fun s _ h => hout s h)

/-- The interior states strictly before tick `t`. -/
theorem interiorBefore_succR (s₀ : St G I) (t : ℕ) :
    interiorBeforeR M ξ inS outS s₀ (t + 1) = interiorBeforeR M ξ inS outS s₀ t ++
      (if (driveR M ξ inS outS s₀ t).s.1 ∈ M.child then [(driveR M ξ inS outS s₀ t).s] else []) := by
  unfold interiorBeforeR
  rw [List.range_succ, List.map_append, List.filter_append]
  by_cases h : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child <;> simp [h]

theorem interiorBefore_eq_of_outR (s₀ : St G I) (a b : ℕ) (hab : a ≤ b)
    (hout : ∀ s, a ≤ s → s < b → (driveR M ξ inS outS s₀ s).s.1 ∉ M.child) :
    interiorBeforeR M ξ inS outS s₀ b = interiorBeforeR M ξ inS outS s₀ a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [interiorBefore_succR, if_neg (hout b hab (by omega)), List.append_nil,
      ih (fun s h1 h2 => hout s h1 (by omega))]

/-- The child state and the interior record accumulated before tick t. -/
noncomputable def csR (s₀ : St G I) (t : ℕ) : CRec G I :=
  ((driveR M ξ inS outS s₀ t).s, interiorBeforeR M ξ inS outS s₀ t)

/-- **Admissible entry between consecutive child visits.**  Let `t < t'` be child ticks with no child
tick in between.  If the pending state after the departure at `t` is not terminal, the record at `t'`
is an admissible entry from it, using only exterior steps and the parent controller. -/
theorem restricted_enterR (s₀ : St G I) (failed capped : CRec G I → Prop) (t t' : ℕ) (htt : t < t')
    (hc : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child)
    (hc' : (driveR M ξ inS outS s₀ t').s.1 ∈ M.child)
    (hmid : ∀ s, t < s → s < t' → (driveR M ξ inS outS s₀ s).s.1 ∉ M.child) :
    center (entrySetup M) failed capped
      (cdepart M.T (csR M ξ inS outS s₀ t) (inS (driveR M ξ inS outS s₀ t).kin))
      (csR M ξ inS outS s₀ t') ∨
    failed (cdepart M.T (csR M ξ inS outS s₀ t) (inS (driveR M ξ inS outS s₀ t).kin)) ∨
    capped (cdepart M.T (csR M ξ inS outS s₀ t) (inS (driveR M ξ inS outS s₀ t).kin)) := by
  by_cases hf : failed (cdepart M.T (csR M ξ inS outS s₀ t) (inS (driveR M ξ inS outS s₀ t).kin))
  · exact Or.inr (Or.inl hf)
  by_cases hcap : capped (cdepart M.T (csR M ξ inS outS s₀ t) (inS (driveR M ξ inS outS s₀ t).kin))
  · exact Or.inr (Or.inr hcap)
  refine Or.inl ?_
  have hstep : (driveR M ξ inS outS s₀ (t + 1)).s =
      if (tick M.T (inS (driveR M ξ inS outS s₀ t).kin) (driveR M ξ inS outS s₀ t).s).1 ∈ M.parent
      then tick M.T (inS (driveR M ξ inS outS s₀ t).kin) (driveR M ξ inS outS s₀ t).s
      else M.pc ξ ((driveR M ξ inS outS s₀ t).hist ++ [(driveR M ξ inS outS s₀ t).s])
        ((driveR M ξ inS outS s₀ t).rows ++ [inS (driveR M ξ inS outS s₀ t).kin])
        (tick M.T (inS (driveR M ξ inS outS s₀ t).kin) (driveR M ξ inS outS s₀ t).s) := by
    rw [driveR_succ]
    unfold stepDR
    rw [if_pos hc]
  have hpast : interiorBeforeR M ξ inS outS s₀ t' = interiorBeforeR M ξ inS outS s₀ t ++
      [(driveR M ξ inS outS s₀ t).s] := by
    rw [interiorBefore_eq_of_outR M ξ inS outS s₀ (t + 1) t' htt
      (fun s h1 h2 => hmid s (by omega) h2), interiorBefore_succR, if_pos hc]
  have hchain := ext_chainR M ξ inS outS s₀ (t + 1) t' htt
    (fun s h1 h2 => hmid s (by omega) h2)
  have hq : cdepart M.T (csR M ξ inS outS s₀ t) (inS (driveR M ξ inS outS s₀ t).kin) =
      (tick M.T (inS (driveR M ξ inS outS s₀ t).kin) (driveR M ξ inS outS s₀ t).s,
        interiorBeforeR M ξ inS outS s₀ t ++ [(driveR M ξ inS outS s₀ t).s]) := rfl
  rw [hq] at hf hcap ⊢
  generalize hp : tick M.T (inS (driveR M ξ inS outS s₀ t).kin) (driveR M ξ inS outS s₀ t).s = p
    at hstep hf hcap ⊢
  have hfirst : Relation.ReflTransGen (Ext (entrySetup M)) p (driveR M ξ inS outS s₀ (t + 1)).s := by
    by_cases hpp : p.1 ∈ M.parent
    · rw [hstep, if_pos hpp]
    · rw [hstep, if_neg hpp]
      exact Relation.ReflTransGen.single (Ext.exitCtrl (ξ,_) _ hpp)
  have hall := hfirst.trans hchain
  by_cases heq : csR M ξ inS outS s₀ t' = (p, interiorBeforeR M ξ inS outS s₀ t ++
      [(driveR M ξ inS outS s₀ t).s])
  · exact Or.inl heq
  · refine Or.inr ⟨hf, hcap, ?_, ?_, hc', hall⟩
    · intro hpc
      have hpp : p.1 ∈ M.parent := M.sub hpc
      have h1 : (driveR M ξ inS outS s₀ (t + 1)).s = p := by rw [hstep, if_pos hpp]
      by_cases ht1 : t + 1 = t'
      · apply heq
        subst ht1
        simp only [csR, h1, interiorBefore_succR, if_pos hc]
      · exact (hmid (t + 1) (by omega) (by omega)) (by rw [h1]; exact hpc)
    · simp only [csR, hpast]

/-- The record at the first child tick, after the initial approach, has empty past. -/
theorem initial_recordR (s₀ : St G I) (t₀ : ℕ)
    (hout : ∀ s, s < t₀ → (driveR M ξ inS outS s₀ s).s.1 ∉ M.child) :
    interiorBeforeR M ξ inS outS s₀ t₀ = [] := by
  rw [interiorBefore_eq_of_outR M ξ inS outS s₀ 0 t₀ (Nat.zero_le _) (fun s _ h => hout s h)]
  rfl

/-! ## 4. When the parent and child local tests agree -/

end Record

section Visits

variable (M : SetupR G I L Ξ) (ξ : Ξ) (inS outS : ℕ → Rows I L) (s₀ : St G I)

theorem visits_monoR {a b : ℕ} (h : a ≤ b) :
    visitsR M ξ inS outS s₀ a ≤ visitsR M ξ inS outS s₀ b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [visits_succR]
    exact ih.trans (Nat.le_add_right _ _)

theorem visits_leR (t : ℕ) : visitsR M ξ inS outS s₀ t ≤ t := by
  unfold visitsR
  calc _ ≤ (range t).card := Finset.card_filter_le _ _
    _ = t := Finset.card_range t

theorem strict_after_childR {t t' : ℕ} (hc : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child) (htt : t < t') :
    visitsR M ξ inS outS s₀ t + 1 ≤ visitsR M ξ inS outS s₀ t' := by
  have h1 := visits_succR M ξ inS outS s₀ t
  rw [if_pos hc] at h1
  have h2 : visitsR M ξ inS outS s₀ (t + 1) ≤ visitsR M ξ inS outS s₀ t' :=
    visits_monoR M ξ inS outS s₀ (by omega)
  omega

/-- If `j` child visitsR are completed before the horizon, the `(j+1)`-th child tick occurs before it. -/
theorem exists_visitR (j T : ℕ) (hj : j < visitsR M ξ inS outS s₀ T) :
    ∃ t, t < T ∧ (driveR M ξ inS outS s₀ t).s.1 ∈ M.child ∧ visitsR M ξ inS outS s₀ t = j := by
  induction T with
  | zero => simp [visitsR] at hj
  | succ T ih =>
    rw [visits_succR] at hj
    by_cases hc : (driveR M ξ inS outS s₀ T).s.1 ∈ M.child
    · rw [if_pos hc] at hj
      by_cases hlt : j < visitsR M ξ inS outS s₀ T
      · obtain ⟨t, ht, h1, h2⟩ := ih hlt
        exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2⟩
      · refine ⟨T, Nat.lt_succ_self _, hc, ?_⟩
        omega
    · rw [if_neg hc] at hj
      obtain ⟨t, ht, h1, h2⟩ := ih (by omega)
      exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2⟩

theorem interiorBefore_lengthR (t : ℕ) :
    (interiorBeforeR M ξ inS outS s₀ t).length = visitsR M ξ inS outS s₀ t := by
  induction t with
  | zero => simp [interiorBeforeR, visitsR]
  | succ t ih =>
    rw [interiorBefore_succR, visits_succR, List.length_append, ih]
    by_cases h : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child <;> simp [h]

theorem interiorBefore_length_leR (t : ℕ) :
    (interiorBeforeR M ξ inS outS s₀ t).length ≤ t := by
  rw [interiorBefore_lengthR]
  exact visits_leR M ξ inS outS s₀ t

theorem interiorBefore_prefixR {a b : ℕ} (hab : a ≤ b) :
    ∃ y, interiorBeforeR M ξ inS outS s₀ b = interiorBeforeR M ξ inS outS s₀ a ++ y := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ b _ ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y ++ (if (driveR M ξ inS outS s₀ b).s.1 ∈ M.child
      then [(driveR M ξ inS outS s₀ b).s] else []), ?_⟩
    rw [interiorBefore_succR, hy, List.append_assoc]

/-- Two interior inputs that agree below `j` give the same driveR up to any tick with at most `j` earlier
child visits. -/
theorem drive_congr_leR (inS' : ℕ → Rows I L) (j : ℕ) (hin : ∀ k < j, inS k = inS' k) (t : ℕ)
    (hv : visitsR M ξ inS outS s₀ t ≤ j) :
    ∀ s ≤ t, driveR M ξ inS outS s₀ s = driveR M ξ inS' outS s₀ s :=
  fun s hs => drive_congrR M ξ inS outS s₀ inS' j hin s
    ((visits_monoR M ξ inS outS s₀ hs).trans hv)

theorem visits_congrR (inS' : ℕ → Rows I L) (j : ℕ) (hin : ∀ k < j, inS k = inS' k) (t : ℕ)
    (hv : visitsR M ξ inS outS s₀ t ≤ j) :
    visitsR M ξ inS outS s₀ t = visitsR M ξ inS' outS s₀ t := by
  have hd := drive_congr_leR M ξ inS outS s₀ inS' j hin t hv
  unfold visitsR
  congr 1
  apply Finset.filter_congr
  intro s hs
  rw [hd s (le_of_lt (Finset.mem_range.1 hs))]

theorem interiorBefore_congrR (inS' : ℕ → Rows I L) (j : ℕ) (hin : ∀ k < j, inS k = inS' k) (t : ℕ)
    (hv : visitsR M ξ inS outS s₀ t ≤ j) :
    interiorBeforeR M ξ inS outS s₀ t = interiorBeforeR M ξ inS' outS s₀ t := by
  have hd := drive_congr_leR M ξ inS outS s₀ inS' j hin t hv
  unfold interiorBeforeR
  have e : (List.range t).map (fun s => (driveR M ξ inS outS s₀ s).s) =
      (List.range t).map (fun s => (driveR M ξ inS' outS s₀ s).s) :=
    List.map_congr_left fun s hs => by rw [hd s (le_of_lt (List.mem_range.1 hs))]
  rw [e]

theorem cs_congrR (inS' : ℕ → Rows I L) (j : ℕ) (hin : ∀ k < j, inS k = inS' k) (t : ℕ)
    (hv : visitsR M ξ inS outS s₀ t ≤ j) :
    csR M ξ inS outS s₀ t = csR M ξ inS' outS s₀ t := by
  have h1 := drive_congr_leR M ξ inS outS s₀ inS' j hin t hv t le_rfl
  have h2 := interiorBefore_congrR M ξ inS outS s₀ inS' j hin t hv
  unfold csR
  rw [h1, h2]

/-- The record through horizon `H` only reads the first `n ≥ H` interior rows. -/
theorem interiorBefore_truncR (inS' : ℕ → Rows I L) (H n : ℕ) (hH : H ≤ n)
    (hin : ∀ k < n, inS k = inS' k) :
    interiorBeforeR M ξ inS outS s₀ H = interiorBeforeR M ξ inS' outS s₀ H :=
  interiorBefore_congrR M ξ inS outS s₀ inS' n hin H ((visits_leR M ξ inS outS s₀ H).trans hH)

end Visits
section Policy

variable (M : SetupR G I L Ξ) (ξ : Ξ) (outS : ℕ → Rows I L) (s₀ : St G I) (H : ℕ)
  (fl cp : List (St G I) → Prop)

/-- There is a child tick before the horizon, with `j` earlier child ticks, for the interior stream `ρ`. -/
def VisitAtR (ρ : ℕ → Rows I L) (j t : ℕ) : Prop :=
  t < H ∧ (driveR M ξ ρ outS s₀ t).s.1 ∈ M.child ∧ visitsR M ξ ρ outS s₀ t = j

/-- The `(j+1)`-th interior visit exists, and the controller entry from the pending state `s` reaches it. -/
def EnteredR (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I) : Prop :=
  ∃ t, VisitAtR M ξ outS s₀ H ρ j t ∧ center (entrySetup M) (recTest fl) (recTest cp) s (csR M ξ ρ outS s₀ t)

/-- The entry state: the next interior visit if it is admissible, else the pending state itself
(no extension: never entering or never returning before the horizon). -/
noncomputable def entryOfR (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I) : CRec G I :=
  if h : EnteredR M ξ outS s₀ H fl cp ρ j s then csR M ξ ρ outS s₀ (Classical.choose h) else s

theorem entryOf_enterR (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I) :
    center (entrySetup M) (recTest fl) (recTest cp) s (entryOfR M ξ outS s₀ H fl cp ρ j s) := by
  unfold entryOfR
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact Or.inl rfl

/-- Entry never changes the recorded trace. -/
theorem entry_sndR (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I) :
    (entryOfR M ξ outS s₀ H fl cp ρ j s).2 = s.2 := by
  rcases entryOf_enterR M ξ outS s₀ H fl cp ρ j s with h | ⟨_, _, _, h2, _, _⟩
  · rw [h]
  · exact h2

/-- A departure is made only from a live entry state that comes from an actual visit. -/
def LiveR (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I) : Prop :=
  EnteredR M ξ outS s₀ H fl cp ρ j s ∧ ¬ recTest fl (entryOfR M ξ outS s₀ H fl cp ρ j s) ∧
    ¬ recTest cp (entryOfR M ξ outS s₀ H fl cp ρ j s)

/-- **The policy.**  `m` is the remaining departure budget, `j` the number of interior rows already read,
`ρ` the interior rows read so far (arbitrary beyond `j`), and `s` the pending state.  The continuation
after a departure is chosen separately for each possible row `r`, which is recorded in `ρ` at index `j`. -/
noncomputable def polR : (m j : ℕ) → (ρ : ℕ → Rows I L) → (s : CRec G I) →
    ChildPolicy (childTest (entrySetup M) (recTest fl) (recTest cp)) m s
  | 0, j, ρ, s => ChildPolicy.finish (x := entryOfR M ξ outS s₀ H fl cp ρ j s)
      (entryOf_enterR M ξ outS s₀ H fl cp ρ j s)
  | m + 1, j, ρ, s =>
    if h : LiveR M ξ outS s₀ H fl cp ρ j s then
      ChildPolicy.depart (x := entryOfR M ξ outS s₀ H fl cp ρ j s)
        (entryOf_enterR M ξ outS s₀ H fl cp ρ j s) h.2
        (fun r => polR m (j + 1) (Function.update ρ j r)
          (cdepart M.T (entryOfR M ξ outS s₀ H fl cp ρ j s) r))
    else ChildPolicy.finish (x := entryOfR M ξ outS s₀ H fl cp ρ j s)
      (entryOf_enterR M ξ outS s₀ H fl cp ρ j s)

theorem fails_pol_zeroR (j : ℕ) (ρ : ℕ → Rows I L) (s : CRec G I) (w : Fin 0 → Rows I L) :
    childPolicyFails (polR M ξ outS s₀ H fl cp 0 j ρ s) w ↔
      fl (entryOfR M ξ outS s₀ H fl cp ρ j s).2 :=
  Iff.rfl

theorem fails_pol_succR (m j : ℕ) (ρ : ℕ → Rows I L) (s : CRec G I) (w : Fin (m + 1) → Rows I L) :
    childPolicyFails (polR M ξ outS s₀ H fl cp (m + 1) j ρ s) w ↔
      (if _h : LiveR M ξ outS s₀ H fl cp ρ j s then
        childPolicyFails (polR M ξ outS s₀ H fl cp m (j + 1) (Function.update ρ j (w 0))
          (cdepart M.T (entryOfR M ξ outS s₀ H fl cp ρ j s) (w 0))) (Fin.tail w)
       else fl (entryOfR M ξ outS s₀ H fl cp ρ j s).2) := by
  by_cases h : LiveR M ξ outS s₀ H fl cp ρ j s
  · rw [dif_pos h]
    have e : polR M ξ outS s₀ H fl cp (m + 1) j ρ s =
        ChildPolicy.depart (x := entryOfR M ξ outS s₀ H fl cp ρ j s)
          (entryOf_enterR M ξ outS s₀ H fl cp ρ j s) h.2
          (fun r => polR M ξ outS s₀ H fl cp m (j + 1) (Function.update ρ j r)
            (cdepart M.T (entryOfR M ξ outS s₀ H fl cp ρ j s) r)) := by
      simp only [polR, dif_pos h]
    rw [e]
    exact Iff.rfl
  · rw [dif_neg h]
    have e : polR M ξ outS s₀ H fl cp (m + 1) j ρ s =
        ChildPolicy.finish (x := entryOfR M ξ outS s₀ H fl cp ρ j s)
          (entryOf_enterR M ξ outS s₀ H fl cp ρ j s) := by
      simp only [polR, dif_neg h]
    rw [e]
    exact Iff.rfl

/-- A failed entry state stops the policy. -/
theorem not_live_of_failedR (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I)
    (h : fl (entryOfR M ξ outS s₀ H fl cp ρ j s).2) : ¬ LiveR M ξ outS s₀ H fl cp ρ j s :=
  fun hl => hl.2.1 h

/-- A capped entry state stops the policy. -/
theorem not_live_of_cappedR (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I)
    (h : cp (entryOfR M ξ outS s₀ H fl cp ρ j s).2) : ¬ LiveR M ξ outS s₀ H fl cp ρ j s :=
  fun hl => hl.2.2 h

/-- If no child visit with `j` earlier ones occurs before the horizon (the walk never enters, or never
returns), the policy stops at the pending state. -/
theorem not_live_of_absentR (ρ : ℕ → Rows I L) (j : ℕ) (s : CRec G I)
    (h : ¬ ∃ t, VisitAtR M ξ outS s₀ H ρ j t) : ¬ LiveR M ξ outS s₀ H fl cp ρ j s :=
  fun hl => by
    obtain ⟨t, ht, _⟩ := hl.1
    exact h ⟨t, ht⟩

theorem visitAt_uniqueR (ρ : ℕ → Rows I L) (j : ℕ) {t t' : ℕ}
    (h : VisitAtR M ξ outS s₀ H ρ j t) (h' : VisitAtR M ξ outS s₀ H ρ j t') : t = t' := by
  obtain ⟨_, hc, hv⟩ := h
  obtain ⟨_, hc', hv'⟩ := h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := strict_after_childR M ξ ρ outS s₀ hc hlt
    omega
  · have := strict_after_childR M ξ ρ outS s₀ hc' hlt
    omega

theorem visitAt_congrR (ρ ρ' : ℕ → Rows I L) (j : ℕ) (hρ : ∀ k < j, ρ k = ρ' k) {t : ℕ}
    (h : VisitAtR M ξ outS s₀ H ρ j t) : VisitAtR M ξ outS s₀ H ρ' j t := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : visitsR M ξ ρ outS s₀ t ≤ j := h3.le
  refine ⟨h1, ?_, ?_⟩
  · rw [← drive_congr_leR M ξ ρ outS s₀ ρ' j hρ t hv t le_rfl]
    exact h2
  · rw [← visits_congrR M ξ ρ outS s₀ ρ' j hρ t hv]
    exact h3

theorem entered_congrR (ρ ρ' : ℕ → Rows I L) (j : ℕ) (hρ : ∀ k < j, ρ k = ρ' k) (s : CRec G I)
    (h : EnteredR M ξ outS s₀ H fl cp ρ j s) : EnteredR M ξ outS s₀ H fl cp ρ' j s := by
  obtain ⟨t, hv, hc⟩ := h
  refine ⟨t, visitAt_congrR M ξ outS s₀ H ρ ρ' j hρ hv, ?_⟩
  rw [← cs_congrR M ξ ρ outS s₀ ρ' j hρ t hv.2.2.le]
  exact hc

/-- **The policy uses only previously observed interior rows**: the entry state at a node depends on `ρ`
only through the rows with index `< j`. -/
theorem entryOf_congrR (ρ ρ' : ℕ → Rows I L) (j : ℕ) (hρ : ∀ k < j, ρ k = ρ' k) (s : CRec G I) :
    entryOfR M ξ outS s₀ H fl cp ρ j s = entryOfR M ξ outS s₀ H fl cp ρ' j s := by
  by_cases h : EnteredR M ξ outS s₀ H fl cp ρ j s
  · have h' := entered_congrR M ξ outS s₀ H fl cp ρ ρ' j hρ s h
    unfold entryOfR
    rw [dif_pos h, dif_pos h']
    have hs := Classical.choose_spec h
    have hs' := Classical.choose_spec h'
    have e : Classical.choose h = Classical.choose h' :=
      visitAt_uniqueR M ξ outS s₀ H ρ' j (visitAt_congrR M ξ outS s₀ H ρ ρ' j hρ hs.1) hs'.1
    rw [e]
    exact cs_congrR M ξ ρ outS s₀ ρ' j hρ _ (by rw [← e]; exact hs.1.2.2.le)
  · have h' : ¬ EnteredR M ξ outS s₀ H fl cp ρ' j s := fun hh =>
      h (entered_congrR M ξ outS s₀ H fl cp ρ' ρ j (fun k hk => (hρ k hk).symm) s hh)
    unfold entryOfR
    rw [dif_neg h, dif_neg h']

end Policy

/-! ## 3. The policy counts every completed failure -/

section Counting

variable (M : SetupR G I L Ξ) (ξ : Ξ) (outS : ℕ → Rows I L) (s₀ : St G I) (H : ℕ)
  (fl cp : List (St G I) → Prop)

/-- `s` is the pending state after `j` departures of the walk driven by the interior stream `inA`. -/
def PendingR (inA : ℕ → Rows I L) (j : ℕ) (s : CRec G I) : Prop :=
  (j = 0 ∧ s = (s₀, [])) ∨
    ∃ j' t, j = j' + 1 ∧ VisitAtR M ξ outS s₀ H inA j' t ∧
      s = cdepart M.T (csR M ξ inA outS s₀ t) (inA j')

theorem pending_takeR (inA : ℕ → Rows I L) (j : ℕ) (s : CRec G I)
    (hs : PendingR M ξ outS s₀ H inA j s) :
    s.2 = (interiorBeforeR M ξ inA outS s₀ H).take j := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨j', t, rfl, ⟨htH, hc, hvj⟩, rfl⟩
  · simp
  · have h0 := interiorBefore_succR M ξ inA outS s₀ t
    rw [if_pos hc] at h0
    have hlen : (interiorBeforeR M ξ inA outS s₀ (t + 1)).length = j' + 1 := by
      rw [interiorBefore_lengthR, visits_succR, if_pos hc, hvj]
    obtain ⟨y, hy⟩ := interiorBefore_prefixR M ξ inA outS s₀ (show t + 1 ≤ H by omega)
    have h1 : (cdepart M.T (csR M ξ inA outS s₀ t) (inA j')).2 =
        interiorBeforeR M ξ inA outS s₀ (t + 1) := h0.symm
    rw [h1, hy, ← hlen, List.take_left]

theorem pending_nextR (inA : ℕ → Rows I L) (j : ℕ) {t : ℕ}
    (hv : VisitAtR M ξ outS s₀ H inA j t) :
    PendingR M ξ outS s₀ H inA (j + 1) (cdepart M.T (csR M ξ inA outS s₀ t) (inA j)) :=
  Or.inr ⟨j, t, rfl, hv, rfl⟩

/-- At a pending state, a later child visit gives an admissible entry, unless the pending state is already
failed or capped (in which case the policy has stopped). -/
theorem center_of_visitR (inA : ℕ → Rows I L) (j : ℕ) (s : CRec G I)
    (hP : PendingR M ξ outS s₀ H inA j s) {t' : ℕ} (hv : VisitAtR M ξ outS s₀ H inA j t')
    (hf : ¬ fl s.2) (hc : ¬ cp s.2) :
    center (entrySetup M) (recTest fl) (recTest cp) s (csR M ξ inA outS s₀ t') := by
  obtain ⟨ht'H, hct', hvt'⟩ := hv
  rcases hP with ⟨rfl, rfl⟩ | ⟨j', t, rfl, ⟨htH, hct, hvt⟩, rfl⟩
  · -- initial approach
    have hno : ∀ u, u < t' → (driveR M ξ inA outS s₀ u).s.1 ∉ M.child := by
      intro u hu hcu
      have := strict_after_childR M ξ inA outS s₀ hcu hu
      omega
    by_cases h0 : t' = 0
    · subst h0
      exact Or.inl rfl
    · refine Or.inr ⟨hf, hc, ?_, ?_, hct', ?_⟩
      · intro h
        exact hno 0 (Nat.pos_of_ne_zero h0) h
      · exact initial_recordR M ξ inA outS s₀ t' hno
      · exact initial_approachR M ξ inA outS s₀ t' hno
  · have htt : t < t' := by
      by_contra hle
      have := visits_monoR M ξ inA outS s₀ (not_lt.1 hle)
      omega
    have hmid : ∀ u, t < u → u < t' → (driveR M ξ inA outS s₀ u).s.1 ∉ M.child := by
      intro u h1 h2 hcu
      have a1 := strict_after_childR M ξ inA outS s₀ hcu h2
      have a2 : visitsR M ξ inA outS s₀ (t + 1) ≤ visitsR M ξ inA outS s₀ u :=
        visits_monoR M ξ inA outS s₀ (by omega)
      have a3 := strict_after_childR M ξ inA outS s₀ hct (Nat.lt_succ_self t)
      rw [Nat.succ_eq_add_one] at a3
      omega
    have hk : (driveR M ξ inA outS s₀ t).kin = j' := by rw [kin_eqR, hvt]
    have key := restricted_enterR M ξ inA outS s₀ (recTest fl) (recTest cp) t t' htt hct hct' hmid
    rw [hk] at key
    rcases key with hcen | hf' | hc'
    · exact hcen
    · exact absurd hf' hf
    · exact absurd hc' hc

/-- If an entered visit exists for the padded stream `ρ`, it is the actual visit for `inA`. -/
theorem entered_actualR (inA ρ : ℕ → Rows I L) (j : ℕ) (hρ : ∀ k < j, ρ k = inA k) (s : CRec G I)
    (h : EnteredR M ξ outS s₀ H fl cp ρ j s) :
    ∃ t, VisitAtR M ξ outS s₀ H inA j t ∧
      entryOfR M ξ outS s₀ H fl cp ρ j s = csR M ξ inA outS s₀ t := by
  have spec := Classical.choose_spec h
  refine ⟨Classical.choose h, visitAt_congrR M ξ outS s₀ H ρ inA j hρ spec.1, ?_⟩
  unfold entryOfR
  rw [dif_pos h]
  exact cs_congrR M ξ ρ outS s₀ inA j hρ _ spec.1.2.2.le

/-- **Every completed failure of the restricted record is counted by the policy.** -/
theorem pol_counts_failureR (inA : ℕ → Rows I L) :
    ∀ (m j : ℕ) (ρ : ℕ → Rows I L) (s : CRec G I) (w : Fin m → Rows I L),
      H ≤ j + m → (∀ k < j, ρ k = inA k) → (∀ i : Fin m, w i = inA (j + i)) →
      PendingR M ξ outS s₀ H inA j s →
      (∃ k, j ≤ k ∧ k ≤ (interiorBeforeR M ξ inA outS s₀ H).length ∧
        fl ((interiorBeforeR M ξ inA outS s₀ H).take k) ∧
        ∀ i < k, ¬ cp ((interiorBeforeR M ξ inA outS s₀ H).take i)) →
      childPolicyFails (polR M ξ outS s₀ H fl cp m j ρ s) w := by
  intro m
  induction m with
  | zero =>
    intro j ρ s w hbud hρ hw hP hfail
    obtain ⟨k, hjk, hkl, hf, hc⟩ := hfail
    have hs2 := pending_takeR M ξ outS s₀ H inA j s hP
    have hx2 := entry_sndR M ξ outS s₀ H fl cp ρ j s
    have hlen := interiorBefore_length_leR M ξ inA outS s₀ H
    have hkj : k = j := by omega
    rw [hkj] at hf
    exact (fails_pol_zeroR M ξ outS s₀ H fl cp j ρ s w).2 (by rw [hx2, hs2]; exact hf)
  | succ m ih =>
    intro j ρ s w hbud hρ hw hP hfail
    obtain ⟨k, hjk, hkl, hf, hc⟩ := hfail
    have hs2 := pending_takeR M ξ outS s₀ H inA j s hP
    have hx2 := entry_sndR M ξ outS s₀ H fl cp ρ j s
    have hleaf : fl ((interiorBeforeR M ξ inA outS s₀ H).take j) →
        childPolicyFails (polR M ξ outS s₀ H fl cp (m + 1) j ρ s) w := by
      intro hfj
      have hfx : fl (entryOfR M ξ outS s₀ H fl cp ρ j s).2 := by rw [hx2, hs2]; exact hfj
      refine (fails_pol_succR M ξ outS s₀ H fl cp m j ρ s w).2 ?_
      rw [dif_neg (not_live_of_failedR M ξ outS s₀ H fl cp ρ j s hfx)]
      exact hfx
    by_cases hlt : j < k
    · have hnc : ¬ cp ((interiorBeforeR M ξ inA outS s₀ H).take j) := hc j hlt
      by_cases hfj : fl ((interiorBeforeR M ξ inA outS s₀ H).take j)
      · exact hleaf hfj
      · have hjl : j < visitsR M ξ inA outS s₀ H := by
          rw [← interiorBefore_lengthR]
          omega
        obtain ⟨t', ht'H, hct', hvt'⟩ := exists_visitR M ξ inA outS s₀ j H hjl
        have hvis : VisitAtR M ξ outS s₀ H inA j t' := ⟨ht'H, hct', hvt'⟩
        have hcen := center_of_visitR M ξ outS s₀ H fl cp inA j s hP hvis
          (by rw [hs2]; exact hfj) (by rw [hs2]; exact hnc)
        have hent : EnteredR M ξ outS s₀ H fl cp ρ j s := by
          refine ⟨t', visitAt_congrR M ξ outS s₀ H inA ρ j (fun k hk => (hρ k hk).symm) hvis, ?_⟩
          rw [cs_congrR M ξ ρ outS s₀ inA j hρ t'
            (visitAt_congrR M ξ outS s₀ H inA ρ j (fun k hk => (hρ k hk).symm) hvis).2.2.le]
          exact hcen
        have hlive : LiveR M ξ outS s₀ H fl cp ρ j s :=
          ⟨hent, fun h => hfj (by rw [← hs2, ← hx2]; exact h),
            fun h => hnc (by rw [← hs2, ← hx2]; exact h)⟩
        obtain ⟨t'', hvis'', hxt⟩ := entered_actualR M ξ outS s₀ H fl cp inA ρ j hρ s hent
        have hw0 : w 0 = inA j := by simpa using hw 0
        refine (fails_pol_succR M ξ outS s₀ H fl cp m j ρ s w).2 ?_
        rw [dif_pos hlive]
        refine ih (j + 1) (Function.update ρ j (w 0))
          (cdepart M.T (entryOfR M ξ outS s₀ H fl cp ρ j s) (w 0)) (Fin.tail w)
          (by omega) ?_ ?_ ?_ ⟨k, hlt, hkl, hf, hc⟩
        · intro k' hk'
          by_cases h : k' = j
          · rw [Function.update_apply, if_pos h, h]
            exact hw0
          · rw [Function.update_apply, if_neg h]
            exact hρ k' (by omega)
        · intro i
          show w i.succ = inA (j + 1 + ↑i)
          simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 (i : ℕ)] using hw i.succ
        · have := pending_nextR M ξ outS s₀ H inA j hvis''
          rw [hxt, hw0]
          exact this
    · have hkj : k = j := le_antisymm (not_lt.1 hlt) hjk
      rw [hkj] at hf
      exact hleaf hf

/-- **Comparison with the actual failure event.**  If the budget covers the horizon (`H ≤ n`), every
completed failure of the restricted record, read from the rows `w`, is a failure of the constructed
policy on the same rows. -/
theorem policy_counts_failureR (ρ₀ : ℕ → Rows I L) (n : ℕ) (hn : H ≤ n) (w : Fin n → Rows I L)
    (hfail : CompletedFail fl cp (interiorBeforeR M ξ (inOf n w ρ₀) outS s₀ H)) :
    childPolicyFails (polR M ξ outS s₀ H fl cp n 0 ρ₀ (s₀, [])) w := by
  obtain ⟨k, hkl, hf, hc⟩ := hfail
  refine pol_counts_failureR M ξ outS s₀ H fl cp (inOf n w ρ₀) n 0 ρ₀ (s₀, []) w (by omega)
    (fun k hk => absurd hk (Nat.not_lt_zero k)) ?_ (Or.inl ⟨rfl, rfl⟩)
    ⟨k, Nat.zero_le _, hkl, hf, hc⟩
  intro i
  simp [inOf]

end Counting
instance [Countable (St G I)] [Countable (Rows I L)] : Countable (DSR G I L) :=
  Function.Injective.countable (f := fun d : DSR G I L => (d.s, d.kin, d.kout, d.hist, d.rows)) (by
    rintro ⟨a,b,c,d,e⟩ ⟨f,g,h,i,j⟩ he
    simpa using he)

/-- `stepDR` with the controller value `c` and exterior row `r` supplied from outside. -/
noncomputable def stepAtR (M : SetupR G I L Ξ) (inA : ℕ → Rows I L) (d : DSR G I L) (r : Rows I L)
    (c : St G I) : DSR G I L :=
  if d.s.1 ∈ M.child then
    { s := if (tick M.T (inA d.kin) d.s).1 ∈ M.parent then tick M.T (inA d.kin) d.s else c
      kin := d.kin + 1, kout := d.kout, hist := d.hist ++ [d.s], rows := d.rows ++ [inA d.kin] }
  else
    { s := if (tick M.T r d.s).1 ∈ M.parent then tick M.T r d.s else c
      kin := d.kin, kout := d.kout + 1, hist := d.hist ++ [d.s], rows := d.rows ++ [r] }

/-- The arguments `(history, post-exit state)` at which the controller is consulted. -/
noncomputable def ctlArgR (M : SetupR G I L Ξ) (inA : ℕ → Rows I L) (d : DSR G I L) (r : Rows I L) :
    List (St G I) × List (Rows I L) × St G I :=
  (d.hist ++ [d.s], d.rows ++ [if d.s.1 ∈ M.child then inA d.kin else r], if d.s.1 ∈ M.child then tick M.T (inA d.kin) d.s else tick M.T r d.s)

noncomputable def FstepR (M : SetupR G I L Ξ) (inA : ℕ → Rows I L) (p : DSR G I L × Rows I L) (ξ : Ξ) :
    DSR G I L :=
  stepAtR M inA p.1 p.2 (M.pc ξ (ctlArgR M inA p.1 p.2).1 (ctlArgR M inA p.1 p.2).2.1 (ctlArgR M inA p.1 p.2).2.2)

theorem stepD_eqR (M : SetupR G I L Ξ) (ξ : Ξ) (inA outS : ℕ → Rows I L) (d : DSR G I L) :
    stepDR M ξ inA outS d = FstepR M inA (d, outS d.kout) ξ := by
  unfold stepDR FstepR stepAtR ctlArgR
  by_cases h : d.s.1 ∈ M.child
  · simp [h]
  · simp [h]

section MeasDrive

variable [MeasurableSpace Ξ] [MeasurableSpace L] [Countable (St G I)] [Countable (Rows I L)]
  [MeasurableSingletonClass (Rows I L)]

/-- The driveR at tick `t` is a countably valued measurable function of the exterior data
`(ξ, outS)`, for a fixed interior stream. -/
theorem lvl_driveR (M : SetupR G I L Ξ) (hpc : PcRLvl M) (inA : ℕ → Rows I L) (s₀ : St G I) (t : ℕ) :
    Lvl (fun x : Ξ × (ℕ → Rows I L) => driveR M x.1 inA x.2 s₀ t) := by
  induction t with
  | zero => exact Lvl.const _
  | succ t ih =>
    have hk : Lvl (fun x : Ξ × (ℕ → Rows I L) => (driveR M x.1 inA x.2 s₀ t).kout) :=
      ih.comp (fun d => d.kout)
    have hr : Lvl (fun x : Ξ × (ℕ → Rows I L) => x.2 (driveR M x.1 inA x.2 s₀ t).kout) :=
      hk.dep (f := fun k x => x.2 k)
        (fun k => Lvl.of_measurable ((measurable_pi_apply k).comp measurable_snd))
    have hK : Lvl (fun x : Ξ × (ℕ → Rows I L) =>
        (driveR M x.1 inA x.2 s₀ t, x.2 (driveR M x.1 inA x.2 s₀ t).kout)) := ih.pair hr
    have hdep : Lvl (fun x : Ξ × (ℕ → Rows I L) =>
        FstepR M inA (driveR M x.1 inA x.2 s₀ t, x.2 (driveR M x.1 inA x.2 s₀ t).kout) x.1) := by
      refine hK.dep (f := fun p x => FstepR M inA p x.1) ?_
      intro p
      exact (Lvl.precomp measurable_fst
        (hpc (ctlArgR M inA p.1 p.2).1 (ctlArgR M inA p.1 p.2).2.1 (ctlArgR M inA p.1 p.2).2.2)).comp
          (fun c => stepAtR M inA p.1 p.2 c)
    have e : (fun x : Ξ × (ℕ → Rows I L) => driveR M x.1 inA x.2 s₀ (t + 1)) =
        fun x => FstepR M inA (driveR M x.1 inA x.2 s₀ t, x.2 (driveR M x.1 inA x.2 s₀ t).kout) x.1 := by
      funext x
      exact (driveR_succ M x.1 inA x.2 s₀ t).trans (stepD_eqR M x.1 inA x.2 _)
    rw [e]
    exact hdep

theorem lvl_interiorR (M : SetupR G I L Ξ) (hpc : PcRLvl M) (inA : ℕ → Rows I L) (s₀ : St G I)
    (t : ℕ) :
    Lvl (fun x : Ξ × (ℕ → Rows I L) => interiorBeforeR M x.1 inA x.2 s₀ t) := by
  induction t with
  | zero =>
    have e : (fun x : Ξ × (ℕ → Rows I L) => interiorBeforeR M x.1 inA x.2 s₀ 0) =
        fun _ => ([] : List (St G I)) := by
      funext x
      simp [interiorBeforeR]
    rw [e]
    exact Lvl.const _
  | succ t ih =>
    have hp : Lvl (fun x : Ξ × (ℕ → Rows I L) =>
        (interiorBeforeR M x.1 inA x.2 s₀ t, (driveR M x.1 inA x.2 s₀ t).s)) :=
      ih.pair ((lvl_driveR M hpc inA s₀ t).comp (fun d => d.s))
    have hq := hp.comp (fun p : List (St G I) × St G I =>
      p.1 ++ (if p.2.1 ∈ M.child then [p.2] else []))
    have e : (fun x : Ξ × (ℕ → Rows I L) => interiorBeforeR M x.1 inA x.2 s₀ (t + 1)) =
        fun x => (fun p : List (St G I) × St G I =>
          p.1 ++ (if p.2.1 ∈ M.child then [p.2] else []))
          (interiorBeforeR M x.1 inA x.2 s₀ t, (driveR M x.1 inA x.2 s₀ t).s) := by
      funext x
      exact interiorBefore_succR M x.1 inA x.2 s₀ t
    rw [e]
    exact hq

/-- The failure event, as a set of (exterior data, interior rows). -/
def failSetR (M : SetupR G I L Ξ) (s₀ : St G I) (H : ℕ) (fl cp : List (St G I) → Prop) (n : ℕ)
    (ρ₀ : ℕ → Rows I L) : Set ((Ξ × (ℕ → Rows I L)) × (Fin n → Rows I L)) :=
  {z | CompletedFail fl cp (interiorBeforeR M z.1.1 (inOf n z.2 ρ₀) z.1.2 s₀ H)}

/-- **Measurability of the failure event jointly in the exterior data and the interior rows.** -/
theorem measurableSet_fail_jointR (M : SetupR G I L Ξ) (hpc : PcRLvl M) (s₀ : St G I) (H : ℕ)
    (fl cp : List (St G I) → Prop) (n : ℕ) (ρ₀ : ℕ → Rows I L) :
    MeasurableSet (failSetR M s₀ H fl cp n ρ₀) := by
  have e : failSetR M s₀ H fl cp n ρ₀ = ⋃ w : Fin n → Rows I L,
      ({x : Ξ × (ℕ → Rows I L) |
        CompletedFail fl cp (interiorBeforeR M x.1 (inOf n w ρ₀) x.2 s₀ H)} ×ˢ {w}) := by
    ext ⟨x, w⟩
    simp only [failSetR, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨w, h, rfl⟩
    · rintro ⟨w', h, rfl⟩
      exact h
  rw [e]
  exact MeasurableSet.iUnion fun w =>
    ((lvl_interiorR M hpc (inOf n w ρ₀) s₀ H).measurableSet_pred (CompletedFail fl cp)).prod
      (measurableSet_singleton w)

end MeasDrive
section Export2

variable [MeasurableSpace Ξ] [MeasurableSpace L] [Countable (St G I)] [Countable (Rows I L)]
  [MeasurableSingletonClass (Rows I L)]

/-- **Conditioning on the exterior data.**  Let `n ≥ H` (the budget covers the horizon).  Suppose every
deterministic child policy for the test `(fl, cp)` from the pending state `(s₀, [])` has failure
probability at most `q` for i.i.d. interior rows.  Then for every event `F` measurable with respect to the
auxiliary data and the exterior rows,
`P(F ∩ {the restricted child record has a completed failure}) ≤ q · P(F)`.
`ρ₀` is an arbitrary filler stream used only at unobserved indices. -/
theorem restricted_child_failure_boundR {Ω : Type*} [MeasurableSpace Ω]
    (S : Streams Ω I L Ξ) (M : SetupR G I L Ξ) (hpc : PcRLvl M) (s₀ : St G I) (H n : ℕ)
    (hn : H ≤ n) (ρ₀ : ℕ → Rows I L) (fl cp : List (St G I) → Prop) (q : ℝ)
    (hq : ∀ A : ChildPolicy (childTest (entrySetup M) (recTest fl) (recTest cp)) n (s₀, []),
      (iid S.ν n).real {w | childPolicyFails A w} ≤ q)
    {F : Set Ω} (hF : MeasurableSet[MeasurableSpace.comap S.xData inferInstance] F) :
    S.P (F ∩ {ω | CompletedFail fl cp (interiorBeforeR M (S.ext ω) (fun k => S.inRow k ω)
        (fun k => S.outRow k ω) s₀ H)}) ≤ ENNReal.ofReal q * S.P F := by
  haveI := S.prob
  haveI hν : IsProbabilityMeasure S.ν := by
    rw [← S.lawIn 0]
    exact isProbabilityMeasure_map (S.measIn 0).aemeasurable
  haveI : IsProbabilityMeasure (S.P.map S.xData) := isProbabilityMeasure_map S.measX.aemeasurable
  obtain ⟨F', hF', rfl⟩ := MeasurableSpace.measurableSet_comap.1 hF
  have hE : MeasurableSet (failSetR M s₀ H fl cp n ρ₀) :=
    measurableSet_fail_jointR M hpc s₀ H fl cp n ρ₀
  have hpt : ∀ ω, CompletedFail fl cp (interiorBeforeR M (S.ext ω) (fun k => S.inRow k ω)
      (fun k => S.outRow k ω) s₀ H) ↔ (S.xData ω, S.wData n ω) ∈ failSetR M s₀ H fl cp n ρ₀ := by
    intro ω
    have hin : ∀ k < n, (fun k => S.inRow k ω) k = inOf n (S.wData n ω) ρ₀ k := by
      intro k hk
      simp [inOf, hk, Streams.wData]
    have e := interiorBefore_truncR M (S.ext ω) (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀
      (inOf n (S.wData n ω) ρ₀) H n hn hin
    exact Iff.of_eq (congrArg (CompletedFail fl cp) e)
  have hset : S.xData ⁻¹' F' ∩ {ω | CompletedFail fl cp (interiorBeforeR M (S.ext ω)
      (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H)} =
      (fun ω => (S.xData ω, S.wData n ω)) ⁻¹'
        (Prod.fst ⁻¹' F' ∩ failSetR M s₀ H fl cp n ρ₀) := by
    ext ω
    exact ⟨fun h => ⟨h.1, (hpt ω).1 h.2⟩, fun h => ⟨h.1, (hpt ω).2 h.2⟩⟩
  have hmeasXW : Measurable (fun ω => (S.xData ω, S.wData n ω)) :=
    S.measX.prodMk (S.measW n)
  have hmeasSet : MeasurableSet (Prod.fst ⁻¹' F' ∩ failSetR M s₀ H fl cp n ρ₀) :=
    (measurable_fst hF').inter hE
  rw [hset, ← Measure.map_apply hmeasXW hmeasSet, S.joint_law n,
    ← Measure.map_apply S.measX hF']
  exact fubini_bound (S.P.map S.xData) (iid S.ν n) hE hF'
    (fun x => {w | childPolicyFails (polR M x.1 x.2 s₀ H fl cp n 0 ρ₀ (s₀, [])) w})
    (fun x w h => policy_counts_failureR M x.1 x.2 s₀ H fl cp ρ₀ n hn w h) q
    (fun x => hq (polR M x.1 x.2 s₀ H fl cp n 0 ρ₀ (s₀, [])))

/-- **The bound used by the parent induction** (`F` the whole space). -/
theorem restricted_child_failure_probR {Ω : Type*} [MeasurableSpace Ω]
    (S : Streams Ω I L Ξ) (M : SetupR G I L Ξ) (hpc : PcRLvl M) (s₀ : St G I) (H n : ℕ)
    (hn : H ≤ n) (ρ₀ : ℕ → Rows I L) (fl cp : List (St G I) → Prop) (q : ℝ)
    (hq : ∀ A : ChildPolicy (childTest (entrySetup M) (recTest fl) (recTest cp)) n (s₀, []),
      (iid S.ν n).real {w | childPolicyFails A w} ≤ q) :
    S.P {ω | CompletedFail fl cp (interiorBeforeR M (S.ext ω) (fun k => S.inRow k ω)
        (fun k => S.outRow k ω) s₀ H)} ≤ ENNReal.ofReal q := by
  haveI := S.prob
  have h := restricted_child_failure_boundR S M hpc s₀ H n hn ρ₀ fl cp q hq
    (F := Set.univ) MeasurableSet.univ
  simpa using h

/-- Averaging the deterministic strict-before-cap bound over the exterior data.
The child test counts a failing window only while its last prefix is uncapped. -/
theorem restricted_child_failure_before_capR {Ω : Type*} [MeasurableSpace Ω]
    (S : Streams Ω I L Ξ) (M : SetupR G I L Ξ) (hpc : PcRLvl M) (s₀ : St G I) (H n : ℕ)
    (hn : H ≤ n) (ρ₀ : ℕ → Rows I L) (fl cp : List (St G I) → Prop) (q : ℝ)
    (hq : ∀ A : ChildPolicy (childTest (entrySetup M) (recTest (fun xs => fl xs ∧ ¬ cp xs)) (recTest cp))
        n (s₀, []), (iid S.ν n).real {w | childPolicyFails A w} ≤ q)
    {F : Set Ω} (hF : MeasurableSet[MeasurableSpace.comap S.xData inferInstance] F) :
    S.P (F ∩ {ω | BeforeCapFail fl cp (interiorBeforeR M (S.ext ω) (fun k => S.inRow k ω)
        (fun k => S.outRow k ω) s₀ H)}) ≤ ENNReal.ofReal q * S.P F := by
  simpa only [beforeCapFail_iff] using
    restricted_child_failure_boundR S M hpc s₀ H n hn ρ₀ (fun xs => fl xs ∧ ¬ cp xs) cp q hq hF

end Export2

#print axioms restricted_child_failure_before_capR
end ORRW.ObservedRowController.Conditioning
