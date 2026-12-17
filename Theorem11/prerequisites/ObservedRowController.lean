import ChildControllerConditioning

/-!
# A parent controller that reads the consumed proposal rows (Task 59)

Manuscript: `ORRW.tex`, "Re-entry into a ball".  Two rejected proposals can leave exactly the same state, so
the controller of `Setup.pc` (which sees the history of *states* only) is strictly less informed than the
manuscript's controller, which may use every proposal row consumed so far.

## What is in this file
* `SetupR`: the enlarged controller `pc ξ hist rows z`; `rows` is the *chronological* list of rows
  actually consumed up to and including the row that caused the exit (`reentry_eq`).  The legality
  requirements are those of `Setup`: the entry state lies in the parent and some marked edge is incident at
  the entry vertex (the controller supplies the new mark set).
* `driveR`: the parent record with the chronological row list `DSR.rows`; `rows_length`, `kin_add_kout`.
* `driveR_congr` (**the decision at the `j`-th child departure depends on the observed past only**): if two
  interior arrays agree below `j` and two exterior arrays agree below `e`, the whole record (state, counters,
  state history **and row history**) agrees at every tick at which at most `j` interior and `e` exterior rows
  have been consumed.  In particular the state at the `j`-th child departure is a function of the auxiliary
  data, the exterior rows used so far and the first `j` interior rows.
* `SetupR.ofSetup`, `driveR_ofSetup`, `interiorBeforeR_ofSetup`: a controller ignoring the row history
  reproduces the existing construction (`drive`, `interiorBefore`).
* `PcRLvl` (**the measurability requirement on the primitive controller**): for every fixed observed
  history, rows and post-exit state, the level sets of `ξ ↦ pc ξ h rows z` are measurable.
* `restricted_child_failure_before_cap_forget`: the existing export, for the record of `driveR (ofSetup M)`.

The continuation in `ObservedRowConditioning` proves the conditional child failure bound
for this row-reading controller.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators Classical ENNReal

namespace ORRW.ObservedRowController

open ORRW.ChildRestriction ORRW.Theorem11.ProposalArrays

variable {G I L Ξ : Type*} [AddCommGroup G]

/-! ## 1. The enlarged controller and its record -/

/-- A parent controller reading the chronological rows consumed so far. -/
structure SetupR (G I L Ξ : Type*) [AddCommGroup G] where
  T : Table G I L
  child : Set G
  parent : Set G
  sub : child ⊆ parent
  /-- auxiliary data, observed states, observed rows (including the row of the exit), post-exit state
  ↦ entry state -/
  pc : Ξ → List (St G I) → List (Rows I L) → St G I → St G I
  pc_mem : ∀ ξ h rs z, (pc ξ h rs z).1 ∈ parent
  pc_marked : ∀ ξ h rs z, ∃ e ∈ (pc ξ h rs z).2.2, ((0 : G), (pc ξ h rs z).2.1) ∈ e

/-- The record with the chronological list of consumed rows. -/
structure DSR (G I L : Type*) where
  s : St G I
  kin : ℕ
  kout : ℕ
  hist : List (St G I)
  rows : List (Rows I L)

variable (M : SetupR G I L Ξ) (ξ : Ξ) (inS outS : ℕ → Rows I L)

/-- One tick.  The row read is appended to the chronological row list *before* the controller is called, so
the controller sees the row that caused the exit. -/
noncomputable def stepDR (d : DSR G I L) : DSR G I L :=
  if d.s.1 ∈ M.child then
    { s := if (tick M.T (inS d.kin) d.s).1 ∈ M.parent then tick M.T (inS d.kin) d.s
        else M.pc ξ (d.hist ++ [d.s]) (d.rows ++ [inS d.kin]) (tick M.T (inS d.kin) d.s)
      kin := d.kin + 1, kout := d.kout, hist := d.hist ++ [d.s], rows := d.rows ++ [inS d.kin] }
  else
    { s := if (tick M.T (outS d.kout) d.s).1 ∈ M.parent then tick M.T (outS d.kout) d.s
        else M.pc ξ (d.hist ++ [d.s]) (d.rows ++ [outS d.kout]) (tick M.T (outS d.kout) d.s)
      kin := d.kin, kout := d.kout + 1, hist := d.hist ++ [d.s], rows := d.rows ++ [outS d.kout] }

/-- The parent record from the start `s₀`. -/
noncomputable def driveR (s₀ : St G I) : ℕ → DSR G I L
  | 0 => ⟨s₀, 0, 0, [], []⟩
  | t + 1 => stepDR M ξ inS outS (driveR s₀ t)

theorem driveR_succ (s₀ : St G I) (t : ℕ) :
    driveR M ξ inS outS s₀ (t + 1) = stepDR M ξ inS outS (driveR M ξ inS outS s₀ t) := rfl

/-- **The controller sees the exit row.**  If the tick `t` is at a child site and leaves the parent, the
record after the tick is the controller's output on the row history *including* the row of tick `t`. -/
theorem reentry_eq (s₀ : St G I) (t : ℕ) (hc : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child)
    (hex : (tick M.T (inS (driveR M ξ inS outS s₀ t).kin) (driveR M ξ inS outS s₀ t).s).1 ∉ M.parent) :
    (driveR M ξ inS outS s₀ (t + 1)).s =
      M.pc ξ ((driveR M ξ inS outS s₀ t).hist ++ [(driveR M ξ inS outS s₀ t).s])
        ((driveR M ξ inS outS s₀ t).rows ++ [inS (driveR M ξ inS outS s₀ t).kin])
        (tick M.T (inS (driveR M ξ inS outS s₀ t).kin) (driveR M ξ inS outS s₀ t).s) := by
  rw [driveR_succ]
  unfold stepDR
  rw [if_pos hc]
  simp only [if_neg hex]

theorem rows_length (s₀ : St G I) (t : ℕ) : (driveR M ξ inS outS s₀ t).rows.length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [driveR_succ]
    unfold stepDR
    by_cases h : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child <;> simp [h, ih]

theorem kin_add_kout (s₀ : St G I) (t : ℕ) :
    (driveR M ξ inS outS s₀ t).kin + (driveR M ξ inS outS s₀ t).kout = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [driveR_succ]
    unfold stepDR
    by_cases h : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child <;> simp [h] <;> omega

theorem counters_mono (s₀ : St G I) (t : ℕ) :
    (driveR M ξ inS outS s₀ t).kin ≤ (driveR M ξ inS outS s₀ (t + 1)).kin ∧
      (driveR M ξ inS outS s₀ t).kout ≤ (driveR M ξ inS outS s₀ (t + 1)).kout := by
  rw [driveR_succ]
  unfold stepDR
  by_cases h : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child <;> simp [h]

/-! ## 2. The decision depends only on the observed past -/

/-- **Dependence on the observed past.**  Let `inS'`, `outS'` be two arrays with `inS k = inS' k` for
`k < j` and `outS k = outS' k` for `k < e`.  Then the whole record (state, counters, state history and row
history) agrees at every tick at which at most `j` interior rows and `e` exterior rows have been consumed.
So the controller's output at the `j`-th child departure is a function of the auxiliary data, the exterior
rows used so far, and the first `j` interior rows. -/
theorem driveR_congr (s₀ : St G I) (inS' outS' : ℕ → Rows I L) (j e : ℕ)
    (hin : ∀ k < j, inS k = inS' k) (hout : ∀ k < e, outS k = outS' k) :
    ∀ t, (driveR M ξ inS outS s₀ t).kin ≤ j → (driveR M ξ inS outS s₀ t).kout ≤ e →
      driveR M ξ inS outS s₀ t = driveR M ξ inS' outS' s₀ t := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro hk hko
    have hm := counters_mono M ξ inS outS s₀ t
    have ih' := ih (le_trans hm.1 hk) (le_trans hm.2 hko)
    rw [driveR_succ, driveR_succ, ← ih']
    unfold stepDR
    by_cases h : (driveR M ξ inS outS s₀ t).s.1 ∈ M.child
    · have hlt : (driveR M ξ inS outS s₀ t).kin < j := by
        have e1 : (driveR M ξ inS outS s₀ (t + 1)).kin =
            (driveR M ξ inS outS s₀ t).kin + 1 := by
          rw [driveR_succ]
          unfold stepDR
          simp [h]
        omega
      rw [if_pos h, if_pos h, hin _ hlt]
    · have hlt : (driveR M ξ inS outS s₀ t).kout < e := by
        have e1 : (driveR M ξ inS outS s₀ (t + 1)).kout =
            (driveR M ξ inS outS s₀ t).kout + 1 := by
          rw [driveR_succ]
          unfold stepDR
          simp [h]
        omega
      rw [if_neg h, if_neg h, hout _ hlt]

/-! ## 3. A controller that ignores the row history is the existing construction -/

/-- The enlarged controller that ignores the row history. -/
def SetupR.ofSetup (M : Setup G I L Ξ) : SetupR G I L Ξ where
  T := M.T
  child := M.child
  parent := M.parent
  sub := M.sub
  pc := fun ξ h _ z => M.pc ξ h z
  pc_mem := fun ξ h _ z => M.pc_mem ξ h z
  pc_marked := fun ξ h _ z => M.pc_marked ξ h z

/-- **The row-ignoring controller reproduces `drive`** (state, counters and state history). -/
theorem driveR_ofSetup (M : Setup G I L Ξ) (s₀ : St G I) (t : ℕ) :
    (driveR (SetupR.ofSetup M) ξ inS outS s₀ t).s = (drive M ξ inS outS s₀ t).s ∧
    (driveR (SetupR.ofSetup M) ξ inS outS s₀ t).kin = (drive M ξ inS outS s₀ t).kin ∧
    (driveR (SetupR.ofSetup M) ξ inS outS s₀ t).kout = (drive M ξ inS outS s₀ t).kout ∧
    (driveR (SetupR.ofSetup M) ξ inS outS s₀ t).hist = (drive M ξ inS outS s₀ t).hist := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [driveR_succ, drive_succ]
    unfold stepDR stepD
    simp only [h1, h2, h3, h4]
    by_cases h : (drive M ξ inS outS s₀ t).s.1 ∈ M.child <;> simp [SetupR.ofSetup, h]

/-- The interior states strictly before tick `t`, for the enlarged record. -/
noncomputable def interiorBeforeR (s₀ : St G I) (t : ℕ) : List (St G I) :=
  ((List.range t).map fun s => (driveR M ξ inS outS s₀ s).s).filter fun z => decide (z.1 ∈ M.child)

theorem interiorBeforeR_ofSetup (M : Setup G I L Ξ) (s₀ : St G I) (t : ℕ) :
    interiorBeforeR (SetupR.ofSetup M) ξ inS outS s₀ t = interiorBefore M ξ inS outS s₀ t := by
  unfold interiorBeforeR interiorBefore
  have e : ((List.range t).map fun s => (driveR (SetupR.ofSetup M) ξ inS outS s₀ s).s) =
      ((List.range t).map fun s => (drive M ξ inS outS s₀ s).s) :=
    List.map_congr_left (fun s _ => (driveR_ofSetup ξ inS outS M s₀ s).1)
  rw [e]
  rfl

/-! ## 4. Measurability requirement and the export for row-ignoring controllers -/

/-- **Measurability requirement on the primitive controller.**  For every fixed observed history, row history
and post-exit state, the level sets of `ξ ↦ pc ξ h rs z` are measurable.  (This is `PcLvl` with the row
history as an extra fixed argument.) -/
def PcRLvl [MeasurableSpace Ξ] (M : SetupR G I L Ξ) : Prop :=
  ∀ h rs z, Lvl (fun ξ : Ξ => M.pc ξ h rs z)

theorem pcRLvl_ofSetup [MeasurableSpace Ξ] (M : Setup G I L Ξ) (hpc : PcLvl M) :
    PcRLvl (SetupR.ofSetup M) :=
  fun h _ z => hpc h z

section Export

open MeasureTheory ORRW.Theorem11.Occupation ORRW.Theorem11.Coupling

variable [MeasurableSpace Ξ] [MeasurableSpace L] [Countable (St G I)] [Countable (Rows I L)]
  [MeasurableSingletonClass (Rows I L)]

/-- The strict-before-cap bound, restated for the record of `driveR (ofSetup M)`: the row-ignoring
controller reproduces the existing export. -/
theorem restricted_child_failure_before_cap_forget {Ω : Type*} [MeasurableSpace Ω]
    (S : Streams Ω I L Ξ) (M : Setup G I L Ξ) (hpc : PcLvl M) (s₀ : St G I) (H n : ℕ)
    (hn : H ≤ n) (ρ₀ : ℕ → Rows I L) (fl cp : List (St G I) → Prop) (q : ℝ)
    (hq : ∀ A : ChildPolicy (childTest M (recTest (fun xs => fl xs ∧ ¬ cp xs)) (recTest cp))
        n (s₀, []), (iid S.ν n).real {w | childPolicyFails A w} ≤ q)
    {F : Set Ω} (hF : MeasurableSet[MeasurableSpace.comap S.xData inferInstance] F) :
    S.P (F ∩ {ω | BeforeCapFail fl cp (interiorBeforeR (SetupR.ofSetup M) (S.ext ω)
        (fun k => S.inRow k ω) (fun k => S.outRow k ω) s₀ H)}) ≤ ENNReal.ofReal q * S.P F := by
  have h := restricted_child_failure_before_cap S M hpc s₀ H n hn ρ₀ fl cp q hq hF
  simpa only [interiorBeforeR_ofSetup] using h

end Export

#print axioms ORRW.ObservedRowController.reentry_eq
#print axioms ORRW.ObservedRowController.driveR_congr
#print axioms ORRW.ObservedRowController.driveR_ofSetup
#print axioms ORRW.ObservedRowController.interiorBeforeR_ofSetup
#print axioms ORRW.ObservedRowController.restricted_child_failure_before_cap_forget

end ORRW.ObservedRowController
