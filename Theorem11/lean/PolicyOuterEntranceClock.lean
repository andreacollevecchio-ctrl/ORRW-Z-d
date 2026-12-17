import PolicyOffsetRetryBridge
import ControllerRecordDensity
import HoleMassBudget
import PolicyOuterWeakBudget

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord

namespace OuterEntrance
variable {d : ℕ} {I L : Type*}
local notation "State" => St (Cell d) I

/-- Fixed before reading any proposal. All geometric centres in the list are parent-centred;
the lattice and child-test centres are in absolute coordinates. -/
structure FineData (d : ℕ) where
  sc : OccScale
  centres : Finset (Cell d)
  coarse : ℕ
  δ : ℝ
  bandConstant : ℝ
  Cv : ℝ
  K : ℝ
  k₁ : ℕ
  lattice : Set (Cell d)

namespace FineData
variable (F : FineData d)

noncomputable def test (ell : ℕ) (x : Cell d) :=
  policyWindowTests ell x F.Cv F.K F.k₁ F.lattice

def band (c : Cell d) (width : ℝ) (x : Cell d) : Prop :=
  |‖x - c‖ - F.sc.t * F.sc.R| ≤ width * F.sc.R

def bandFailure (c : Cell d) (rec : List State) (width : ℝ) (h : ℕ) : Prop :=
  ∃ b, b + h = rec.length ∧ ∃ z, rec[b]? = some z ∧ F.band c width z.1 ∧
    FailsAt (F.test F.coarse c) rec (F.test F.coarse c).S.p b h

noncomputable def childRecord (F : FineData d) (rec : List State) (x : Cell d) :=
  rec.filter (fun z => z.1 ∈ Metric.closedBall x (4 * (F.sc.r : ℝ)))

def tracked (c x : Cell d) : Prop :=
  x ∈ F.lattice ∧ ‖x-c‖ ≤ (F.sc.t - 2 * F.sc.ξ) * F.sc.R

/-- The child has failed on a completed prefix before its cap, or its half-cap is spent. -/
def flagged (rec : List State) (x : Cell d) : Prop :=
  let child := F.childRecord rec x
  let C := F.test F.sc.r x
  BeforeCapFail (flConc C) (cpConc C) child ∨
    C.M / 2 ≤ (child.filter (fun z => z.1 ∈ Metric.ball x F.sc.r)).length

def listEscape (c : Cell d) (rec : List State) : Prop :=
  ∃ x, F.tracked c x ∧ F.flagged rec x ∧
    ∀ u ∈ F.centres, (F.sc.r : ℝ) / 10 < dist (x-c) u

def fineTrigger (c : Cell d) (rec : List State) : Prop :=
  ∃ S : Finset (Cell d), F.k₁ ≤ S.card ∧ (∀ x ∈ S, F.tracked c x ∧ F.flagged rec x) ∧
    (↑S : Set (Cell d)).Pairwise (fun x y => (F.sc.r : ℝ) ≤ dist x y)

def interrupted (c : Cell d) (C : Conc (Cell d)) (rec : List State) : Prop :=
  cpConc C rec ∨ F.bandFailure c rec (4 * F.δ) (F.test F.coarse c).S.h ∨
  F.bandFailure c rec (5 * F.sc.ξ) (F.test F.coarse c).S.h' ∨
  F.bandConstant * (F.sc.R : ℝ)^2 * Real.log F.sc.R <
    ((rec.filter (fun z => F.band c (4 * F.δ) z.1)).length : ℝ) ∨
  F.listEscape c rec ∨ F.fineTrigger c rec
end FineData

variable {T : Table (Cell d) I L} {i : I} {R N : ℕ} {c : Cell d} {C : Conc (Cell d)}
variable (P : CoverPolicy T i R N c C) (F : FineData d)
local notation "Word" => Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L
local notation "Y" => policyPath T i R N c C P

/-- State zero through state n inclusive, with only the first n proposal rows read. -/
noncomputable def through (w : Word) (n : ℕ) : List State :=
  stoppedRec (fun p => (policyAt P p).1) (n+1) ((List.ofFn w).take n)

theorem through_length (w : Word) (n : ℕ) : (through P w n).length = n+1 :=
  stoppedRec_length .. 

theorem through_eq_policy_record (w : Word) (n : ℕ)
    (fit : n ≤ N+1+(hScale (R:ℝ)+1)) :
    let state := policyAt P ((List.ofFn w).take n)
    through P w n = state.2 ++ [state.1] := by
  dsimp only
  let p := (List.ofFn w).take n
  have len : p.length = n := by rw [List.length_take,List.length_ofFn,min_eq_left fit]
  have record := policyAt_snd_eq _ _ _ P p
  change through P w n = (policyAt P p).2 ++ [(policyAt P p).1]
  rw [record]
  simp only [List.nil_append, len]
  unfold through stoppedRec
  rw [List.range_succ, List.map_append]
  simp only [List.map_cons,List.map_nil,List.take_take,min_self]
  simp only [p,List.take_take]

theorem through_take (w : Word) {k n : ℕ} (hk : k ≤ n) :
    (through P w n).take (k+1) = through P w k := by
  unfold through stoppedRec
  rw [← List.map_take, List.take_range, min_eq_left (by omega : k+1 ≤ n+1)]
  apply List.map_congr_left
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  simp only [List.take_take, min_eq_left (hjk.trans hk), min_eq_left hjk]

/-- Finite tree endpoint. Its last state is reached after exactly depth rows. -/
noncomputable def endpoint (w : Word) :=
  policyDepth P (padRestrict (N+1) (hScale (R:ℝ)+1) w)

private theorem depth_decided {A S : Type*} {D : ChildTest A S} {n : ℕ} {z : S}
    (p : ChildPolicy D n z) (w v : Fin n → A) (k : ℕ)
    (agr : ∀ j : Fin n, j.val < k → w j = v j) :
    policyDepth p w ≤ k ↔ policyDepth p v ≤ k := by
  induction p generalizing k with
  | finish => simp [policyDepth]
  | depart entry live next ih =>
    cases k with
    | zero => simp [policyDepth]
    | succ k =>
      have e : w 0 = v 0 := agr 0 (by simp)
      simp only [policyDepth, Nat.add_le_add_iff_right]
      rw [e]
      exact
        (ih (v 0) (Fin.tail w) (Fin.tail v) k (fun j hj => agr j.succ (by simpa using hj)))

noncomputable def terminal (w : Word) :=
  firstStop (fun n => F.interrupted c C (through P w n)) (endpoint P w)

noncomputable def clock := violationStop F.sc Y (terminal P F) F.centres

theorem clock_le_terminal (w : Word) : clock P F w ≤ terminal P F w := violationStop_le .. 
theorem terminal_le_endpoint (w : Word) : terminal P F w ≤ endpoint P w := firstStop_le .. 

theorem terminal_le_iff (w : Word) (n : ℕ) :
    terminal P F w ≤ n ↔ (∃ k ≤ n, F.interrupted c C (through P w k)) ∨ endpoint P w ≤ n :=
  firstStop_le_iff ..

theorem clock_le_iff (w : Word) (n : ℕ) : clock P F w ≤ n ↔
    (∃ k ≤ n, occViolated F.sc F.centres (Y w) k) ∨
    (∃ k ≤ n, F.interrupted c C (through P w k)) ∨ endpoint P w ≤ n := by
  unfold clock violationStop
  rw [firstStop_le_iff, terminal_le_iff]

theorem histData : HistData (fun s w => policyHist R w s) Y (clock P F) where
  pref := (policyHistData T i R N c C P F.sc F.centres).pref
  walk := (policyHistData T i R N c C P F.sc F.centres).walk
  stop := by
    intro n w v h
    have base := policyHistData T i R N c C P F.sc F.centres
    have ht (k : ℕ) (hk : k ≤ n) : through P w k = through P v k :=
      congrArg (stoppedRec (fun p => (policyAt P p).1) (k+1)) (base.pref k n w v hk h)
    have ho (k : ℕ) (hk : k ≤ n) := occViolated_congr F.sc F.centres
      (fun j hj => base.walk n w v h j (hj.trans hk))
    rw [clock_le_iff, clock_le_iff]
    have he := depth_decided P _ _ n (fun j hj => padRestrict_eq_of_take_eq w v n h j hj)
    change endpoint P w ≤ n ↔ endpoint P v ≤ n at he
    simp only [he]
    exact or_congr (exists_congr fun k => and_congr_right (ho k))
      (or_congr (exists_congr fun k => and_congr_right fun hk => by rw [ht k hk]) Iff.rfl)

theorem stoppingRule : ProposalStoppingRule (clock P F) :=
  proposalStoppingRule_of_stop _ (fun n w v h => (histData P F).stop n w v h)

theorem live {w : Word} {k : ℕ} (hk : k < clock P F w) :
    ¬ occViolated F.sc F.centres (Y w) k ∧ ¬ F.interrupted c C (through P w k) ∧ k < endpoint P w := by
  have h := mt (clock_le_iff P F w k).2 (not_le.mpr hk)
  exact ⟨fun v => h (.inl ⟨k, le_rfl, v⟩), fun v => h (.inr (.inl ⟨k, le_rfl, v⟩)),
    lt_of_not_ge (fun v => h (.inr (.inr v)))⟩

theorem clock_eq_iff (w : Word) (n : ℕ) :
    clock P F w = n ↔
      (∀ k < n, ¬ occViolated F.sc F.centres (Y w) k ∧
        ¬ F.interrupted c C (through P w k) ∧ k < endpoint P w) ∧
      (occViolated F.sc F.centres (Y w) n ∨ F.interrupted c C (through P w n) ∨ endpoint P w = n) := by
  constructor
  · rintro rfl
    refine ⟨fun k hk => live P F hk, ?_⟩
    rcases (clock_le_iff P F w _).1 le_rfl with ⟨k,hk,occ⟩ | ⟨k,hk,hit⟩ | ep
    · rcases hk.lt_or_eq with lt|rfl
      · exact ((live P F lt).1 occ).elim
      · exact .inl occ
    · rcases hk.lt_or_eq with lt|rfl
      · exact ((live P F lt).2.1 hit).elim
      · exact .inr (.inl hit)
    · exact .inr (.inr (le_antisymm ep ((clock_le_terminal P F w).trans (terminal_le_endpoint P F w))))
  · rintro ⟨prior,last⟩
    apply le_antisymm
    · apply (clock_le_iff P F w n).2
      rcases last with h|h|h
      · exact .inl ⟨n,le_rfl,h⟩
      · exact .inr (.inl ⟨n,le_rfl,h⟩)
      · exact .inr (.inr h.le)
    · by_contra! lt
      rcases (clock_le_iff P F w _).1 le_rfl with ⟨k,hk,h⟩ | ⟨k,hk,h⟩ | endBy
      · exact (prior k (lt_of_le_of_lt hk lt)).1 h
      · exact (prior k (lt_of_le_of_lt hk lt)).2.1 h
      · exact (not_le.mpr (prior _ lt).2.2) endBy

theorem through_get (w : Word) {j n : ℕ} (hj : j ≤ n) :
    (through P w n)[j]? = some (policyAt P ((List.ofFn w).take j)).1 := by
  rw [through, stoppedRec_getElem?_of_lt _ _ _ (by omega : j < n+1), List.take_take, min_eq_left hj]

/-- Every completed outer tile before the first interruption passes its own scale-s test.
The final tested state is b+h-1, observed using b+h-1 rows. -/
theorem band_window {w : Word} {b h : ℕ} {width : ℝ}
    (kind : (width = 4*F.δ ∧ h = (F.test F.coarse c).S.h) ∨
      (width = 5*F.sc.ξ ∧ h = (F.test F.coarse c).S.h'))
    (hh : 0 < h) (complete : b+h ≤ clock P F w)
    (start : F.band c width (policyAt P ((List.ofFn w).take b)).1.1) :
    (F.test F.coarse c).S.p * h ≤
      rc (fun j => Relaxed (F.test F.coarse c) (through P w (clock P F w)) j) b h := by
  let n := b+h-1
  have len : n+1 = b+h := by dsimp [n]; omega
  have bn : b ≤ n := by omega
  have small : n < clock P F w := by omega
  have no := (live P F small).2.1
  have pass : ¬ FailsAt (F.test F.coarse c) (through P w n) (F.test F.coarse c).S.p b h := by
    intro fail
    have v : F.bandFailure c (through P w n) width h :=
      ⟨b, by rw [through_length, len], _, through_get P w bn, start, fail⟩
    rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact no (.inr (.inl v))
    · exact no (.inr (.inr (.inl v)))
  have e := failsAt_take (F.test F.coarse c) (through P w (clock P F w))
    (F.test F.coarse c).S.p (show b+h ≤ n+1 by omega)
  rw [through_take P w small.le] at e
  have pass' := mt e.2 pass
  unfold FailsAt at pass'
  rwa [not_lt, relaxed_sum_eq_rc] at pass'

theorem fine_window_unflagged {w : Word} {n b last : ℕ} {x : Cell d}
    (before : n ≤ last) (nf : ¬ F.flagged (through P w n) x)
    (ends : b + (F.test F.sc.r x).S.h = n+1)
    (start : StartIn (F.test F.sc.r x) (through P w n) b)
    (inside : ∀ z ∈ (through P w n).drop b, z.1 ∈ Metric.closedBall x (4*(F.sc.r:ℝ)))
    (near : ∀ z ∈ (through P w n).drop b,
      Metric.ball z.1 ((F.test F.sc.r x).rho*(F.test F.sc.r x).S.R) ⊆
        Metric.closedBall x (4*(F.sc.r:ℝ))) :
    (F.test F.sc.r x).S.p * (F.test F.sc.r x).S.h ≤
      rc (fun j => Relaxed (F.test F.sc.r x) (through P w last) j) b
        (F.test F.sc.r x).S.h := by
  let record := through P w n
  let D := Metric.closedBall x (4*(F.sc.r:ℝ))
  let V := F.test F.sc.r x
  let p := record.take b
  let q := record.drop b
  have splitRec : p ++ q = record := List.take_append_drop ..
  have len : record.length = n+1 := through_length P w n
  have bp : p.length = b := by simp only [p,List.length_take,len]; omega
  have bq : q.length = V.S.h := by simp only [q,List.length_drop,len]; dsimp [V]; omega
  have ce : childTrace D p ++ q = F.childRecord record x := by
    change childTrace D p ++ q = childTrace D record
    rw [← splitRec]
    simp only [childTrace, List.filter_append]
    rw [List.filter_eq_self.mpr (fun z hz => decide_eq_true (inside z hz))]
  have nc : ((childTrace D p ++ q).filter
      (fun z => z.1 ∈ Metric.ball V.S.u V.S.R)).length < V.M := by
    rw [ce]
    change ((F.childRecord record x).filter
      (fun z => z.1 ∈ Metric.ball x F.sc.r)).length < V.M
    have ltHalf : ((F.childRecord record x).filter
      (fun z => z.1 ∈ Metric.ball x F.sc.r)).length < V.M / 2 :=
      lt_of_not_ge (fun h => nf (.inr h))
    omega
  have good : ¬ FailsAt V record V.S.p b V.S.h := by
    intro fails
    have flag := beforeCapFail_child_of_windowW V D p q [] bq inside near
      (by rwa [bp,splitRec]) (by rwa [bp,splitRec]) nc
    rw [List.append_nil, splitRec] at flag
    exact nf (.inl flag)
  have cast := failsAt_take V (through P w last) V.S.p ends.le
  rw [through_take P w before] at cast
  have pass := mt cast.2 good
  unfold FailsAt at pass
  rwa [not_lt, relaxed_sum_eq_rc] at pass

theorem fine_window {w : Word} {n b : ℕ} {x : Cell d}
    (before : n < clock P F w) (tracked : F.tracked c x)
    (outside : ∀ u ∈ F.centres, (F.sc.r : ℝ)/10 < dist (x-c) u)
    (ends : b + (F.test F.sc.r x).S.h = n+1)
    (start : StartIn (F.test F.sc.r x) (through P w n) b)
    (inside : ∀ z ∈ (through P w n).drop b, z.1 ∈ Metric.closedBall x (4*(F.sc.r:ℝ)))
    (near : ∀ z ∈ (through P w n).drop b,
      Metric.ball z.1 ((F.test F.sc.r x).rho*(F.test F.sc.r x).S.R) ⊆
        Metric.closedBall x (4*(F.sc.r:ℝ))) :
    (F.test F.sc.r x).S.p * (F.test F.sc.r x).S.h ≤
      rc (fun j => Relaxed (F.test F.sc.r x) (through P w (clock P F w)) j) b
        (F.test F.sc.r x).S.h := by
  exact fine_window_unflagged P F before.le
    (fun flag => (live P F before).2.1 (.inr (.inr (.inr (.inr (.inl ⟨x,tracked,flag,outside⟩))))))
    ends start inside near

/-- Tiling pays for one unfinished tile, allowing a different width at every start.
The premise is local on the interval and permits switching between fine and coarse tests. -/
theorem variable_tiles (ready : ℕ → Prop) (b H maxWidth : ℕ)
    (tiles : ∀ s, b ≤ s → s+maxWidth ≤ b+H → ∃ h, 0 < h ∧ h ≤ maxWidth ∧
      3*h ≤ 4*rc ready s h) :
    3*H ≤ 4*rc ready b H + 3*maxWidth := by
  induction H using Nat.strong_induction_on generalizing b with
  | h H ih =>
    by_cases enough : maxWidth ≤ H
    · obtain ⟨h, pos, fit, count⟩ := tiles b le_rfl (by omega)
      have rest := ih (H-h) (by omega) (b+h) (by
        intro s hs hs'
        exact tiles s (by omega) (by omega))
      have total : H = h+(H-h) := by omega
      have joined := rc_add ready b h (H-h)
      rw [← total] at joined
      omega
    · omega

theorem marked_local_density_of_tiles (ready : ℕ → Prop) (b H maxWidth : ℕ)
    (fit : 15*maxWidth ≤ H)
    (tiles : ∀ s, b ≤ s → s+maxWidth ≤ b+H → ∃ h, 0 < h ∧ h ≤ maxWidth ∧
      3*h ≤ 4*rc ready s h) :
    (13:ℝ)/20 * H ≤ rc ready b H := by
  have count := variable_tiles ready b H maxWidth tiles
  have : 13*H ≤ 20*rc ready b H := by omega
  have realCount : (13:ℝ)*(H:ℝ) ≤ 20*(rc ready b H:ℝ) := by exact_mod_cast this
  linarith

/-- First regional exit (including entry into a closed hole), comparison deadline,
or interruption at/after the entrance. The entrance and endpoint may coincide. -/
noncomputable def regionalEnd (σ : Word → ℕ) (m : ℕ) (D : Set (Cell d)) :=
  firstAfter σ (fun w n => clock P F w ≤ n ∨ Y w n ∉ D ∨ σ w + m ≤ n)

theorem regionalEnd_stop (σ : Word → ℕ)
    (hs : occupationStop (fun s w => policyHist R w s) σ) (m : ℕ) (D : Set (Cell d)) :
    occupationStop (fun s w => policyHist R w s) (regionalEnd P F σ m D) := by
  let hd := histData P F
  apply occupationStop_firstAfter hd.pref hs
  · intro n w v eq
    have deadline (u v : Word) (eq' : policyHist R u n = policyHist R v n)
        (h : σ u + m ≤ n) : σ v + m ≤ n := by
      have same := hs u v (hd.pref (σ u) n u v (by omega) eq')
      rwa [same]
    exact or_congr (hd.stop n w v eq) (or_congr (by rw [hd.walk n w v eq n le_rfl])
      ⟨deadline w v eq, deadline v w eq.symm⟩)
  · intro w
    exact ⟨σ w + m, by omega, .inr (.inr le_rfl)⟩

theorem through_regionalEnd_iff (σ : Word → ℕ) (m : ℕ) (D : Set (Cell d)) (w : Word)
    (active : σ w ≤ clock P F w) (j : ℕ) :
    σ w+j ≤ regionalEnd P F σ m D w ↔ j ≤ m ∧ σ w+j ≤ clock P F w ∧
      ∀ k < j, Y w (σ w+k) ∈ D := by
  classical
  let Q := fun (v : Word) (n : ℕ) => clock P F v ≤ n ∨ Y v n ∉ D ∨ σ v + m ≤ n
  change _ ≤ firstAfter σ Q w ↔ _
  have endSpec := firstAfter_spec σ Q (fun v => ⟨σ v+m, by omega, Or.inr (Or.inr le_rfl)⟩) w
  constructor
  · intro h
    have dm := firstAfter_le (Q := Q) (w := w) (Nat.le_add_right (σ w) m) (Or.inr (Or.inr le_rfl))
    have tm := firstAfter_le (Q := Q) active (Or.inl le_rfl)
    refine ⟨by omega, by omega, ?_⟩
    intro k hk
    by_contra no
    have early := firstAfter_le (Q := Q) (w := w) (Nat.le_add_right (σ w) k) (Or.inr (Or.inl no))
    omega
  · rintro ⟨hm, ht, stay⟩
    by_contra! lt
    obtain ⟨ge, endT | out | dead⟩ := endSpec
    · omega
    · have used : firstAfter σ Q w = σ w + (firstAfter σ Q w - σ w) := by omega
      exact out (used.symm ▸ stay (firstAfter σ Q w - σ w) (by omega))
    · omega

/-- The same half-open convention permits a departure into T even when the endpoint
violates a test or leaves the comparison region. -/
theorem arrival {w : Word} {b j : ℕ} (endAt : b+j = clock P F w)
    (J radius : ℝ) (step : ∀ (row : Rows I L) z, dist (tick T row z).1 z.1 ≤ J)
    (inside : radius+J ≤ 4*(R:ℝ)) (stay : ∀ k < j, ‖Y w (b+k)‖ ≤ radius) :
    Y w (clock P F w) = (run T (policyAt P ((List.ofFn w).take b)).1
      (((List.ofFn w).drop b).take j)).1 - c := by
  rw [← endAt]
  exact policyPath_eq_run T i R N c C P J radius step inside w b j stay

theorem clock_le_policyHorizon (w : Word) : clock P F w ≤ policyHorizon T i R N c C P w :=
  (clock_le_terminal P F w).trans ((terminal_le_endpoint P F w).trans (Nat.le_succ _))

/-- The first violation argument recovers the actual interrupted terminal tick inclusively. -/
theorem log_at_terminal {w : Word}
    (good : w ∉ occBadSet F.sc F.centres Y (clock P F)) :
    ¬ occViolated F.sc F.centres (Y w) (terminal P F w) :=
  not_violated_of_not_bad good

/-- A terminal excursion, including a tie with an outer exit, receives one. -/
theorem terminal_score (entry : Set (Cell d)) (radius : ℝ) (j : ℕ) (w : Word)
    (hit : clock P F w ≤ excEnd entry radius Y (clock P F) j w) :
    excScore entry radius Y (clock P F) R j w = 1 := if_pos (.inr (.inl hit))

/-- Exact incompatibility with the later parent record for this finite physical endpoint. -/
theorem matched_terminal_lt_impossible {J : ORRW.ParentWindowLocal.WindowInputs d}
    {Cex k₁ step : ℝ} {w : Word}
    (matchRec : RecordMatchW (fun p => (policyAt P p).1) (List.ofFn w) (endpoint P w)
        R c C Cex k₁ step J) : ¬ J.T ≤ terminal P F w :=
  fun h => (not_lt_of_ge (h.trans (terminal_le_endpoint P F w))) matchRec.hT

end OuterEntrance
end ORRW.Theorem11.Coupling
