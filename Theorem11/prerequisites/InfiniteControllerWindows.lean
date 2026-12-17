import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.ENat.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Task 40: from finite controller horizons to the full assertion `D(R)`.

Model.  `WRec Ω E` is a record on `Ω`: positions `Y ω j`, the relaxed-tick predicate `relaxed ω j` (which, as
in the manuscript, does not depend on the horizon: relaxation at tick `j` reads the record through `j`), and
the visit cap `cap ω : ℕ∞` (`⊤` when there are fewer than `M_R` visits).  `Tests E` holds the data of `D(R)`:
the centre `u`, radius `R`, exceptional-ball radius `ρ`, ball budget `k₁`, fraction `p`, window lengths `h`
(ordinary) and `h'` (fast) and the lattice of admissible centres.

For a bound `c : ℕ∞` on the end of windows:
 * `ordFailBy c`: some window `[j, j+h)` starting in `B(u,R)` and ending at or before `c` has relaxed fraction `< p`
   (a window ends *strictly before* tick `c` in the manuscript's tick numbering `j+h ≤ c`);
 * `fastFailBy c`: for every list of at most `k₁` lattice centres some window of length `h'` starting in `B(u,R)`
   outside all their balls, ending at or before `c`, has relaxed fraction `< p`.
The finite-horizon failure at terminal tick `T` is `failBy (min cap T)`; the full-record failure is
`failBy cap`.

Results:
 * `ordFailBy_mono`, `fastFailBy_mono`: failed completed windows persist on extension.
 * `relevant_finite`, `restrict_list`, `fastFailBy_iff_finite`: only the finite set of lattice centres whose
   balls meet `B(u,R)` matter; lists can be restricted to it.
 * `uniform_bound` and `fastFailBy_iff_horizon`: if every finite prefix admits a cover by `≤ k₁` balls, one list
   covers all failing starts (contrapositive: failure of all lists happens at a finite horizon).
 * `fullFail_eq_iUnion`: full-record failure is the increasing union of the finite-horizon failures.
 * `measurableSet_horizonFail`: each finite-horizon failure is measurable (from measurability of positions,
   relaxation and cap events).
 * `infinite_D` (export): a bound `ε` (e.g. `R^(-P_*)`) on every finite-horizon failure bounds the full-record failure,
   also when the cap is infinite; `infinite_D_rpow` is the instance `ε = ofReal (R^(-P_*))`.

## Remaining hypotheses (inputs)
The finite-horizon probability estimate `∀ T, P (horizonFail T) ≤ ε`; local finiteness of the lattice
(`hloc`); measurability of positions, relaxation and cap events; and that the relaxed predicate is
horizon-independent (built into `WRec`).
-/

open MeasureTheory Set Metric Filter
open scoped Classical ENNReal

namespace ORRW.InfiniteControllerWindows

/-- An abstract full record. -/
structure WRec (Ω E : Type*) where
  Y : Ω → ℕ → E
  relaxed : Ω → ℕ → Prop
  cap : Ω → ℕ∞

/-- The data of the assertion `D(R)`. -/
structure Tests (E : Type*) where
  u : E
  R : ℝ
  ρ : ℝ
  k₁ : ℕ
  p : ℝ
  h : ℕ
  h' : ℕ
  lat : Set E

variable {Ω E : Type*}

/-- Number of relaxed ticks among `j, …, j+h-1`. -/
noncomputable def WRec.frac (W : WRec Ω E) (ω : Ω) (j h : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico j (j + h), if W.relaxed ω i then (1 : ℝ) else 0

/-- The window of length `h` at `j` has relaxed fraction below `p`. -/
def WRec.Fails (W : WRec Ω E) (p : ℝ) (ω : Ω) (j h : ℕ) : Prop := W.frac ω j h < p * h

section Basic

variable [MeasurableSpace Ω]

theorem measurableSet_fails (S : Tests E) (W : WRec Ω E) (mrel : ∀ i, MeasurableSet {ω | W.relaxed ω i})
    (j h : ℕ) : MeasurableSet {ω | W.Fails S.p ω j h} := by
  have hm : Measurable (fun ω => ∑ i ∈ Finset.Ico j (j + h), if W.relaxed ω i then (1 : ℝ) else 0) :=
    Finset.measurable_sum _ (fun i _ => Measurable.ite (mrel i) measurable_const measurable_const)
  exact measurableSet_lt hm measurable_const

theorem measurableSet_end (W : WRec Ω E) (mcap : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) ≤ W.cap ω})
    (n T : ℕ) : MeasurableSet {ω | ((n : ℕ) : ℕ∞) ≤ min (W.cap ω) (T : ℕ∞)} := by
  have : {ω | ((n : ℕ) : ℕ∞) ≤ min (W.cap ω) (T : ℕ∞)} =
      {ω | ((n : ℕ) : ℕ∞) ≤ W.cap ω} ∩ {_ω | ((n : ℕ) : ℕ∞) ≤ (T : ℕ∞)} := by
    ext ω; simp [le_min_iff]
  rw [this]
  exact (mcap n).inter (MeasurableSet.const _)

end Basic

section Failures

variable [PseudoMetricSpace E]

/-- Ordinary-test failure by tick `c`. -/
def ordFailBy (S : Tests E) (W : WRec Ω E) (c : ℕ∞) (ω : Ω) : Prop :=
  ∃ j : ℕ, ((j + S.h : ℕ) : ℕ∞) ≤ c ∧ W.Y ω j ∈ ball S.u S.R ∧ W.Fails S.p ω j S.h

/-- One failing fast window for the list `L` of exceptional centres. -/
def Witness (S : Tests E) (W : WRec Ω E) (c : ℕ∞) (ω : Ω) (L : Finset E) : Prop :=
  ∃ j : ℕ, ((j + S.h' : ℕ) : ℕ∞) ≤ c ∧ W.Y ω j ∈ ball S.u S.R ∧
    (∀ x ∈ L, W.Y ω j ∉ ball x S.ρ) ∧ W.Fails S.p ω j S.h'

/-- Fast-test failure by tick `c`: no list of `≤ k₁` lattice centres covers all failing starts. -/
def fastFailBy (S : Tests E) (W : WRec Ω E) (c : ℕ∞) (ω : Ω) : Prop :=
  ∀ L : Finset E, (↑L : Set E) ⊆ S.lat → L.card ≤ S.k₁ → Witness S W c ω L

/-- Failure of `D` by tick `c`. -/
def failBy (S : Tests E) (W : WRec Ω E) (c : ℕ∞) (ω : Ω) : Prop :=
  ordFailBy S W c ω ∨ fastFailBy S W c ω

/-- Failure on the finite-horizon record with terminal tick `T`. -/
def horizonFail (S : Tests E) (W : WRec Ω E) (T : ℕ) (ω : Ω) : Prop :=
  failBy S W (min (W.cap ω) (T : ℕ∞)) ω

/-- Failure on the full record. -/
def fullFail (S : Tests E) (W : WRec Ω E) (ω : Ω) : Prop := failBy S W (W.cap ω) ω

/-! ### Permanence of failure -/

theorem ordFailBy_mono (S : Tests E) (W : WRec Ω E) {c c' : ℕ∞} (hc : c ≤ c') {ω : Ω}
    (h : ordFailBy S W c ω) : ordFailBy S W c' ω := by
  obtain ⟨j, hj, hy, hf⟩ := h
  exact ⟨j, hj.trans hc, hy, hf⟩

theorem witness_mono (S : Tests E) (W : WRec Ω E) {c c' : ℕ∞} (hc : c ≤ c') {ω : Ω} {L : Finset E}
    (h : Witness S W c ω L) : Witness S W c' ω L := by
  obtain ⟨j, hj, hy, ho, hf⟩ := h
  exact ⟨j, hj.trans hc, hy, ho, hf⟩

theorem fastFailBy_mono (S : Tests E) (W : WRec Ω E) {c c' : ℕ∞} (hc : c ≤ c') {ω : Ω}
    (h : fastFailBy S W c ω) : fastFailBy S W c' ω :=
  fun L hL hk => witness_mono S W hc (h L hL hk)

theorem failBy_mono (S : Tests E) (W : WRec Ω E) {c c' : ℕ∞} (hc : c ≤ c') {ω : Ω}
    (h : failBy S W c ω) : failBy S W c' ω :=
  h.imp (ordFailBy_mono S W hc) (fastFailBy_mono S W hc)

theorem horizonFail_mono (S : Tests E) (W : WRec Ω E) {T T' : ℕ} (hT : T ≤ T') {ω : Ω}
    (h : horizonFail S W T ω) : horizonFail S W T' ω :=
  failBy_mono S W (min_le_min le_rfl (by exact_mod_cast hT)) h

/-! ### Only finitely many centres matter -/

/-- The lattice centres whose exceptional ball meets `B(u,R)`. -/
def relevant (S : Tests E) : Set E := {x | x ∈ S.lat ∧ (ball x S.ρ ∩ ball S.u S.R).Nonempty}

theorem relevant_finite (S : Tests E) (hloc : ∀ (x : E) (r : ℝ), (S.lat ∩ closedBall x r).Finite) :
    (relevant S).Finite := by
  refine (hloc S.u (S.R + S.ρ)).subset ?_
  rintro x ⟨hx, y, hy1, hy2⟩
  refine ⟨hx, ?_⟩
  rw [mem_closedBall, dist_comm]
  have h1 : dist y x < S.ρ := mem_ball.1 hy1
  have h2 : dist y S.u < S.R := mem_ball.1 hy2
  have := dist_triangle S.u y x
  rw [dist_comm S.u y] at this
  linarith

/-- Restricting a list to the relevant centres does not change which starts of `B(u,R)` it covers. -/
theorem restrict_list (S : Tests E) {L : Finset E} {y : E} (hy : y ∈ ball S.u S.R)
    (h : ∀ x ∈ L.filter (· ∈ relevant S), y ∉ ball x S.ρ) (hL : (↑L : Set E) ⊆ S.lat) :
    ∀ x ∈ L, y ∉ ball x S.ρ := by
  intro x hx hxy
  exact h x (Finset.mem_filter.2 ⟨hx, hL hx, y, hxy, hy⟩) hxy

/-- The finite family of admissible lists made of relevant centres. -/
noncomputable def lists (S : Tests E) (hfin : (relevant S).Finite) : Finset (Finset E) :=
  (hfin.toFinset.powerset).filter (fun L => L.card ≤ S.k₁)

theorem fastFailBy_iff_finite (S : Tests E) (W : WRec Ω E) (hfin : (relevant S).Finite) (c : ℕ∞)
    (ω : Ω) : fastFailBy S W c ω ↔ ∀ L ∈ lists S hfin, Witness S W c ω L := by
  constructor
  · intro h L hL
    obtain ⟨hsub, hk⟩ := Finset.mem_filter.1 hL
    refine h L (fun x hx => ?_) hk
    exact (hfin.mem_toFinset.1 (Finset.mem_powerset.1 hsub hx)).1
  · intro h L hLlat hk
    have hmem : L.filter (· ∈ relevant S) ∈ lists S hfin := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (fun x hx => ?_),
        (Finset.card_filter_le _ _).trans hk⟩
      exact hfin.mem_toFinset.2 (Finset.mem_filter.1 hx).2
    obtain ⟨j, hj, hy, ho, hf⟩ := h _ hmem
    exact ⟨j, hj, hy, restrict_list S hy ho hLlat, hf⟩

/-! ### Finite prefixes: a single list -/

theorem uniform_bound {ι : Type*} (Λ : Finset ι) (Q : ι → ℕ → Prop)
    (mono : ∀ i n m, n ≤ m → Q i n → Q i m) (h : ∀ i ∈ Λ, ∃ n, Q i n) :
    ∃ N, ∀ i ∈ Λ, Q i N := by
  induction Λ using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨n, hn⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max N n, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ (le_max_right _ _) hn
    · exact mono _ _ _ (le_max_left _ _) (hN i hi)

theorem ordFailBy_iff_horizon (S : Tests E) (W : WRec Ω E) (c : ℕ∞) (ω : Ω) :
    ordFailBy S W c ω ↔ ∃ T : ℕ, ordFailBy S W (min c (T : ℕ∞)) ω := by
  constructor
  · rintro ⟨j, hj, hy, hf⟩
    exact ⟨j + S.h, j, le_min hj le_rfl, hy, hf⟩
  · rintro ⟨T, h⟩
    exact ordFailBy_mono S W (min_le_left _ _) h

/-- **Failure of the fast test is decided at a finite horizon**: if all lists of `≤ k₁` balls fail to cover
the failing starts of the full record, they already fail on some finite prefix; equivalently, if every finite
prefix admits a cover, one list covers all failing starts. -/
theorem fastFailBy_iff_horizon (S : Tests E) (W : WRec Ω E) (hfin : (relevant S).Finite) (c : ℕ∞)
    (ω : Ω) : fastFailBy S W c ω ↔ ∃ T : ℕ, fastFailBy S W (min c (T : ℕ∞)) ω := by
  constructor
  · intro h
    rw [fastFailBy_iff_finite S W hfin] at h
    obtain ⟨N, hN⟩ := uniform_bound (lists S hfin) (fun L n => Witness S W (min c (n : ℕ∞)) ω L)
      (fun L n m hnm => witness_mono S W (min_le_min le_rfl (by exact_mod_cast hnm)))
      (fun L hL => by
        obtain ⟨j, hj, hy, ho, hf⟩ := h L hL
        exact ⟨j + S.h', j, le_min hj le_rfl, hy, ho, hf⟩)
    exact ⟨N, (fastFailBy_iff_finite S W hfin _ ω).2 hN⟩
  · rintro ⟨T, h⟩
    exact fastFailBy_mono S W (min_le_left _ _) h

/-- **Full-record failure is the union of the finite-horizon failures.** -/
theorem fullFail_iff (S : Tests E) (W : WRec Ω E) (hfin : (relevant S).Finite) (ω : Ω) :
    fullFail S W ω ↔ ∃ T : ℕ, horizonFail S W T ω := by
  constructor
  · rintro (h | h)
    · obtain ⟨T, hT⟩ := (ordFailBy_iff_horizon S W _ ω).1 h
      exact ⟨T, Or.inl hT⟩
    · obtain ⟨T, hT⟩ := (fastFailBy_iff_horizon S W hfin _ ω).1 h
      exact ⟨T, Or.inr hT⟩
  · rintro ⟨T, h⟩
    exact failBy_mono S W (min_le_left _ _) h

theorem fullFail_eq_iUnion (S : Tests E) (W : WRec Ω E) (hfin : (relevant S).Finite) :
    {ω | fullFail S W ω} = ⋃ T : ℕ, {ω | horizonFail S W T ω} := by
  ext ω
  rw [mem_setOf_eq, mem_iUnion]
  exact fullFail_iff S W hfin ω

/-! ### Measurability and the probability bound -/

section Measure

variable [MeasurableSpace Ω] [MeasurableSpace E] [OpensMeasurableSpace E]

theorem measurableSet_witness (S : Tests E) (W : WRec Ω E) (T : ℕ)
    (mY : ∀ j, Measurable (fun ω => W.Y ω j)) (mrel : ∀ i, MeasurableSet {ω | W.relaxed ω i})
    (mcap : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) ≤ W.cap ω}) (L : Finset E) :
    MeasurableSet {ω | Witness S W (min (W.cap ω) (T : ℕ∞)) ω L} := by
  have : {ω | Witness S W (min (W.cap ω) (T : ℕ∞)) ω L} =
      ⋃ j : ℕ, ({ω | ((j + S.h' : ℕ) : ℕ∞) ≤ min (W.cap ω) (T : ℕ∞)} ∩
        (((fun ω => W.Y ω j) ⁻¹' ball S.u S.R) ∩
        ((⋂ x ∈ L, ((fun ω => W.Y ω j) ⁻¹' (ball x S.ρ)ᶜ)) ∩
        {ω | W.Fails S.p ω j S.h'}))) := by
    ext ω; simp [Witness]
  rw [this]
  refine MeasurableSet.iUnion (fun j => (measurableSet_end W mcap _ _).inter
    ((mY j measurableSet_ball).inter
      ((Finset.measurableSet_biInter L (fun x _ => (mY j) measurableSet_ball.compl)).inter
        (measurableSet_fails S W mrel _ _))))

theorem measurableSet_horizonFail (S : Tests E) (W : WRec Ω E) (hfin : (relevant S).Finite) (T : ℕ)
    (mY : ∀ j, Measurable (fun ω => W.Y ω j)) (mrel : ∀ i, MeasurableSet {ω | W.relaxed ω i})
    (mcap : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) ≤ W.cap ω}) :
    MeasurableSet {ω | horizonFail S W T ω} := by
  have hord : MeasurableSet {ω | ordFailBy S W (min (W.cap ω) (T : ℕ∞)) ω} := by
    have : {ω | ordFailBy S W (min (W.cap ω) (T : ℕ∞)) ω} =
        ⋃ j : ℕ, ({ω | ((j + S.h : ℕ) : ℕ∞) ≤ min (W.cap ω) (T : ℕ∞)} ∩
          (((fun ω => W.Y ω j) ⁻¹' ball S.u S.R) ∩ {ω | W.Fails S.p ω j S.h})) := by
      ext ω; simp [ordFailBy]
    rw [this]
    exact MeasurableSet.iUnion (fun j => (measurableSet_end W mcap _ _).inter
      ((mY j measurableSet_ball).inter (measurableSet_fails S W mrel _ _)))
  have hfast : MeasurableSet {ω | fastFailBy S W (min (W.cap ω) (T : ℕ∞)) ω} := by
    have : {ω | fastFailBy S W (min (W.cap ω) (T : ℕ∞)) ω} =
        ⋂ L ∈ lists S hfin, {ω | Witness S W (min (W.cap ω) (T : ℕ∞)) ω L} := by
      ext ω
      simp only [mem_setOf_eq, mem_iInter]
      exact fastFailBy_iff_finite S W hfin _ ω
    rw [this]
    exact Finset.measurableSet_biInter _ (fun L _ => measurableSet_witness S W T mY mrel mcap L)
  exact hord.union hfast

end Measure

section Export

variable [MeasurableSpace Ω]

/-- **From finite horizons to the full record** (export).  A bound `ε` on the failure probability at every
finite horizon (the finite-horizon form of `D(R)`) bounds the failure of the full record, including records
whose cap is infinite. -/
theorem infinite_D (S : Tests E) (W : WRec Ω E) (hloc : ∀ (x : E) (r : ℝ), (S.lat ∩ closedBall x r).Finite)
    (P : Measure Ω) (ε : ℝ≥0∞) (hε : ∀ T : ℕ, P {ω | horizonFail S W T ω} ≤ ε) :
    P {ω | fullFail S W ω} ≤ ε := by
  have hfin := relevant_finite S hloc
  rw [fullFail_eq_iUnion S W hfin]
  have hmono : Monotone (fun T : ℕ => {ω | horizonFail S W T ω}) :=
    fun T T' hT ω h => horizonFail_mono S W hT h
  exact hmono.measure_iUnion.trans_le (iSup_le hε)

/-- The instance `ε = R^(-P_*)` of the manuscript. -/
theorem infinite_D_rpow (S : Tests E) (W : WRec Ω E)
    (hloc : ∀ (x : E) (r : ℝ), (S.lat ∩ closedBall x r).Finite) (P : Measure Ω) (R Pstar : ℝ)
    (hε : ∀ T : ℕ, P {ω | horizonFail S W T ω} ≤ ENNReal.ofReal (R ^ (-Pstar))) :
    P {ω | fullFail S W ω} ≤ ENNReal.ofReal (R ^ (-Pstar)) :=
  infinite_D S W hloc P _ hε

end Export


end Failures

#print axioms ORRW.InfiniteControllerWindows.fastFailBy_iff_horizon
#print axioms ORRW.InfiniteControllerWindows.fullFail_eq_iUnion
#print axioms ORRW.InfiniteControllerWindows.measurableSet_horizonFail
#print axioms ORRW.InfiniteControllerWindows.infinite_D
#print axioms ORRW.InfiniteControllerWindows.infinite_D_rpow

end ORRW.InfiniteControllerWindows
