import DeterministicTrialLists
import JointChildFailure
import WeightedTrials

/-!
# Coarse and fine triggers in the periodic-lattice controller

The two monitors count visits and test failure through the current proposal
tick, including a tick that coincides with the visit cap or horizon. The
catalogue is fixed before the proposals are sampled. A list selected from
terminal flags is used only in an inclusion into a union of fixed-list events.

`controllerTriggers` proves the bound `3 * R ^ (-P - 5)`. Its inputs are
the valid-annulus construction, geometric packing and the Brownian escape
witnesses, the first-violation bound, and the observed trial reports and
conditional moments. The continuation estimates after the inner hit enter
through those moments. Each scale's separated child failures are bounded
by `fullChildFailure_half` using the established joint-failure theorem.
-/

open MeasureTheory Finset
open ORRW.DeterministicTrialLists
open ORRW.Theorem11.Coupling ORRW.Theorem11.Occupation
open scoped BigOperators
open scoped Classical

namespace ORRW.ControllerTriggers

section Flags

variable {J : Type*}

/-- Inner balls of all tracked centres can overlap. A visit is therefore
recorded separately for each centre until a separated trial list is fixed. -/
structure Record (J : Type*) where
  failedNow : ℕ → J → Prop
  visits : ℕ → J → Prop

def Record.failed (W : Record J) (t : ℕ) (j : J) : Prop :=
  ∃ s ≤ t, W.failedNow s j

noncomputable def Record.visitsThrough (W : Record J) (t : ℕ) (j : J) : ℕ :=
  ((range (t + 1)).filter fun s => W.visits s j).card

def Record.flagged (W : Record J) (L t : ℕ) (j : J) : Prop :=
  W.failed t j ∨ L ≤ W.visitsThrough t j

noncomputable def Record.flags (W : Record J) (tracked : Finset J) (L t : ℕ) : Finset J :=
  tracked.filter (W.flagged L t)

theorem Record.failed_mono (W : Record J) {s t : ℕ} (hst : s ≤ t) {j : J} :
    W.failed s j → W.failed t j := by
  rintro ⟨i, his, hi⟩
  exact ⟨i, his.trans hst, hi⟩

theorem Record.visitsThrough_mono (W : Record J) (j : J) {s t : ℕ} (hst : s ≤ t) :
    W.visitsThrough s j ≤ W.visitsThrough t j :=
  card_le_card (filter_subset_filter _ (range_mono (Nat.succ_le_succ hst)))

theorem Record.flagged_mono (W : Record J) {L s t : ℕ} (hst : s ≤ t) {j : J} :
    W.flagged L s j → W.flagged L t j :=
  Or.imp (W.failed_mono hst) (fun h => h.trans (W.visitsThrough_mono j hst))

theorem Record.flags_mono (W : Record J) (tracked : Finset J) {L s t : ℕ} (hst : s ≤ t) :
    W.flags tracked L s ⊆ W.flags tracked L t := by
  intro j hj
  obtain ⟨htrack, hflag⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨htrack, W.flagged_mono hst hflag⟩

theorem Record.spent_of_flagged_of_not_failed (W : Record J) {L t : ℕ} {j : J}
    (hf : W.flagged L t j) (hn : ¬W.failed t j) :
    L ≤ W.visitsThrough t j :=
  hf.resolve_left hn

theorem Record.newFlag (W : Record J) {L t : ℕ} {j : J}
    (now : W.flagged L (t + 1) j) (old : ¬W.flagged L t j) :
    W.failedNow (t + 1) j ∨ W.visits (t + 1) j := by
  rcases now with fail | spent
  · obtain ⟨s, hst, hs⟩ := fail
    by_cases h : s ≤ t
    · exact (old (Or.inl ⟨s, h, hs⟩)).elim
    · have : s = t + 1 := by omega
      exact Or.inl (this ▸ hs)
  · by_cases h : W.visits (t + 1) j
    · exact Or.inr h
    · exfalso
      apply old ∘ Or.inr
      simpa only [Record.visitsThrough, range_succ, filter_insert, if_neg h] using spent

end Flags

section Geometry

variable {X J : Type*} [PseudoMetricSpace X]

def separated (centre : J → X) (ell : ℝ) (S : Finset J) : Prop :=
  (↑S : Set J).Pairwise fun i j => ell ≤ dist (centre i) (centre j)

def NearNet (centre : J → X) (ell : ℝ) (S : Finset J) (j : J) : Prop :=
  ∃ i ∈ S, dist (centre j) (centre i) < ell

/-- A maximum separated subset covers the original finite set by open
balls of the separation radius. -/
theorem exists_separated_net (centre : J → X) {ell : ℝ} (hell : 0 < ell) (F : Finset J) :
    ∃ S ⊆ F, separated centre ell S ∧ ∀ j ∈ F, NearNet centre ell S j := by
  classical
  let candidates := F.powerset.filter (separated centre ell)
  have nonempty : candidates.Nonempty := ⟨∅, by simp [candidates, separated]⟩
  obtain ⟨S, hS, largest⟩ := candidates.exists_max_image card nonempty
  have hS' := mem_filter.mp hS
  have subset := mem_powerset.mp hS'.1
  refine ⟨S, subset, hS'.2, ?_⟩
  intro j hj
  by_contra missed
  have hnot : j ∉ S := fun hjS => missed ⟨j, hjS, by simpa using hell⟩
  have hfar (i : J) (hi : i ∈ S) : ell ≤ dist (centre j) (centre i) :=
    le_of_not_gt fun h => missed ⟨i, hi, h⟩
  have hsep : separated centre ell (insert j S) := by
    intro i hi i' hi' ne
    rw [coe_insert, Set.mem_insert_iff] at hi hi'
    rcases hi with rfl | hi
    · rcases hi' with rfl | hi'
      · exact (ne rfl).elim
      · exact hfar _ hi'
    · rcases hi' with rfl | hi'
      · rw [dist_comm]
        exact hfar _ hi
      · exact hS'.2 hi hi' ne
  have bigger := largest (insert j S)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj subset), hsep⟩)
  rw [card_insert_of_not_mem hnot] at bigger
  omega

def Trigger (centre : J → X) (ell : ℝ) (k : ℕ) (F : Finset J) : Prop :=
  ∃ S ⊆ F, k ≤ S.card ∧ separated centre ell S

noncomputable def triggerTick (W : Record J) (tracked : Finset J)
    (centre : J → X) (ell : ℝ) (k L deadline : ℕ) : ℕ :=
  firstRecordTick (fun s => Trigger centre ell k (W.flags tracked L s)) deadline

theorem triggerTick_spec (W : Record J) (tracked : Finset J) (centre : J → X)
    (ell : ℝ) (k L deadline : ℕ) :
    let t := triggerTick W tracked centre ell k L deadline
    t ≤ deadline ∧
      (∀ s < t, ¬Trigger centre ell k (W.flags tracked L s)) ∧
      (t < deadline → Trigger centre ell k (W.flags tracked L t)) :=
  firstRecordTick_spec _ _

/-- At a cap or horizon, the trigger is tested on the flags including
that tick. The deadline wins only as a time, not as a test result. -/
theorem triggerTick_detects (W : Record J) (tracked : Finset J) (centre : J → X)
    (ell : ℝ) (k L deadline : ℕ) {s : ℕ} (hs : s ≤ deadline)
    (hit : Trigger centre ell k (W.flags tracked L s)) :
    Trigger centre ell k (W.flags tracked L (triggerTick W tracked centre ell k L deadline)) := by
  obtain ⟨hend, before, hitEarly⟩ := triggerTick_spec W tracked centre ell k L deadline
  rcases hend.lt_or_eq with hlt | heq
  · exact hitEarly hlt
  · have eq : s = deadline := by
      apply hs.antisymm
      by_contra! h
      exact before s (by simpa only [heq] using h) hit
    simpa only [heq, eq] using hit

/-- Old flags need fewer than the trigger threshold's balls. A single
additional ball covers every flag appearing on the same tick. -/
theorem cover_at_trigger (centre : J → X) {ell : ℝ} (hell : 0 < ell)
    (k : ℕ) (old current : Finset J) (x : X) (noOld : ¬Trigger centre ell k old)
    (newNear : ∀ j ∈ current, j ∉ old → dist (centre j) x ≤ 2 * ell) :
    ∃ B : Finset X, B.card ≤ k + 1 ∧
      ∀ j ∈ current, ∃ y ∈ B, dist (centre j) y < 10 * ell := by
  classical
  obtain ⟨S, hsub, sep, net⟩ := exists_separated_net centre hell old
  have hcard : S.card < k := lt_of_not_ge fun h => noOld ⟨S, hsub, h, sep⟩
  refine ⟨insert x (S.image centre), ?_, ?_⟩
  · exact (card_insert_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans hcard.le) 1)
  · intro j hj
    by_cases was : j ∈ old
    · obtain ⟨i, hi, near⟩ := net j was
      exact ⟨centre i, mem_insert_of_mem (mem_image_of_mem _ hi), by linarith⟩
    · exact ⟨x, mem_insert_self _ _, by linarith [newNear j hj was]⟩

/-- A subset of at least `k` separated failures yields one of the ordered
tuples in the joint child-failure estimate. -/
theorem exists_failure_tuple (centre : J → X) (ell : ℝ) (W : Record J) {t k : ℕ}
    {S : Finset J} (hcard : k ≤ S.card) (hsep : separated centre (100 * ell) S)
    (hell : 0 ≤ ell) (hfail : ∀ j ∈ S, W.failed t j) :
    ∃ f : Fin k → J, Function.Injective f ∧
      (∀ i j, i ≠ j → 30 * ell ≤ dist (centre (f i)) (centre (f j))) ∧
      ∀ i, W.failed t (f i) := by
  classical
  let e := Fintype.equivFinOfCardEq (α := S) (Fintype.card_coe S)
  let lift (i : Fin k) : S := e.symm (Fin.castLE hcard i)
  let f (i : Fin k) : J := lift i
  have hf : Function.Injective f := Subtype.val_injective.comp
    (e.symm.injective.comp (Fin.castLE_injective hcard))
  exact ⟨f, hf, fun i j ne => (by linarith : 30 * ell ≤ 100 * ell).trans
    (hsep (lift i).property (lift j).property (fun eq => ne (hf eq))),
    fun i => hfail (f i) (lift i).property⟩

end Geometry

section Slots

variable {A : Type*} {n : ℕ}

abbrev Occupied (slots : Fin n → Option A) := {i : Fin n // (slots i).isSome}

def readSlot (slots : Fin n → Option A) (i : Occupied slots) : A :=
  (slots i.val).get i.property

/-- A finite list with at most `n` entries has a code with exactly those
entries as its occupied slots. -/
theorem encodeSlots {ι : Type*} [Fintype ι] (h : Fintype.card ι ≤ n) (value : ι → A) :
    ∃ slots : Fin n → Option A, ∃ e : ι ≃ Occupied slots,
      ∀ i, readSlot slots (e i) = value i := by
  classical
  let f := Fintype.equivFin ι
  let slots (i : Fin n) : Option A :=
    if hi : i.val < Fintype.card ι then some (value (f.symm ⟨i.val, hi⟩)) else none
  have occupied (i : Fin n) : (slots i).isSome ↔ i.val < Fintype.card ι := by
    by_cases hi : i.val < Fintype.card ι <;> simp [slots, hi]
  let g : Fin (Fintype.card ι) ≃ Occupied slots :=
    { toFun := fun i => ⟨Fin.castLE h i, (occupied _).2 i.isLt⟩
      invFun := fun i => ⟨i.val.val, (occupied _).1 i.property⟩
      left_inv := fun i => Fin.ext (by rfl)
      right_inv := fun i => Subtype.ext (Fin.ext (by rfl)) }
  refine ⟨slots, f.trans g, ?_⟩
  intro i
  have hs : slots (Fin.castLE h (f i)) = some (value i) := by
    simp [slots, (f i).isLt]
  simp [readSlot, g, hs]

end Slots

section Catalogue

variable {Ω X J Pt Tag : Type*} [PseudoMetricSpace X]

/-- A test uses all tracked flags for its net. The trigger may look at a
smaller set, as in the coarse test. The deadline includes the cap, horizon
and, for a fine test, a possible observed annulus violation. -/
structure Test (Ω J : Type*) where
  record : Ω → Record J
  tracked : Finset J
  triggerRegion : Finset J
  triggerSubset : triggerRegion ⊆ tracked
  ell : ℝ
  spend : ℕ
  threshold : ℕ
  deadline : Ω → ℕ

noncomputable def Test.stop (D : Test Ω J) (centre : J → X) (ω : Ω) : ℕ :=
  triggerTick (D.record ω) D.triggerRegion centre D.ell D.threshold D.spend (D.deadline ω)

def Test.hit (D : Test Ω J) (centre : J → X) (ω : Ω) : Prop :=
  Trigger centre D.ell D.threshold
    ((D.record ω).flags D.triggerRegion D.spend (D.stop centre ω))

noncomputable def Test.finalFlags (D : Test Ω J) (centre : J → X) (ω : Ω) : Finset J :=
  (D.record ω).flags D.tracked D.spend (D.stop centre ω)

theorem Test.trigger_on_finalFlags (D : Test Ω J) (centre : J → X) {ω : Ω}
    (hit : D.hit centre ω) : Trigger centre D.ell D.threshold (D.finalFlags centre ω) := by
  obtain ⟨S, sub, k, apart⟩ := hit
  refine ⟨S, sub.trans ?_, k, apart⟩
  exact filter_subset_filter _ D.triggerSubset

/-- The covering statement at a test's terminal tick. The input concerns
the positions of the newly flagged centres, including at tick zero. -/
theorem Test.cover (D : Test Ω J) (centre : J → X) (ω : Ω)
    (ellPos : 0 < D.ell) (kPos : 0 < D.threshold) (x : X)
    (near : let t := D.stop centre ω
      ∀ j ∈ (D.record ω).flags D.triggerRegion D.spend t,
        (t = 0 ∨ ¬(D.record ω).flagged D.spend (t - 1) j) →
        dist (centre j) x ≤ 2 * D.ell) :
    ∃ B : Finset X, B.card ≤ D.threshold + 1 ∧
      ∀ j ∈ (D.record ω).flags D.triggerRegion D.spend (D.stop centre ω),
        ∃ y ∈ B, dist (centre j) y < 10 * D.ell := by
  let t := D.stop centre ω
  let W := D.record ω
  by_cases hz : t = 0
  · exact cover_at_trigger centre ellPos D.threshold ∅ _ x
      (by simp [Trigger, kPos.not_le]) (fun j hj _ => near j hj (Or.inl hz))
  · have hprev : t - 1 < t := by omega
    have noOld := (triggerTick_spec W D.triggerRegion centre D.ell D.threshold D.spend
      (D.deadline ω)).2.1 (t - 1) hprev
    apply cover_at_trigger centre ellPos D.threshold _ _ x noOld
    intro j hj notOld
    exact near j hj (Or.inr fun f => notOld (mem_filter.mpr ⟨(mem_filter.mp hj).1, f⟩))

/-- The output of the Brownian escape-weight theorem and the geometric packing
estimates for the trigger flag set. The estimates are for the selected
geometry. The actual proposal law is used later, for each fixed code. -/
structure EscapeWitness (centre : J → X) (point : J → Pt → X)
    (F : Finset J) (ell c : ℝ) (k Jp : ℕ) (supports : J → X → ℝ → Prop) where
  centres : Finset J
  subset : centres ⊆ F
  apart : separated centre (100 * ell) centres
  size : centres.card ≤ Jp
  original : J → X
  raw : J → ℝ
  raw0 : ∀ j, 0 ≤ raw j
  raw1 : ∀ j, raw j ≤ 1
  supports_lower : ∀ j ∈ centres, ∀ a, 0 ≤ a → a ≤ raw j → supports j (original j) a
  mass : c * Real.sqrt k ≤ ∑ j ∈ centres, raw j
  outside : ∀ i ∈ centres, ∀ j ∈ F, 16 * ell ≤ dist (original i) (centre j)
  snap : ∀ i ∈ centres, ∃ p, dist (point i p) (original i) ≤ (1 / ell ^ 2) / 2 ∧
    dist (point i p) (centre i) = 16 * ell

abbrev Code (Tag J Pt : Type*) (Jstar Jp M : ℕ) := ListCode Tag J Pt Jstar Jp M

variable {Jstar Jp M : ℕ}

abbrev Terms (l : Code Tag J Pt Jstar Jp M) := Occupied l.2.2
abbrev term (l : Code Tag J Pt Jstar Jp M) (i : Terms l) := readSlot l.2.2 i

def termCentre (l : Code Tag J Pt Jstar Jp M) (i : Terms l) : J := (term l i).1

def termPoint (point : J → Pt → X) (l : Code Tag J Pt Jstar Jp M) (i : Terms l) : X :=
  point (termCentre l i) (term l i).2.1

noncomputable def roundedWeight (l : Code Tag J Pt Jstar Jp M) (i : Terms l) : ℝ :=
  ((term l i).2.2.val : ℝ) / M

def NetCovers (centre : J → X) (l : Code Tag J Pt Jstar Jp M) (ell : ℝ) (j : J) : Prop :=
  ∃ i : Fin Jstar, ∃ h, l.2.1 i = some h ∧ dist (centre j) (centre h) < ell / 10

def FlagClear (centre : J → X) (point : J → Pt → X)
    (l : Code Tag J Pt Jstar Jp M) (ell : ℝ) (F : Finset J) : Prop :=
  (∀ j ∈ F, NetCovers centre l ell j) ∧
  (∀ i : Terms l, ∀ j ∈ F, 16 * ell - 1 / ell ^ 2 ≤ dist (centre j) (termPoint point l i))

/-- The deterministic code can be supplied with one fixed escape
geometry. It need not be the flag set of a later path using the code. -/
structure CodeGeometry (centre : J → X) (point : J → Pt → X)
    (l : Code Tag J Pt Jstar Jp M) (ell : ℝ) (F : Finset J) where
  original : Terms l → X
  centres : ∀ i, termCentre l i ∈ F
  injective : Function.Injective (termCentre l)
  apart : ∀ i j : Terms l, i ≠ j → 100 * ell ≤ dist (centre (termCentre l i)) (centre (termCentre l j))
  sphere : ∀ i, dist (termPoint point l i) (centre (termCentre l i)) = 16 * ell
  snap : ∀ i, dist (termPoint point l i) (original i) ≤ (1 / ell ^ 2) / 2
  outside : ∀ i, ∀ j ∈ F, 16 * ell ≤ dist (original i) (centre j)

/-- From the final flags, remove failed centres, round the retained
weights, snap to the tangent spheres and encode both the net and the
retained list. Every retained centre is already spent at the trigger. -/
theorem construct_trigger_code (centre : J → X) (point : J → Pt → X)
    (tag : Tag) (W : Record J) (tracked : Finset J) (L t F₀ k : ℕ) (ell c : ℝ)
    (ellPos : 0 < ell) (denom : 2 * Jp + 2 ≤ M)
    (large : 2 * ((F₀ : ℝ) + 1) ≤ c * Real.sqrt k)
    (noFailureTuple : ¬∃ f : Fin F₀ → J, Function.Injective f ∧
      (∀ i j, i ≠ j → 30 * ell ≤ dist (centre (f i)) (centre (f j))) ∧
      ∀ i, W.failed t (f i))
    (netPacking : ∀ S ⊆ W.flags tracked L t, separated centre (ell / 10) S → S.card ≤ Jstar)
    {supports : J → X → ℝ → Prop}
    (geo : EscapeWitness centre point (W.flags tracked L t) ell c k Jp supports) :
    ∃ l : Code Tag J Pt Jstar Jp M, l.1 = tag ∧
      (∃ g : CodeGeometry centre point l ell (W.flags tracked L t),
        ∀ i, supports (termCentre l i) (g.original i) (roundedWeight l i)) ∧
      (∀ i h, l.2.1 i = some h → h ∈ W.flags tracked L t) ∧
      FlagClear centre point l ell (W.flags tracked L t) ∧
      (∀ i : Terms l, L ≤ W.visitsThrough t (termCentre l i)) ∧
      (∀ i : Terms l, ¬W.failed t (termCentre l i)) ∧
      (∀ i : Terms l, 1 / (M : ℝ) ≤ roundedWeight l i ∧ roundedWeight l i ≤ 1) ∧
      c / 2 * Real.sqrt k ≤ ∑ i : Terms l, roundedWeight l i := by
  classical
  let F := W.flags tracked L t
  let failed := geo.centres.filter (W.failed t)
  have failedSub : failed ⊆ geo.centres := filter_subset _ _
  have failedCard : failed.card ≤ F₀ := by
    by_contra! h
    exact noFailureTuple (exists_failure_tuple centre ell W h.le (geo.apart.mono failedSub)
      ellPos.le (fun j hj => (mem_filter.mp hj).2))
  obtain ⟨Hnet, Hsub, Hsep, Hcover⟩ := exists_separated_net centre
    (show 0 < ell / 10 by positivity) F
  have Hcard := netPacking Hnet Hsub Hsep
  let folded (i : geo.centres) := geo.snap i i.property
  choose pick close sphere using folded
  -- Extend the preselected sphere points off the original finite list. Those
  -- values are never read. Using one option at each centre retains the snap
  -- distance alongside the checked rounding and weight estimates.
  let chosen (i : J) : Option Pt :=
    if hi : i ∈ geo.centres then some (pick ⟨i, hi⟩) else none
  let chosenPoint (i : J) (_ : Unit) : X :=
    match chosen i with
    | none => centre i
    | some p => point i p
  have chosenEq (i : geo.centres) : chosenPoint i () = point i (pick i) := by
    simp [chosenPoint, chosen, i.property]
  have rawApart (i : J) (hi : i ∈ geo.centres) (x) (hx : x ∈ centre '' (↑F : Set J)) :
      16 * ell ≤ dist (geo.original i) x := by
    obtain ⟨j, hj, rfl⟩ := hx
    exact geo.outside i hi j hj
  have fits (i : J) (hi : i ∈ geo.centres) :
      ∃ p : Unit, dist (chosenPoint i p) (geo.original i) ≤ (1 / ell ^ 2) / 2 ∧
        dist (chosenPoint i p) (centre i) = 16 * ell :=
    ⟨(), by simpa only [chosenEq ⟨i, hi⟩] using close ⟨i, hi⟩,
      by simpa only [chosenEq ⟨i, hi⟩] using sphere ⟨i, hi⟩⟩
  obtain ⟨T, hT, Tcard, _, codes, pointData, mass⟩ :=
    construct_rounded_list (centre '' (↑F : Set J)) geo.centres failed failedSub
      centre geo.original chosenPoint geo.raw geo.raw0 geo.raw1 F₀ Jp M failedCard
      ((card_le_card (sdiff_subset : geo.centres \ failed ⊆ geo.centres)).trans geo.size)
      denom ell c k geo.mass large rawApart fits
  have old (i : T) : (i : J) ∈ geo.centres := (mem_sdiff.mp (hT i.property)).1
  let pickT (i : T) : Pt := pick ⟨i, old i⟩
  obtain ⟨netSlots, encNet, eqNet⟩ :=
    encodeSlots (n := Jstar) (by simpa only [Fintype.card_coe] using Hcard)
      (fun h : Hnet => (h : J))
  obtain ⟨slots, enc, eqTerm⟩ :=
    encodeSlots (n := Jp) (by simpa only [Fintype.card_coe] using Tcard)
      (fun i : T => ((i : J), pickT i, codes i))
  let l : Code Tag J Pt Jstar Jp M := (tag, netSlots, slots)
  have read (i : T) : term l (enc i) = ((i : J), pickT i, codes i) := eqTerm i
  have centreEq (i : T) : termCentre l (enc i) = i := congrArg Prod.fst (read i)
  have pointEq (i : T) : termPoint point l (enc i) = point i (pickT i) := by
    unfold termPoint termCentre
    rw [read]
  have weightEq (i : T) : roundedWeight l (enc i) = ((codes i).val : ℝ) / M := by
    unfold roundedWeight
    rw [read]
  have localCover (j : J) (hj : j ∈ F) : NetCovers centre l ell j := by
    obtain ⟨h, hH, near⟩ := Hcover j hj
    let i := encNet ⟨h, hH⟩
    refine ⟨i.val, h, ?_, near⟩
    have eq : readSlot netSlots i = h := eqNet ⟨h, hH⟩
    have hi : netSlots i.val = some (readSlot netSlots i) := by
      simpa only [readSlot] using (Option.some_get i.property).symm
    exact hi.trans (congrArg some eq)
  refine ⟨l, rfl, ?_, ?_, ⟨localCover, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun i => geo.original (enc.symm i), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      obtain ⟨j, rfl⟩ := enc.surjective i
      simpa only [centreEq] using geo.subset (old j)
    · intro i j
      obtain ⟨a, rfl⟩ := enc.surjective i
      obtain ⟨b, rfl⟩ := enc.surjective j
      simp only [centreEq]
      intro eq
      exact congrArg enc (Subtype.ext eq)
    · intro i j ne
      obtain ⟨a, rfl⟩ := enc.surjective i
      obtain ⟨b, rfl⟩ := enc.surjective j
      rw [centreEq, centreEq]
      exact geo.apart (old a) (old b) (fun eq => ne (congrArg enc (Subtype.ext eq)))
    · intro i
      obtain ⟨j, rfl⟩ := enc.surjective i
      simpa only [pointEq, centreEq] using sphere ⟨j, old j⟩
    · intro i
      obtain ⟨j, rfl⟩ := enc.surjective i
      simpa only [pointEq, Equiv.symm_apply_apply] using close ⟨j, old j⟩
    · intro i j hj
      obtain ⟨i, rfl⟩ := enc.surjective i
      simpa only [Equiv.symm_apply_apply] using geo.outside i (old i) j hj
    · intro i
      obtain ⟨i, rfl⟩ := enc.surjective i
      simp only [centreEq, weightEq, Equiv.symm_apply_apply]
      exact geo.supports_lower _ (old i) _ (by positivity) (pointData i).2.2.2
  · intro i h eq
    have occ : (netSlots i).isSome := by
      change netSlots i = some h at eq
      simp [eq]
    obtain ⟨j, he⟩ := encNet.surjective ⟨i, occ⟩
    have hs : readSlot netSlots ⟨i, occ⟩ = j := he ▸ eqNet j
    have hv : readSlot netSlots ⟨i, occ⟩ = h := by
      change netSlots i = some h at eq
      exact Option.some_inj.mp ((Option.some_get occ).trans eq)
    exact Hsub (hv.symm.trans hs ▸ j.property)
  · intro i j hj
    obtain ⟨i, rfl⟩ := enc.surjective i
    have out := geo.outside i (old i) j hj
    have near : dist (point i (pickT i)) (geo.original i) ≤ (1 / ell ^ 2) / 2 :=
      close ⟨i, old i⟩
    have triangle := dist_triangle (geo.original i) (point i (pickT i)) (centre j)
    rw [dist_comm (geo.original i) (point i (pickT i)),
      dist_comm (point i (pickT i)) (centre j)] at triangle
    rw [pointEq]
    linarith only [out, near, triangle, one_div_nonneg.mpr (sq_nonneg ell)]
  · intro i
    obtain ⟨i, rfl⟩ := enc.surjective i
    rw [centreEq]
    exact W.spent_of_flagged_of_not_failed
      (mem_filter.mp (geo.subset (old i))).2
      (fun hf => (mem_sdiff.mp (hT i.property)).2 (mem_filter.mpr ⟨old i, hf⟩))
  · intro i
    obtain ⟨i, rfl⟩ := enc.surjective i
    rw [centreEq]
    exact fun hf => (mem_sdiff.mp (hT i.property)).2 (mem_filter.mpr ⟨old i, hf⟩)
  · intro i
    obtain ⟨i, rfl⟩ := enc.surjective i
    rw [weightEq]
    exact ⟨(pointData i).2.2.1, (pointData i).2.2.2.trans (geo.raw1 i)⟩
  · rw [← Equiv.sum_comp enc]
    simpa only [weightEq] using mass

/-- Every list monitors only the observed flags, failed centres, and a
prescribed additional interruption. Its deadline is the test's terminal tick. -/
def listInterrupt (centre : J → X) (point : J → Pt → X)
    (D : Test Ω J) (l : Code Tag J Pt Jstar Jp M) (extra : ℕ → Prop)
    (ω : Ω) (t : ℕ) : Prop :=
  extra t ∨
    (∃ j ∈ (D.record ω).flags D.tracked D.spend t, ¬NetCovers centre l D.ell j) ∨
    (∃ i : Terms l, (D.record ω).failed t (termCentre l i)) ∨
    (∃ j ∈ (D.record ω).flags D.tracked D.spend t, ∃ i : Terms l,
      dist (centre j) (termPoint point l i) < 16 * D.ell - 1 / D.ell ^ 2)

noncomputable def listStop (centre : J → X) (point : J → Pt → X)
    (D : Test Ω J) (l : Code Tag J Pt Jstar Jp M) (extra : ℕ → Prop) (ω : Ω) : ℕ :=
  firstRecordTick (listInterrupt centre point D l extra ω) (D.stop centre ω)

theorem listStop_eq_of_clear (centre : J → X) (point : J → Pt → X)
    (D : Test Ω J) (l : Code Tag J Pt Jstar Jp M) (extra : ℕ → Prop) (ω : Ω)
    (clean : FlagClear centre point l D.ell (D.finalFlags centre ω))
    (noFail : ∀ i : Terms l, ¬(D.record ω).failed (D.stop centre ω) (termCentre l i))
    (noExtra : ∀ s < D.stop centre ω, ¬extra s) :
    listStop centre point D l extra ω = D.stop centre ω := by
  obtain ⟨hle, _, hearly⟩ := firstRecordTick_spec
    (listInterrupt centre point D l extra ω) (D.stop centre ω)
  apply hle.antisymm
  by_contra! hinterrupt
  let s := listStop centre point D l extra ω
  have prev : (D.record ω).flags D.tracked D.spend s ⊆ D.finalFlags centre ω :=
    (D.record ω).flags_mono D.tracked hinterrupt.le
  rcases hearly hinterrupt with bad | ⟨j, hj, bad⟩ | ⟨i, bad⟩ | ⟨j, hj, i, bad⟩
  · exact noExtra s hinterrupt bad
  · exact bad (clean.1 j (prev hj))
  · exact noFail i ((D.record ω).failed_mono hinterrupt.le bad)
  · exact (not_lt_of_ge (clean.2 i j (prev hj))) bad

end Catalogue

section Observation

variable {A J X Pt Tag : Type*} {N Jstar Jp M : ℕ} [PseudoMetricSpace X]

/-- Failure and visits up to the current tick are prefix observations.
Finite proposals after that tick need not agree. -/
structure Test.Observed (D : Test (Fin N → A) J) : Prop where
  deadline : ProposalStoppingRule D.deadline
  failure : ∀ t u v, sameProposalPrefix u v t →
    ∀ j, (D.record u).failedNow t j ↔ (D.record v).failedNow t j
  visits : ∀ t u v, sameProposalPrefix u v t →
    ∀ j, (D.record u).visits t j ↔ (D.record v).visits t j

theorem Test.Observed.failed {D : Test (Fin N → A) J} (obs : D.Observed)
    {u v : Fin N → A} {t : ℕ} (h : sameProposalPrefix u v t) (j : J) :
    (D.record u).failed t j ↔ (D.record v).failed t j := by
  unfold Record.failed
  refine exists_congr fun s => and_congr_right fun hs => ?_
  exact obs.failure s u v (fun i hi => h i (hi.trans_le hs)) j

theorem Test.Observed.flags {D : Test (Fin N → A) J} (obs : D.Observed)
    {u v : Fin N → A} {t : ℕ} (h : sameProposalPrefix u v t) (S : Finset J) :
    (D.record u).flags S D.spend t = (D.record v).flags S D.spend t := by
  ext j
  simp only [Record.flags, mem_filter, Record.flagged, obs.failed h j]
  have eq : (D.record u).visitsThrough t j = (D.record v).visitsThrough t j := by
    apply congrArg Finset.card
    ext s
    simp only [mem_filter, mem_range]
    exact and_congr_right (fun hs => obs.visits s u v
      (fun i hi => h i (hi.trans_le (Nat.le_of_lt_succ hs))) j)
  rw [eq]

theorem Test.Observed.triggerStop {D : Test (Fin N → A) J} (obs : D.Observed)
    (centre : J → X) : ProposalStoppingRule (D.stop centre) :=
  firstRecordTick_stop _ _ obs.deadline fun _ _ _ h => by
    rw [obs.flags h D.triggerRegion]

theorem Test.Observed.listStop_rule {D : Test (Fin N → A) J} (obs : D.Observed)
    (centre : J → X) (point : J → Pt → X) (l : Code Tag J Pt Jstar Jp M)
    (extra : (Fin N → A) → ℕ → Prop)
    (extraKnown : ∀ t u v, sameProposalPrefix u v t → (extra u t ↔ extra v t)) :
    ProposalStoppingRule (fun u => listStop centre point D l (extra u) u) := by
  apply firstRecordTick_stop _ _ (obs.triggerStop centre)
  intro t u v h
  simp only [listInterrupt, obs.flags h D.tracked, obs.failed h, extraKnown t u v h]

end Observation

section Budgets

/-- The spent cap is the rounded half of the child visit cap. -/
theorem spend_ge (x : ℝ) (hx : 3 ≤ x) : x / 3 ≤ ((⌈x⌉₊ / 2 : ℕ) : ℝ) := by
  have ceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil _
  have floor : (⌈x⌉₊ : ℝ) ≤ 2 * ((⌈x⌉₊ / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show ⌈x⌉₊ ≤ 2 * (⌈x⌉₊ / 2) + 1 by omega)
  linarith

/-- Large scales absorb the cap rounding and the single terminal tick.
The weight margin is obtained separately at each scale by choosing its
trigger threshold, using `eta = 1/2` in the coarse application. -/
theorem trialExponent_le (R ell C₀ c₀ lam eta S : ℝ) (L M : ℕ)
    (R1 : 1 < R) (ell1 : 1 ≤ ell) (Cpos : 0 < C₀) (cpos : 0 < c₀)
    (lam0 : 0 ≤ lam) (lam1 : lam ≤ 1) (S0 : 0 ≤ S)
    (logLarge : 2 ≤ C₀ * Real.log R)
    (cap : M = ⌈C₀ * R ^ 2 * Real.log R⌉₊)
    (spent : C₀ * ell ^ 2 * Real.log ell / 3 ≤ (L : ℝ))
    (logScale : eta * Real.log R ≤ Real.log ell)
    (margin : 3 * (4 / c₀ + 2) ≤ lam * eta * S) :
    1 + 2 * (M : ℝ) / (c₀ * R ^ 2) - lam / ell ^ 2 * ((L : ℝ) * S - 1)
      ≤ -C₀ * Real.log R := by
  have Rpos : 0 < R := zero_lt_one.trans R1
  have ellPos : 0 < ell := zero_lt_one.trans_le ell1
  have logR := Real.log_pos R1
  have hbase : 1 ≤ C₀ * R ^ 2 * Real.log R := by
    have hsq : 1 ≤ R ^ 2 := one_le_pow₀ R1.le
    have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C₀ * Real.log R by positivity)
    linarith only [logLarge, h, show C₀ * Real.log R * R ^ 2 = C₀ * R ^ 2 * Real.log R by ring]
  have hcap : (M : ℝ) ≤ 2 * (C₀ * R ^ 2 * Real.log R) := by
    rw [cap]
    linarith only [hbase, Nat.ceil_lt_add_one (show 0 ≤ C₀ * R ^ 2 * Real.log R by positivity)]
  have cost : 2 * (M : ℝ) / (c₀ * R ^ 2) ≤ (4 / c₀) * (C₀ * Real.log R) := by
    apply (div_le_iff₀ (mul_pos cpos (sq_pos_of_pos Rpos))).mpr
    rw [show 4 / c₀ * (C₀ * Real.log R) * (c₀ * R ^ 2) =
        4 * (C₀ * R ^ 2 * Real.log R) by field_simp; ring]
    linarith only [hcap]
  have small : 1 + lam / ell ^ 2 ≤ C₀ * Real.log R := by
    have h : lam / ell ^ 2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos ellPos)).mpr
      (by simpa using lam1.trans (one_le_pow₀ ell1 (n := 2)))
    linarith only [logLarge, h]
  have charge : (4 / c₀ + 2) * (C₀ * Real.log R) ≤ lam / ell ^ 2 * ((L : ℝ) * S) := calc
    _ ≤ (lam * eta * S) * (C₀ * Real.log R / 3) := by
      have h := mul_le_mul_of_nonneg_right margin (show 0 ≤ C₀ * Real.log R / 3 by positivity)
      linarith only [h, show 3 * (4 / c₀ + 2) * (C₀ * Real.log R / 3) =
        (4 / c₀ + 2) * (C₀ * Real.log R) by ring]
    _ = (lam * S * C₀ / 3) * (eta * Real.log R) := by ring
    _ ≤ (lam * S * C₀ / 3) * Real.log ell :=
      mul_le_mul_of_nonneg_left logScale (by positivity)
    _ = (lam / ell ^ 2 * S) * (C₀ * ell ^ 2 * Real.log ell / 3) := by
      field_simp
      ring
    _ ≤ _ := by
      simpa only [mul_assoc, mul_comm S (L : ℝ)] using
        mul_le_mul_of_nonneg_left spent (show 0 ≤ lam / ell ^ 2 * S by positivity)
  rw [mul_sub, mul_one]
  linarith only [cost, small, charge,
    show (4 / c₀ + 2) * (C₀ * Real.log R) =
      (4 / c₀) * (C₀ * Real.log R) + 2 * (C₀ * Real.log R) by ring]

theorem catalogue_rate (R C₀ P : ℝ) (Ccnt : ℕ) (hR : 1 < R)
    (Cslack : (Ccnt : ℝ) + P + 5 ≤ C₀) :
    R ^ Ccnt * R ^ (-C₀) ≤ R ^ (-P - 5) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans hR)]
  exact Real.rpow_le_rpow_of_exponent_le hR.le (by linarith)

end Budgets

section Weighted

variable {A X J Pt Tag : Type*} [PseudoMetricSpace X]
variable {N Jstar Jp M : ℕ}


/-- The witness is fixed with the code. The same observation rule can then
be run on every proposal record. The probabilities attached to the
original points are hypotheses obtained from the escape-weight lemma. -/
def Ready (centre : J → X) (point : J → Pt → X) (test : Tag → Test (Fin N → A) J)
    (escape : Tag → Finset J → J → X → ℝ → Prop) (cEscape : Tag → ℝ)
    (l : Code Tag J Pt Jstar Jp M) : Prop :=
  (∀ i : Terms l, 1 / (M : ℝ) ≤ roundedWeight l i ∧ roundedWeight l i ≤ 1) ∧
  cEscape l.1 / 2 * Real.sqrt (test l.1).threshold ≤ ∑ i : Terms l, roundedWeight l i ∧
  ∃ F : Finset J, F ⊆ (test l.1).tracked ∧
    (∀ i h, l.2.1 i = some h → h ∈ F) ∧
    FlagClear centre point l (test l.1).ell F ∧
    ∃ g : CodeGeometry centre point l (test l.1).ell F,
      ∀ i, escape l.1 F (termCentre l i) (g.original i) (roundedWeight l i)

def listSpent (centre : J → X) (point : J → Pt → X) (D : Test (Fin N → A) J)
    (l : Code Tag J Pt Jstar Jp M) (extra : (Fin N → A) → ℕ → Prop) (u : (Fin N → A)) : Prop :=
  ∀ i : Terms l, D.spend ≤ (D.record u).visitsThrough
    (listStop centre point D l (extra u) u) (termCentre l i)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (μ : Measure (Fin N → A)) [IsProbabilityMeasure μ]

/-- Observed trial reports on the fixed list, with the conditional
moments from the stopped comparisons and continuation estimates. The
position label reads the same visits as the controller record. -/
structure ListTrials (centre : J → X) (point : J → Pt → X) (D : Test (Fin N → A) J)
    (l : Code Tag J Pt Jstar Jp M) (extra : (Fin N → A) → ℕ → Prop)
    (cap : ℕ) (H reward C c factor : ℝ) where
  observed : ObservedWeightedTrials A (Terms l) N D.spend cap D.ell H reward
  kill : ∀ u, observed.kill u = listStop centre point D l (extra u) u
  sameVisits : ∀ u s i, observed.label u s = some i ↔ (D.record u).visits s (termCentre l i)
  moments : observed.momentBounds μ (fun i => factor * roundedWeight l i) C c

theorem ListTrials.tail (centre : J → X) (point : J → Pt → X) (D : Test (Fin N → A) J)
    (l : Code Tag J Pt Jstar Jp M) (extra : (Fin N → A) → ℕ → Prop)
    {cap : ℕ} {R c₀ H C c factor : ℝ} (Rpos : 0 < R) (c₀pos : 0 < c₀)
    (T : ListTrials μ centre point D l extra cap H (c₀ * R ^ 2 / 2) C c factor)
    (Cpos : 0 < C) (cpos : 0 < c) (H0 : 0 ≤ H) (ellPos : 0 < D.ell)
    (factor0 : 0 ≤ factor) (factor1 : factor ≤ 1)
    (weights : ∀ i : Terms l, 1 / (M : ℝ) ≤ roundedWeight l i ∧ roundedWeight l i ≤ 1) :
    μ.real {u | listSpent centre point D l extra u} ≤
      Real.exp (1 + 2 * (cap : ℝ) / (c₀ * R ^ 2) -
        weightedTrialLambda H C c / D.ell ^ 2 *
          ((D.spend : ℝ) * ∑ i : Terms l, factor * roundedWeight l i - 1)) := by
  have wc (u : (Fin N → A)) (t : ℕ) (i : Terms l) :
      (D.record u).visitsThrough t (termCentre l i) =
        weightedBallVisits (T.observed.label u) i (t + 1) := by
    apply congrArg Finset.card
    ext s
    simp only [mem_filter, T.sameVisits]
  have inc : {u | listSpent centre point D l extra u} ⊆
      {u | ∀ i, D.spend ≤ weightedBallVisits (T.observed.label u) i (T.observed.kill u + 1)} := by
    intro u hu i
    simpa only [T.kill, ← wc] using hu i
  have w0 (i : Terms l) : 0 ≤ factor * roundedWeight l i :=
    mul_nonneg factor0 ((by positivity : 0 ≤ 1 / (M : ℝ)).trans (weights i).1)
  have w1 (i : Terms l) : factor * roundedWeight l i ≤ 1 := calc
    _ ≤ factor * 1 := mul_le_mul_of_nonneg_left (weights i).2 factor0
    _ ≤ _ := by simpa using factor1
  refine (measureReal_mono inc).trans ?_
  simpa only [div_div_eq_mul_div, mul_comm (cap : ℝ) 2] using
    T.observed.tail μ _ C c Cpos cpos ellPos H0 (by positivity) w0 w1 T.moments

/-- The two scales use the same trial constants and different lower
bounds on the sum of continuation weights. All scale choices and
rounding conditions here are deterministic. -/
structure Budget (Tag : Type*) (test : Tag → Test (Fin N → A) J) (cEscape : Tag → ℝ) where
  R : ℝ
  C₀ : ℝ
  c₀ : ℝ
  H : ℝ
  C : ℝ
  c : ℝ
  eta : Tag → ℝ
  factor : Tag → ℝ
  R1 : 1 < R
  C₀pos : 0 < C₀
  c₀pos : 0 < c₀
  H0 : 0 ≤ H
  Cpos : 0 < C
  cpos : 0 < c
  logLarge : 2 ≤ C₀ * Real.log R
  ell1 : ∀ tag, 1 ≤ (test tag).ell
  eta0 : ∀ tag, 0 ≤ eta tag
  logScale : ∀ tag, eta tag * Real.log R ≤ Real.log (test tag).ell
  enoughTicks : ∀ tag, 3 ≤ C₀ * (test tag).ell ^ 2 * Real.log (test tag).ell
  spend_eq : ∀ tag, (test tag).spend = ⌈C₀ * (test tag).ell ^ 2 * Real.log (test tag).ell⌉₊ / 2
  factor0 : ∀ tag, 0 ≤ factor tag
  factor1 : ∀ tag, factor tag ≤ 1
  margin : ∀ tag, 3 * (4 / c₀ + 2) ≤ weightedTrialLambda H C c * eta tag *
    (factor tag * (cEscape tag / 2 * Real.sqrt (test tag).threshold))

noncomputable def Budget.cap {test : Tag → Test (Fin N → A) J} {cEscape : Tag → ℝ}
    (B : Budget Tag test cEscape) : ℕ := ⌈B.C₀ * B.R ^ 2 * Real.log B.R⌉₊

def badList (centre : J → X) (point : J → Pt → X) (test : Tag → Test (Fin N → A) J)
    (escape : Tag → Finset J → J → X → ℝ → Prop) (cEscape : Tag → ℝ)
    (extra : Code Tag J Pt Jstar Jp M → (Fin N → A) → ℕ → Prop)
    (l : Code Tag J Pt Jstar Jp M) : Set (Fin N → A) :=
  {u | Ready centre point test escape cEscape l ∧ listSpent centre point (test l.1) l (extra l) u}

theorem badList_bound (centre : J → X) (point : J → Pt → X) (test : Tag → Test (Fin N → A) J)
    (escape : Tag → Finset J → J → X → ℝ → Prop) (cEscape : Tag → ℝ)
    (extra : Code Tag J Pt Jstar Jp M → (Fin N → A) → ℕ → Prop)
    (B : Budget Tag test cEscape) (l : Code Tag J Pt Jstar Jp M)
    (trials : Ready centre point test escape cEscape l →
      ListTrials μ centre point (test l.1) l (extra l) B.cap B.H
        (B.c₀ * B.R ^ 2 / 2) B.C B.c (B.factor l.1)) :
    μ.real (badList centre point test escape cEscape extra l) ≤ B.R ^ (-B.C₀) := by
  classical
  by_cases ready : Ready centre point test escape cEscape l
  · let t := l.1
    have Rpos : 0 < B.R := zero_lt_one.trans B.R1
    have ellPos : 0 < (test t).ell := zero_lt_one.trans_le (B.ell1 t)
    have ⟨lamPos, lam1, _⟩ := weightedTrialLambda_spec B.H B.C B.c B.Cpos B.cpos
    let lam := weightedTrialLambda B.H B.C B.c
    let S := ∑ i : Terms l, B.factor t * roundedWeight l i
    have sum0 : 0 ≤ S := Finset.sum_nonneg fun i _ =>
      mul_nonneg (B.factor0 t) ((by positivity : 0 ≤ 1 / (M : ℝ)).trans (ready.1 i).1)
    have low : B.factor t * (cEscape t / 2 * Real.sqrt (test t).threshold) ≤ S := by
      simpa only [S, Finset.mul_sum] using mul_le_mul_of_nonneg_left ready.2.1 (B.factor0 t)
    have margin := (B.margin t).trans
      (mul_le_mul_of_nonneg_left low (mul_nonneg lamPos.le (B.eta0 t)))
    have spent : B.C₀ * (test t).ell ^ 2 * Real.log (test t).ell / 3 ≤
        ((test t).spend : ℝ) := by
      rw [B.spend_eq]
      exact spend_ge _ (B.enoughTicks t)
    have exponent := trialExponent_le B.R (test t).ell B.C₀ B.c₀ lam (B.eta t) S
      (test t).spend B.cap B.R1 (B.ell1 t) B.C₀pos B.c₀pos lamPos.le lam1 sum0
      B.logLarge rfl spent (B.logScale t) margin
    have bound := (trials ready).tail μ centre point (test t) l (extra l) Rpos B.c₀pos
      B.Cpos B.cpos B.H0 ellPos (B.factor0 t) (B.factor1 t) ready.1
    have incl : badList centre point test escape cEscape extra l ⊆
        {u | listSpent centre point (test t) l (extra l) u} := fun _ hu => hu.2
    rw [Real.rpow_def_of_pos Rpos, mul_comm]
    exact (measureReal_mono incl).trans (bound.trans (Real.exp_le_exp.mpr exponent))
  · have empty : badList centre point test escape cEscape extra l = ∅ := by
      ext u
      simp [badList, ready]
    rw [empty, measureReal_empty]
    exact Real.rpow_nonneg (zero_lt_one.trans B.R1).le _

end Weighted

section Failure

variable {Ω X J : Type*} [PseudoMetricSpace X]

def FailureTuple (centre : J → X) (ell : ℝ) (k : ℕ) (W : Record J) (t : ℕ) : Prop :=
  ∃ f : Fin k → J, Function.Injective f ∧
    (∀ i j, i ≠ j → 30 * ell ≤ dist (centre (f i)) (centre (f j))) ∧
    ∀ i, W.failed t (f i)

/-- Both scales are monitored on common parent records. An earlier
fine terminal tick, even when chosen from the observed annuli, can only
witness failures already recorded at the common horizon. -/
structure FailureControls {Ann : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (centre : J → X)
    (test : Option Ann → Test Ω J) (k : ℕ) (eps : ℝ) where
  bad : Bool → Set Ω
  half : ∀ scale, μ.real (bad scale) ≤ eps / 2
  covers : ∀ tag ω t, FailureTuple centre (test tag).ell k ((test tag).record ω) t →
    ω ∈ bad tag.isSome

section Monitored

variable {A S : Type*}

noncomputable def childRecord (D : ChildMonitor A S J) (initial : J → ℕ × S)
    (rows : List A) (visits : ℕ → J → Prop) : Record J where
  failedNow := fun t j => (D.test j).failed (childRead D [] initial (rows.take t) j).2
  visits := visits

def fullChildFailure (centre : J → X) (ell : ℝ) (k : ℕ)
    (D : ChildMonitor A S J) (initial : J → ℕ × S) (N : ℕ) : Set (Fin N → A) :=
  {u | ∃ f : Fin k → J, Function.Injective f ∧
    (∀ i j, i ≠ j → 30 * ell ≤ dist (centre (f i)) (centre (f j))) ∧
    ∀ i, (D.test (f i)).failed (childRead D [] initial (List.ofFn u) (f i)).2}

theorem FailureTuple.mem_fullChildFailure (centre : J → X) (ell : ℝ) (k : ℕ)
    (D : ChildMonitor A S J) (initial : J → ℕ × S) {N : ℕ} (u : Fin N → A)
    (visits : ℕ → J → Prop) (t : ℕ)
    (fail : FailureTuple centre ell k (childRecord D initial (List.ofFn u) visits) t) :
    u ∈ fullChildFailure centre ell k D initial N := by
  obtain ⟨f, inj, sep, failed⟩ := fail
  refine ⟨f, inj, sep, fun i => ?_⟩
  obtain ⟨s, _, atS⟩ := failed i
  exact childRead_failed_prefix D [] initial (List.ofFn u) s (f i) atS

open ORRW.Theorem11.ProposalArrays

variable [Fintype J] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Save a factor two at each scale by absorbing twice the fixed packing
constant. The sum of the two child errors then uses one error allowance. -/
theorem fullChildFailure_half (ν : Measure A) [IsProbabilityMeasure ν]
    (centre : J → X) (D : ChildMonitor A S J) (pos : List A → X)
    (inside : ∀ j h, D.inside j h → pos h ∈ Metric.closedBall (centre j) (4 * ell))
    (initial : J → ℕ × S) (N k d : ℕ) (kpos : 0 < k)
    (R eta P C : ℝ) (R1 : 1 ≤ R) (ellLower : R ^ eta ≤ ell) (P0 : 0 ≤ P) (C0 : 0 ≤ C)
    (pack : (Fintype.card J : ℝ) ≤ C * R ^ (d : ℝ))
    (slack : P + 6 ≤ (eta * P - d) * k) (large : (2 * C) ^ k ≤ R)
    (single : ∀ j u, ChildTrial (D.test j) (childRowMass ν) (initial j).1 (initial j).2 u →
      u ≤ ell ^ (-P)) :
    (iid ν N).real (fullChildFailure centre ell k D initial N) ≤ R ^ (-P - 5) / 2 := by
  have ellPos := (Real.rpow_pos_of_pos (zero_lt_one.trans_le R1) eta).trans_le ellLower
  have bound := childSeparatedFailureUnion ν D
    (fun j => Metric.closedBall (centre j) (4 * ell)) pos inside initial N k (ell ^ (-P))
    (by positivity) single
  have sub : fullChildFailure centre ell k D initial N ⊆
      {w | ∃ f : Fin k → J, separatedChildTuple (fun j => Metric.closedBall (centre j) (4 * ell)) f ∧
        ∀ i, (D.test (f i)).failed (childRead D [] initial (List.ofFn w) (f i)).2} := by
    rintro u ⟨f, inj, far, failed⟩
    exact ⟨f, separatedChildBalls centre f ell ellPos inj far, failed⟩
  have doublePack : ((2 * Fintype.card J : ℕ) : ℝ) ≤ (2 * C) * R ^ (d : ℝ) := by
    push_cast
    linarith only [pack, show 2 * C * R ^ (d : ℝ) = 2 * (C * R ^ (d : ℝ)) by ring]
  have rate := childFailureUnion_rate R ell eta P (2 * C) d k (2 * Fintype.card J)
    R1 ellLower P0 (by positivity) doublePack slack large
  have two : (2 : ℝ) ≤ 2 ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ k by omega)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ (((Fintype.card J : ℝ) * ell ^ (-P)) ^ k) * 2 :=
      mul_le_mul_of_nonneg_right ((measureReal_mono sub).trans bound) (by norm_num)
    _ ≤ (((Fintype.card J : ℝ) * ell ^ (-P)) ^ k) * 2 ^ k := by gcongr
    _ = (((2 * Fintype.card J : ℕ) : ℝ) * ell ^ (-P)) ^ k := by
      push_cast
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ _ := rate

/-- Package the common coarse and fine monitors. The bound for each monitor is
`fullChildFailure_half` and an earlier failure is transferred to the monitor's
full record, whatever annulus is selected later. -/
def FailureControls.ofMonitors {Ann : Type*} {N : ℕ} (ν : Measure A) (centre : J → X)
    (test : Option Ann → Test (Fin N → A) J) (k : ℕ) (eps : ℝ)
    (monitor : Bool → ChildMonitor A S J) (initial : Bool → J → ℕ × S)
    (ell : Bool → ℝ)
    (scale : ∀ tag, (test tag).ell = ell tag.isSome)
    (records : ∀ tag u, (test tag).record u =
      childRecord (monitor tag.isSome) (initial tag.isSome) (List.ofFn u) ((test tag).record u).visits)
    (half : ∀ b, (iid ν N).real (fullChildFailure centre (ell b) k (monitor b) (initial b) N) ≤
      eps / 2) :
    FailureControls (iid ν N) centre test k eps where
  bad b := fullChildFailure centre (ell b) k (monitor b) (initial b) N
  half := half
  covers tag u t fail := by
    rw [scale tag, records tag u] at fail
    exact fail.mem_fullChildFailure centre _ k (monitor tag.isSome) (initial tag.isSome) u _ t

end Monitored
end Failure

section Conclusion

variable {A X J Pt Ann : Type*} [PseudoMetricSpace X] {N Jstar Jp M F₀ : ℕ}
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable [Fintype J] [Fintype Pt] [Fintype Ann]


structure CataloguePacking (Ann J Pt : Type*) [Fintype Ann] [Fintype J] [Fintype Pt]
    (R : ℝ) (d Jstar Jp M : ℕ) where
  CS : ℝ
  CC : ℝ
  CP : ℝ
  CS0 : 0 ≤ CS
  CC0 : 0 ≤ CC
  tags : (Fintype.card (Option Ann) : ℝ) ≤ CS * R
  centres : (Fintype.card J : ℝ) ≤ CC * R ^ d
  points : (Fintype.card Pt : ℝ) ≤ CP * R ^ (3 * d)
  constant : CS * (CC + 1) ^ Jstar * (CC * CP * ((M : ℝ) + 1) + 1) ^ Jp ≤ R

/-- The probability conclusion of the trigger argument. The annulus
construction provides a valid candidate when the coarse test has no
trigger. For any valid trigger, the geometry supplies an escape witness
and the net packing bound. The first-violation estimate supplies the
uniform occupation exception. The weighted moment input is conditional
on each fixed list's observed history.

Both fine and coarse failure events use their common monitors. Fine tests
may use different deadlines and track different subsets of the same fine
record. No conditioning on the chosen catalogue list is used. -/
theorem controllerTriggers_with_occupation
    (μ : Measure (Fin N → A)) [IsProbabilityMeasure μ]
    (centre : J → X) (point : J → Pt → X) (test : Option Ann → Test (Fin N → A) J)
    (validAnnulus : Ann → (Fin N → A) → Prop)
    (escape : Option Ann → Finset J → J → X → ℝ → Prop) (cEscape : Option Ann → ℝ)
    (extra : (Code (Option Ann) J Pt Jstar Jp M) → (Fin N → A) → ℕ → Prop)
    (B : Budget (Option Ann) test cEscape) (d : ℕ) (P : ℝ)
    (packing : CataloguePacking Ann J Pt B.R d Jstar Jp M)
    (slack : (d * Jstar + 4 * d * Jp + 2 : ℕ) + P + 5 ≤ B.C₀)
    (denom : 2 * Jp + 2 ≤ M)
    (existsAnnulus : ∀ u, ¬(test none).hit centre u → ∃ a, validAnnulus a u)
    (badOccupation : Set (Fin N → A)) (occupationBound : μ.real badOccupation ≤ B.R ^ (-P - 5))
    (failures : FailureControls μ centre test F₀ (B.R ^ (-P - 5)))
    (large : ∀ tag, 2 * ((F₀ : ℝ) + 1) ≤ cEscape tag * Real.sqrt (test tag).threshold)
    (geometry : ∀ tag u, (test tag).hit centre u →
      (∀ a, tag = some a → validAnnulus a u) →
      ∀ S ⊆ (test tag).finalFlags centre u, separated centre ((test tag).ell / 10) S → S.card ≤ Jstar)
    (witness : ∀ tag u, Trigger centre (test tag).ell (test tag).threshold
      ((test tag).finalFlags centre u) → (∀ a, tag = some a → validAnnulus a u) →
      Nonempty (EscapeWitness centre point ((test tag).finalFlags centre u) (test tag).ell
        (cEscape tag) (test tag).threshold Jp (escape tag ((test tag).finalFlags centre u))))
    (noExtra : ∀ (l : (Code (Option Ann) J Pt Jstar Jp M)) u, u ∉ badOccupation →
      (∀ a, l.1 = some a → validAnnulus a u) →
      FlagClear centre point l (test l.1).ell ((test l.1).finalFlags centre u) →
      ∀ t < (test l.1).stop centre u, ¬extra l u t)
    (trials : ∀ l : (Code (Option Ann) J Pt Jstar Jp M), Ready centre point test escape cEscape l →
      ListTrials μ centre point (test l.1) l (extra l) B.cap B.H
        (B.c₀ * B.R ^ 2 / 2) B.C B.c (B.factor l.1)) :
    μ.real ({u | ¬(¬(test none).hit centre u ∧
      ∃ a, validAnnulus a u ∧ ¬(test (some a)).hit centre u)} ∪ badOccupation) ≤ 3 * B.R ^ (-P - 5) := by
  classical
  let badFailure := failures.bad false ∪ failures.bad true
  have failureBound : μ.real badFailure ≤ B.R ^ (-P - 5) := by
    have bound := measureReal_union_le (μ := μ) (failures.bad false) (failures.bad true)
    exact bound.trans (by linarith only [failures.half false, failures.half true])
  have noFailure (tag : Option Ann) (u : Fin N → A) (out : u ∉ badFailure) :
      ¬FailureTuple centre (test tag).ell F₀ ((test tag).record u) ((test tag).stop centre u) := by
    intro fail
    have bad := failures.covers tag u _ fail
    apply out
    cases tag <;> simp_all only [Option.isSome_none, Option.isSome_some, badFailure, Set.mem_union,
      true_or, or_true]
  let bad := badList centre point test escape cEscape extra
  have listBound (l : (Code (Option Ann) J Pt Jstar Jp M)) : μ.real (bad l) ≤ B.R ^ (-B.C₀) :=
    badList_bound μ centre point test escape cEscape extra B l (trials l)
  have cover (tag : Option Ann) (u : (Fin N → A)) (hTrig : (test tag).hit centre u)
      (hValid : ∀ a, tag = some a → validAnnulus a u)
      (hFail : u ∉ badFailure) (hOcc : u ∉ badOccupation) :
      u ∈ ⋃ l, bad l := by
    let D := test tag
    let t := D.stop centre u
    have ⟨G⟩ := witness tag u (D.trigger_on_finalFlags centre hTrig) hValid
    obtain ⟨l, htag, model, netIn, clean, visits, notFailed, weights, total⟩ :=
      construct_trigger_code centre point tag (D.record u) D.tracked D.spend t F₀ D.threshold
        D.ell (cEscape tag) (zero_lt_one.trans_le (B.ell1 tag)) denom (large tag)
        (noFailure tag u hFail) (geometry tag u hTrig hValid) G
    have hD : test l.1 = D := congrArg test htag
    have safe : FlagClear centre point l (test l.1).ell ((test l.1).finalFlags centre u) := by
      simpa only [hD] using clean
    have hstop : listStop centre point (test l.1) l (extra l u) u = t := calc
      _ = (test l.1).stop centre u :=
        listStop_eq_of_clear centre point (test l.1) l (extra l u) u safe
          (by simpa only [hD] using notFailed)
          (noExtra l u hOcc (fun a ha => hValid a (htag.symm.trans ha)) safe)
      _ = t := by rw [hD]
    have finalIn : D.finalFlags centre u ⊆ D.tracked := filter_subset _ _
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    refine ⟨⟨weights, ?_, ?_⟩, ?_⟩
    · simpa only [htag] using total
    · refine ⟨D.finalFlags centre u, ?_, netIn, ?_, ?_⟩
      · rw [hD]
        exact finalIn
      · rw [hD]
        exact clean
      · rw [hD, htag]
        exact model
    · unfold listSpent
      rw [hstop, hD]
      exact visits
  have sub : {u | ¬(¬(test none).hit centre u ∧
      ∃ a, validAnnulus a u ∧ ¬(test (some a)).hit centre u)} ⊆
      badFailure ∪ badOccupation ∪ ⋃ l, bad l := by
    intro u notGood
    by_cases hF : u ∈ badFailure
    · exact Or.inl (Or.inl hF)
    by_cases hO : u ∈ badOccupation
    · exact Or.inl (Or.inr hO)
    by_cases coarse : (test none).hit centre u
    · exact Or.inr (cover none u coarse (by simp) hF hO)
    obtain ⟨a, valid⟩ := existsAnnulus u coarse
    by_cases fine : (test (some a)).hit centre u
    · exact Or.inr (cover (some a) u fine (by simpa using valid) hF hO)
    · exact (notGood ⟨coarse, a, valid, fine⟩).elim
  have size := catalogue_card_le (S := Option Ann) (Cell := J) (Pt := Pt)
    d Jstar Jp M B.R B.R1.le packing.CS packing.CC packing.CP
    packing.CS0 packing.CC0 packing.tags packing.centres packing.points packing.constant
  have union : μ.real (⋃ l, bad l) ≤ B.R ^ (-P - 5) := calc
    _ ≤ ∑ l, μ.real (bad l) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _l : (Code (Option Ann) J Pt Jstar Jp M), B.R ^ (-B.C₀) := sum_le_sum fun l _ => listBound l
    _ = (Fintype.card (Code (Option Ann) J Pt Jstar Jp M) : ℝ) * B.R ^ (-B.C₀) := by simp
    _ ≤ B.R ^ (d * Jstar + 4 * d * Jp + 2) * B.R ^ (-B.C₀) :=
      mul_le_mul_of_nonneg_right size (Real.rpow_nonneg (zero_lt_one.trans B.R1).le _)
    _ ≤ _ := catalogue_rate B.R B.C₀ P _ B.R1 slack
  have both := Set.union_subset sub (fun _ hu => Or.inl (Or.inr hu))
  refine (measureReal_mono both).trans ((measureReal_union_le _ _).trans ?_)
  linarith only [measureReal_union_le (μ := μ) badFailure badOccupation,
    failureBound, occupationBound, union]

/-- The coarse/fine trigger bound without the occupation exception in the event. -/
theorem controllerTriggers
    (μ : Measure (Fin N → A)) [IsProbabilityMeasure μ]
    (centre : J → X) (point : J → Pt → X) (test : Option Ann → Test (Fin N → A) J)
    (validAnnulus : Ann → (Fin N → A) → Prop)
    (escape : Option Ann → Finset J → J → X → ℝ → Prop) (cEscape : Option Ann → ℝ)
    (extra : (Code (Option Ann) J Pt Jstar Jp M) → (Fin N → A) → ℕ → Prop)
    (B : Budget (Option Ann) test cEscape) (d : ℕ) (P : ℝ)
    (packing : CataloguePacking Ann J Pt B.R d Jstar Jp M)
    (slack : (d * Jstar + 4 * d * Jp + 2 : ℕ) + P + 5 ≤ B.C₀)
    (denom : 2 * Jp + 2 ≤ M)
    (existsAnnulus : ∀ u, ¬(test none).hit centre u → ∃ a, validAnnulus a u)
    (badOccupation : Set (Fin N → A)) (occupationBound : μ.real badOccupation ≤ B.R ^ (-P - 5))
    (failures : FailureControls μ centre test F₀ (B.R ^ (-P - 5)))
    (large : ∀ tag, 2 * ((F₀ : ℝ) + 1) ≤ cEscape tag * Real.sqrt (test tag).threshold)
    (geometry : ∀ tag u, (test tag).hit centre u →
      (∀ a, tag = some a → validAnnulus a u) →
      ∀ S ⊆ (test tag).finalFlags centre u, separated centre ((test tag).ell / 10) S → S.card ≤ Jstar)
    (witness : ∀ tag u, Trigger centre (test tag).ell (test tag).threshold
      ((test tag).finalFlags centre u) → (∀ a, tag = some a → validAnnulus a u) →
      Nonempty (EscapeWitness centre point ((test tag).finalFlags centre u) (test tag).ell
        (cEscape tag) (test tag).threshold Jp (escape tag ((test tag).finalFlags centre u))))
    (noExtra : ∀ (l : (Code (Option Ann) J Pt Jstar Jp M)) u, u ∉ badOccupation →
      (∀ a, l.1 = some a → validAnnulus a u) →
      FlagClear centre point l (test l.1).ell ((test l.1).finalFlags centre u) →
      ∀ t < (test l.1).stop centre u, ¬extra l u t)
    (trials : ∀ l : (Code (Option Ann) J Pt Jstar Jp M), Ready centre point test escape cEscape l →
      ListTrials μ centre point (test l.1) l (extra l) B.cap B.H
        (B.c₀ * B.R ^ 2 / 2) B.C B.c (B.factor l.1)) :
    μ.real {u | ¬(¬(test none).hit centre u ∧
      ∃ a, validAnnulus a u ∧ ¬(test (some a)).hit centre u)} ≤ 3 * B.R ^ (-P - 5) := by
  have joint := controllerTriggers_with_occupation μ centre point test validAnnulus escape cEscape
    extra B d P packing slack denom existsAnnulus badOccupation occupationBound failures large
    geometry witness noExtra trials
  exact (measureReal_mono Set.subset_union_left).trans joint

end Conclusion

#print axioms triggerTick_detects
#print axioms Test.cover
#print axioms construct_trigger_code
#print axioms Test.Observed.listStop_rule
#print axioms listStop_eq_of_clear
#print axioms trialExponent_le
#print axioms fullChildFailure_half
#print axioms FailureControls.ofMonitors
#print axioms controllerTriggers
#print axioms controllerTriggers_with_occupation

end ORRW.ControllerTriggers
