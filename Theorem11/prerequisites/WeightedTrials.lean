import RadialRecord
import CellVisits

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal Topology

namespace ORRW.Theorem11.Occupation

open Coupling ProposalArrays

section Visits

variable {J : Type*}

/-- Visits are counted on the half-open interval of ticks below the given
endpoint. Using endpoint `τ+1` counts the terminal tick as well. -/
noncomputable def weightedBallVisits (label : ℕ → Option J) (i : J) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s => label s = some i).card

def weightedEligible (label : ℕ → Option J) (L t : ℕ) : Prop :=
  ∃ i, label t = some i ∧ weightedBallVisits label i t < L

private noncomputable def cappedBallTicks (label : ℕ → Option J) (i : J) (L t : ℕ) : Finset ℕ :=
  (Finset.range t).filter fun s => label s = some i ∧ weightedBallVisits label i s < L

private noncomputable def eligibleTicks (label : ℕ → Option J) (L t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (weightedEligible label L)

noncomputable def ballWeight (weight : J → ℝ) : Option J → ℝ
  | none => 0
  | some i => weight i

private theorem cappedBallTicks_card (label : ℕ → Option J) (i : J) (L t : ℕ) :
    (cappedBallTicks label i L t).card = min L (weightedBallVisits label i t) := by
  induction t with
  | zero => simp [cappedBallTicks,weightedBallVisits]
  | succ t ih =>
    have fresh (P : ℕ → Prop) [DecidablePred P] : t ∉ (Finset.range t).filter P := by simp
    by_cases hit : label t = some i
    · have count : weightedBallVisits label i (t+1) = weightedBallVisits label i t + 1 := by
        rw [weightedBallVisits,Finset.range_succ,Finset.filter_insert,if_pos hit,
          Finset.card_insert_of_not_mem (fresh _)]
        rfl
      by_cases room : weightedBallVisits label i t < L
      · rw [cappedBallTicks,Finset.range_succ,Finset.filter_insert,if_pos ⟨hit,room⟩,
          Finset.card_insert_of_not_mem (fresh _),← cappedBallTicks,ih,count,
          min_eq_right room.le,min_eq_right (Nat.succ_le_of_lt room)]
      · rw [cappedBallTicks,Finset.range_succ,Finset.filter_insert,if_neg (fun h => room h.2),
          ← cappedBallTicks,ih,count,min_eq_left (Nat.le_of_not_gt room),
          min_eq_left (by omega)]
    · rw [cappedBallTicks,Finset.range_succ,Finset.filter_insert,if_neg (fun h => hit h.1),
        ← cappedBallTicks,ih]
      change min L ((Finset.range t).filter _).card =
        min L ((Finset.range (t+1)).filter (fun s => label s = some i)).card
      rw [Finset.range_succ,Finset.filter_insert,if_neg hit]

private theorem cappedBallTicks_disjoint [Fintype J] (label : ℕ → Option J) (L t : ℕ) :
    (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint (cappedBallTicks label · L t) := by
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro s hi hj
  exact ne (Option.some_injective _ (((Finset.mem_filter.mp hi).2.1).symm.trans
    (Finset.mem_filter.mp hj).2.1))

variable [Fintype J]

private theorem eligibleTicks_union (label : ℕ → Option J) (L t : ℕ) :
    eligibleTicks label L t = Finset.univ.biUnion (cappedBallTicks label · L t) := by
  ext u
  simp only [eligibleTicks,cappedBallTicks,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_univ,
    true_and,weightedEligible]
  exact ⟨fun ⟨inside,i,h⟩ => ⟨i,inside,h⟩,fun ⟨i,inside,h⟩ => ⟨inside,i,h⟩⟩

private theorem eligibleTicks_card (label : ℕ → Option J) (L t : ℕ) :
    (eligibleTicks label L t).card ≤ Fintype.card J * L := by
  rw [eligibleTicks_union,Finset.card_biUnion (cappedBallTicks_disjoint label L t)]
  calc
    _ ≤ ∑ _i : J, L := Finset.sum_le_sum fun i _ => (cappedBallTicks_card label i L t).trans_le
      (min_le_left _ _)
    _ = _ := by simp

private theorem eligibleWeights (label : ℕ → Option J) (weight : J → ℝ) (L t : ℕ) :
    (∑ u ∈ eligibleTicks label L t, ballWeight weight (label u)) =
      ∑ i, ((min L (weightedBallVisits label i t) : ℕ) : ℝ) * weight i := by
  rw [eligibleTicks_union,Finset.sum_biUnion (cappedBallTicks_disjoint label L t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _u ∈ cappedBallTicks label i L t, weight i := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [(Finset.mem_filter.mp hu).2.1]
      rfl
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,cappedBallTicks_card]

omit [Fintype J] in
private theorem eligibleWeights_terminal (label : ℕ → Option J) (weight : J → ℝ)
    (weight1 : ∀ i, weight i ≤ 1) (L t : ℕ) :
    (∑ u ∈ eligibleTicks label L (t+1), ballWeight weight (label u)) ≤
      (∑ u ∈ eligibleTicks label L t, ballWeight weight (label u)) + 1 := by
  by_cases good : weightedEligible label L t
  · have fresh : t ∉ eligibleTicks label L t := by simp [eligibleTicks]
    have eq : eligibleTicks label L (t+1) = insert t (eligibleTicks label L t) := by
      simp [eligibleTicks,Finset.range_succ,Finset.filter_insert,good]
    rw [eq,Finset.sum_insert fresh,add_comm]
    apply add_le_add_left
    obtain ⟨i,hi,_⟩ := good
    simpa [hi,ballWeight] using weight1 i
  · have eq : eligibleTicks label L (t+1) = eligibleTicks label L t := by
      simp [eligibleTicks,Finset.range_succ,Finset.filter_insert,good]
    rw [eq]
    linarith

end Visits

section TrialSchedule

variable {J : Type*}

structure WeightedTrialReport where
  shortEnd : ℕ
  finish : ℕ
  success : Bool

/-- Deterministic properties of the observed path and the two half-open
pieces of each possible live trial. A reward may instead be earned by
interruption at the terminal tick. -/
structure WeightedTrialPath (label : ℕ → Option J) (parentVisit : ℕ → Prop)
    (kill L : ℕ) (report : ℕ → WeightedTrialReport) (reward : ℝ) : Prop where
  times : ∀ t < kill, weightedEligible label L t →
    t < (report t).shortEnd ∧ (report t).shortEnd ≤ (report t).finish ∧ (report t).finish ≤ kill
  short : ∀ t < kill, weightedEligible label L t → ∀ u ∈ Finset.Ico t (report t).shortEnd,
    ∀ i, label u = some i → label t = some i
  continuation : ∀ t < kill, weightedEligible label L t →
    ∀ u ∈ Finset.Ico (report t).shortEnd (report t).finish, label u = none
  earns : ∀ t < kill, weightedEligible label L t → (report t).success = true →
    (report t).finish < kill →
    reward ≤ (((Finset.Ico (report t).shortEnd (report t).finish).filter parentVisit).card : ℝ)

private noncomputable def trialSearch (label : ℕ → Option J) (L kill lower : ℕ) : ℕ :=
  firstRecordTick (fun t => lower ≤ t ∧ weightedEligible label L t) kill

/-- Padded reports carry no duration and no success. -/
noncomputable def weightedReportAt (report : ℕ → WeightedTrialReport) (kill t : ℕ) :
    WeightedTrialReport :=
  if t < kill then report t else ⟨kill,kill,false⟩

/-- Search resumes at the endpoint itself, which is outside the preceding
half-open trial. -/
noncomputable def weightedStart (label : ℕ → Option J) (L kill : ℕ)
    (report : ℕ → WeightedTrialReport) : ℕ → ℕ
  | 0 => trialSearch label L kill 0
  | j+1 => trialSearch label L kill
      (weightedReportAt report kill (weightedStart label L kill report j)).finish

variable {label : ℕ → Option J} {parentVisit : ℕ → Prop} {L kill : ℕ}
    {report : ℕ → WeightedTrialReport} {reward : ℝ}

local notation "s" => weightedStart label L kill report
local notation "r" => fun j => weightedReportAt report kill (s j)

private theorem trialSearch_spec (lower : ℕ) :
    trialSearch label L kill lower ≤ kill ∧
      (∀ t < trialSearch label L kill lower, lower ≤ t → ¬weightedEligible label L t) ∧
      (trialSearch label L kill lower < kill → lower ≤ trialSearch label L kill lower ∧
        weightedEligible label L (trialSearch label L kill lower)) := by
  obtain ⟨le,earliest,ready⟩ := firstRecordTick_spec
    (fun t => lower ≤ t ∧ weightedEligible label L t) kill
  exact ⟨le,fun t ht low eligible => earliest t ht ⟨low,eligible⟩,ready⟩

theorem weightedStart_le (j : ℕ) : s j ≤ kill := by
  cases j <;> exact (trialSearch_spec _).1

theorem weightedStart_eligible (j : ℕ) (live : s j < kill) : weightedEligible label L (s j) := by
  cases j <;> exact ((trialSearch_spec _).2.2 live).2

theorem weightedReport_intervals (path : WeightedTrialPath label parentVisit kill L report reward)
    (j : ℕ) :
    s j ≤ (r j).shortEnd ∧ (r j).shortEnd ≤ (r j).finish ∧
      (r j).finish ≤ kill ∧ (r j).finish ≤ s (j+1) := by
  have before : s j ≤ kill := weightedStart_le _
  have stages : s j ≤ (r j).shortEnd ∧ (r j).shortEnd ≤ (r j).finish ∧
      (r j).finish ≤ kill := by
    by_cases live : s j < kill
    · obtain ⟨a,b,c⟩ := path.times (s j) live (weightedStart_eligible j live)
      simpa [weightedReportAt,live] using And.intro a.le (And.intro b c)
    · have eq : s j = kill := le_antisymm before (Nat.le_of_not_gt live)
      simp [weightedReportAt,eq]
  have next := (trialSearch_spec (label := label) (L := L) (kill := kill) (r j).finish).2.2
  by_cases live : s (j+1) < kill
  · exact ⟨stages.1,stages.2.1,stages.2.2,(next live).1⟩
  · exact ⟨stages.1,stages.2.1,stages.2.2,stages.2.2.trans (Nat.le_of_not_gt live)⟩

private theorem weightedStart_mono (path : WeightedTrialPath label parentVisit kill L report reward) :
    Monotone s := monotone_nat_of_le_succ fun j => by
  obtain ⟨b,c,_,d⟩ := weightedReport_intervals path j
  exact b.trans (c.trans d)

private theorem weightedStart_lt_succ (path : WeightedTrialPath label parentVisit kill L report reward)
    {j : ℕ} (live : s j < kill) : s j < s (j+1) := by
  have i := weightedReport_intervals path j
  have short : s j < (r j).shortEnd := by
    simpa [weightedReportAt,live] using (path.times _ live (weightedStart_eligible _ live)).1
  exact short.trans_le (i.2.1.trans i.2.2.2)

/-- If a next search starts later than an eligible visit, that visit was
already in the short portion. The interval from the short endpoint to
the next search excludes eligible visits, including at the old finish. -/
private theorem eligible_in_short (path : WeightedTrialPath label parentVisit kill L report reward)
    {t k : ℕ} (ends : s k = kill) (before : t < kill)
    (eligible : weightedEligible label L t) : ∃ j < k, t ∈ Finset.Ico (s j) (r j).shortEnd := by
  have initial : s 0 ≤ t := by
    by_contra! bad
    have earliest := (trialSearch_spec (label := label) (L := L) (kill := kill) 0).2.1
    exact earliest t bad (Nat.zero_le _) eligible
  have existsAfter : ∃ j, t < s j := ⟨k,ends.symm ▸ before⟩
  let j := Nat.find existsAfter
  have jpos : 0 < j := by
    have after : t < s j := Nat.find_spec existsAfter
    by_contra! zero
    have eq : j = 0 := by omega
    exact (not_lt_of_ge initial) (eq ▸ after)
  let i := j-1
  have next : i+1 = j := Nat.sub_add_cancel jpos
  have after : t < s (i+1) := next.symm ▸ Nat.find_spec existsAfter
  have start : s i ≤ t := le_of_not_gt (Nat.find_min existsAfter (by omega : i < j))
  have ik : i < k := by
    have jk : j ≤ k := Nat.find_min' existsAfter (ends.symm ▸ before)
    omega
  have live := start.trans_lt before
  have short : t < (r i).shortEnd := by
    by_contra! long
    have f : t < (r i).finish := by
      by_contra! atEnd
      exact (trialSearch_spec (label := label) (L := L) (kill := kill) (r i).finish).2.1
        t after atEnd eligible
    have none := path.continuation (s i) live (weightedStart_eligible i live) t
      (by simpa only [weightedReportAt,live,if_true,Finset.mem_Ico] using And.intro long f)
    obtain ⟨_,found,_⟩ := eligible
    rw [none] at found
    contradiction
  exact ⟨i,ik,Finset.mem_Ico.mpr ⟨start,short⟩⟩

/-- Positivity of a live short portion makes the starts distinct.
The number of live starts is at most the number of eligible visits. -/
theorem weightedStart_exhausted [Fintype J]
    (path : WeightedTrialPath label parentVisit kill L report reward) :
    s (Fintype.card J * L) = kill := by
  let B := Fintype.card J * L
  refine le_antisymm (weightedStart_le _) ?_
  by_contra! live
  have before (j : Fin (B+1)) : s j < kill := (weightedStart_mono path (by omega : j.val ≤ B)).trans_lt live
  let f (j : Fin (B+1)) : ↥(eligibleTicks label L kill) :=
    ⟨s j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (before j),weightedStart_eligible _ (before j)⟩⟩
  have strict : StrictMono (fun j : Fin (B+1) => s j) := by
    intro i j hij
    exact (weightedStart_lt_succ path (before i)).trans_le (weightedStart_mono path (by omega))
  have h := Fintype.card_le_of_injective f (fun i j eq => strict.injective (congrArg Subtype.val eq))
  simp only [Fintype.card_fin,Fintype.card_coe] at h
  have count := eligibleTicks_card label L kill
  dsimp [B] at h
  omega

/-- Half-open intervals of different trials are disjoint. -/
private theorem weightedIntervals_disjoint
    (path : WeightedTrialPath label parentVisit kill L report reward) (k : ℕ) :
    (↑(Finset.range k) : Set ℕ).PairwiseDisjoint (fun j => Finset.Ico (s j) (r j).finish) := by
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro t hi hj
  obtain ⟨ai,bi⟩ := Finset.mem_Ico.mp hi
  obtain ⟨aj,bj⟩ := Finset.mem_Ico.mp hj
  rcases lt_or_gt_of_ne ne with lt | lt
  · have order := (weightedReport_intervals path i).2.2.2.trans (weightedStart_mono path lt)
    omega
  · have order := (weightedReport_intervals path j).2.2.2.trans (weightedStart_mono path lt)
    omega

noncomputable def weightedDuration (label : ℕ → Option J) (weight : J → ℝ) (L kill : ℕ)
    (report : ℕ → WeightedTrialReport) (j : ℕ) : ℝ :=
  let start := weightedStart label L kill report j
  ballWeight weight (label start) * ((weightedReportAt report kill start).shortEnd-start : ℕ)

noncomputable def weightedSuccess (label : ℕ → Option J) (L kill : ℕ)
    (report : ℕ → WeightedTrialReport) (j : ℕ) : ℝ :=
  if (weightedReportAt report kill (weightedStart label L kill report j)).success then 1 else 0

/-- On the spent event all required visits have been charged to the
correct short portions, with loss at most one from the terminal tick. -/
theorem weightedDuration_spent [Fintype J] (path : WeightedTrialPath label parentVisit kill L report reward)
    (weight : J → ℝ) (w0 : ∀ i, 0 ≤ weight i) (w1 : ∀ i, weight i ≤ 1)
    (spent : ∀ i, L ≤ weightedBallVisits label i (kill+1)) :
    (L:ℝ)*∑ i, weight i - 1 ≤
      ∑ j ∈ Finset.range (Fintype.card J * L), weightedDuration label weight L kill report j := by
  let B := Fintype.card J * L
  let short (j : ℕ) := Finset.Ico (s j) (r j).shortEnd
  let g (t : ℕ) := ballWeight weight (label t)
  have g0 (t : ℕ) : 0 ≤ g t := by cases eq : label t <;> simp [g,eq,ballWeight,w0]
  have cover : eligibleTicks label L kill ⊆ (Finset.range B).biUnion short := by
    intro t ht
    obtain ⟨before,eligible⟩ := Finset.mem_filter.mp ht
    obtain ⟨j,hj,here⟩ := eligible_in_short path (weightedStart_exhausted path)
      (Finset.mem_range.mp before) eligible
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,here⟩
  have apart : (↑(Finset.range B) : Set ℕ).PairwiseDisjoint short := by
    intro i hi j hj ne
    refine (weightedIntervals_disjoint path B hi hj ne).mono ?_ ?_
    · intro t ht
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1,
        (Finset.mem_Ico.mp ht).2.trans_le (weightedReport_intervals path i).2.1⟩
    · intro t ht
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1,
        (Finset.mem_Ico.mp ht).2.trans_le (weightedReport_intervals path j).2.1⟩
  have perShort (j t : ℕ) (ht : t ∈ short j) : g t ≤ g (s j) := by
    have live : s j < kill := (Finset.mem_Ico.mp ht).1.trans_lt
      ((Finset.mem_Ico.mp ht).2.trans_le ((weightedReport_intervals path j).2.1.trans
        (weightedReport_intervals path j).2.2.1))
    cases ht' : label t with
    | none => simpa [g,ht',ballWeight] using g0 (s j)
    | some i =>
      have start := path.short (s j) live (weightedStart_eligible j live) t
        (by simpa [short,weightedReportAt,live] using ht) i ht'
      simp [g,ht',start]
  have mass : (∑ u ∈ eligibleTicks label L (kill+1), g u) = (L:ℝ)*∑ i, weight i := by
    simp_rw [g,eligibleWeights,fun i => min_eq_left (spent i)]
    rw [Finset.mul_sum]
  have lost := eligibleWeights_terminal label weight w1 L kill
  change ∑ u ∈ eligibleTicks label L (kill+1), g u ≤
    (∑ u ∈ eligibleTicks label L kill, g u)+1 at lost
  rw [mass] at lost
  calc
    _ ≤ ∑ u ∈ eligibleTicks label L kill, g u := sub_le_iff_le_add.mpr lost
    _ ≤ ∑ u ∈ (Finset.range B).biUnion short, g u :=
      Finset.sum_le_sum_of_subset_of_nonneg cover (fun t _ _ => g0 t)
    _ = ∑ j ∈ Finset.range B, ∑ u ∈ short j, g u := Finset.sum_biUnion apart
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        _ ≤ ∑ _u ∈ short j, g (s j) := Finset.sum_le_sum fun t ht => perShort j t ht
        _ = _ := by simp [short,g,weightedDuration,Nat.card_Ico,mul_comm]

private theorem success_live (j : ℕ) (ok : (r j).success = true) : s j < kill := by
  by_contra! padded
  simp [weightedReportAt,not_lt_of_ge padded] at ok

/-- A success before interruption charges a disjoint half-open set of
parent visits. At most one success can be charged to interruption. -/
theorem weightedSuccess_count (path : WeightedTrialPath label parentVisit kill L report reward)
    (B M : ℕ) (rewardPos : 0 < reward)
    (parentCap : ((Finset.range kill).filter parentVisit).card ≤ M) :
    (∑ j ∈ Finset.range B, weightedSuccess label L kill report j) ≤ 1 + (M:ℝ)/reward := by
  let successes := (Finset.range B).filter fun j => (r j).success = true
  let early := successes.filter fun j => (r j).finish < kill
  let late := successes.filter fun j => ¬(r j).finish < kill
  let paid (j : ℕ) := (Finset.Ico (r j).shortEnd (r j).finish).filter parentVisit
  have pay (j) (hj : j ∈ early) : reward ≤ ((paid j).card : ℝ) := by
    obtain ⟨hgood,earlyEnd⟩ := Finset.mem_filter.mp hj
    have ok := (Finset.mem_filter.mp hgood).2
    have live := success_live j ok
    simpa only [paid,weightedReportAt,live,if_true] using
      path.earns (s j) live (weightedStart_eligible j live)
        (by simpa [weightedReportAt,live] using ok)
        (by simpa [weightedReportAt,live] using earlyEnd)
  have disjoint : (↑early : Set ℕ).PairwiseDisjoint paid := by
    intro i hi j hj ne
    have rg (k) (hk : k ∈ early) : k ∈ Finset.range B :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
    refine (weightedIntervals_disjoint path B (rg i hi) (rg j hj) ne).mono ?_ ?_
    all_goals
      intro t ht
      obtain ⟨start,finish⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
      exact Finset.mem_Ico.mpr ⟨(weightedReport_intervals path _).1.trans start,finish⟩
  have allPaid : early.biUnion paid ⊆ (Finset.range kill).filter parentVisit := by
    intro t ht
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨interval,visits⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_Ico.mp interval).2.trans_le (weightedReport_intervals path j).2.2.1),visits⟩
  have earlyBound : (early.card:ℝ) ≤ M/reward := by
    apply (le_div_iff₀ rewardPos).mpr
    calc
      _ = ∑ _j ∈ early, reward := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ early, ((paid j).card : ℝ) := Finset.sum_le_sum pay
      _ = ((early.biUnion paid).card:ℝ) := by rw [Finset.card_biUnion disjoint,Nat.cast_sum]
      _ ≤ M := by exact_mod_cast (Finset.card_le_card allPaid).trans parentCap
  have atMostOne : late.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have noLater (i j : ℕ) (hi : i ∈ late) (hj : j ∈ late) (lt : i < j) : False := by
      have noEarly := (Finset.mem_filter.mp hi).2
      have live := success_live j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have order := (weightedReport_intervals path i).2.2.2.trans (weightedStart_mono path lt)
      exact noEarly (order.trans_lt live)
    rcases lt_or_gt_of_ne ne with h | h
    · exact noLater i j hi hj h
    · exact noLater j i hj hi h
  have split : early.card+late.card = successes.card :=
    Finset.filter_card_add_filter_neg_card_eq_card _
  have counts : (∑ j ∈ Finset.range B, weightedSuccess label L kill report j) = (successes.card:ℝ) := by
    simp [successes,weightedSuccess,Finset.sum_filter]
  rw [counts,← split,Nat.cast_add]
  have lateBound : (late.card:ℝ) ≤ 1 := by exact_mod_cast atMostOne
  linarith

end TrialSchedule

section ExponentialEstimate

private theorem weightedStep_pointwise (H y I : ℝ)
    (y0 : 0 ≤ y) (yH : y ≤ H) (indicator : I = 0 ∨ I = 1) :
    Real.exp (y-I) ≤ 1 + Real.exp H*y - (1-Real.exp (-1))*I := by
  have diff := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos y).ne'] at diff
  have inc : Real.exp y-1 ≤ Real.exp H*y := by
    have bound := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr yH) y0
    linarith only [diff,bound,show (-y+1)*Real.exp y = Real.exp y-Real.exp y*y by ring]
  rcases indicator with rfl | rfl
  · simp only [sub_zero,mul_zero]
    linarith only [inc]
  · rw [sub_eq_add_neg y 1,Real.exp_add]
    have one : Real.exp (-1) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by norm_num)
    have scaled := mul_le_mul_of_nonneg_right inc (Real.exp_pos (-1)).le
    have drop := mul_le_mul_of_nonneg_left one (mul_nonneg (Real.exp_pos H).le y0)
    linarith only [scaled,drop, show (Real.exp y-1)*Real.exp (-1) =
      Real.exp y*Real.exp (-1)-Real.exp (-1) by ring]

noncomputable def weightedTrialLambda (H C c : ℝ) : ℝ :=
  min 1 ((1-Real.exp (-1))*c / (Real.exp H*C))

theorem weightedTrialLambda_spec (H C c : ℝ) (Cpos : 0 < C) (cpos : 0 < c) :
    let lam := weightedTrialLambda H C c
    0 < lam ∧ lam ≤ 1 ∧ Real.exp H*lam*C ≤ (1-Real.exp (-1))*c := by
  let cap := (1-Real.exp (-1))*c / (Real.exp H*C)
  have pos : 0 < 1-Real.exp (-1) := by
    rw [sub_pos,← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have cp : 0 < cap := div_pos (mul_pos pos cpos) (mul_pos (Real.exp_pos H) Cpos)
  refine ⟨lt_min zero_lt_one cp, min_le_left _ _,?_⟩
  have h := (le_div_iff₀ (mul_pos (Real.exp_pos H) Cpos)).mp (min_le_right 1 cap)
  change Real.exp H*min 1 cap*C ≤ _
  nlinarith only [h]

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Exponential bound from the conditional mean of the normalized short
duration and the conditional chance of reward or interruption. -/
theorem weightedStep_exp (D I : Ω → ℝ) (H C c θ w lam : ℝ)
    (lam0 : 0 ≤ lam) (lam1 : lam ≤ 1) (w0 : 0 ≤ w) (w1 : w ≤ 1) (θ0 : 0 ≤ θ)
    (margin : Real.exp H*lam*C ≤ (1-Real.exp (-1))*c)
    (bounded : ∀ v, 0 ≤ D v ∧ D v ≤ H) (indicator : ∀ v, I v = 0 ∨ I v = 1)
    (duration : (∫ v, D v ∂μ) ≤ C*θ) (success : c*θ*w ≤ ∫ v, I v ∂μ) :
    (∫ v, Real.exp (lam*w*D v-I v) ∂μ) ≤ 1 := by
  have B0 (v) : 0 ≤ lam*w*D v := mul_nonneg (mul_nonneg lam0 w0) (bounded v).1
  have BH (v) : lam*w*D v ≤ H := calc
    _ ≤ 1 * D v := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right lam1 w0).trans (by simpa using w1)) (bounded v).1
    _ ≤ H := by simpa using (bounded v).2
  have h := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
    (fun v => weightedStep_pointwise H (lam*w*D v) (I v) (B0 v) (BH v) (indicator v))
  simp only [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul] at h
  have pos : 0 ≤ 1-Real.exp (-1) := by
    rw [sub_nonneg, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  have a := mul_le_mul_of_nonneg_left duration (mul_nonneg (Real.exp_pos H).le (mul_nonneg lam0 w0))
  have b := mul_le_mul_of_nonneg_left success pos
  have cost := mul_le_mul_of_nonneg_right margin (mul_nonneg θ0 w0)
  linarith only [h,a,b,cost,
    show Real.exp H*(lam*w*(C*θ)) = Real.exp H*lam*C*(θ*w) by ring,
    show (1-Real.exp (-1))*(c*θ*w) = (1-Real.exp (-1))*c*(θ*w) by ring]

/-- Multiply the conditional bounds and apply exponential Markov on the
event whose accumulated score has a given pathwise lower bound. -/
theorem weightedTrial_exp_tail {H : Type*} (history : ℕ → Ω → H) (score : ℕ → Ω → ℝ)
    (K : ℕ) (E : Set Ω) (threshold : ℝ)
    (known : ∀ j < K, ∀ u v, history j u = history j v →
      (∑ i ∈ Finset.range j, score i u) = ∑ i ∈ Finset.range j, score i v)
    (localBound : ∀ j < K, ∀ u, let A := history j ⁻¹' {history j u}; μ A ≠ 0 →
      (∫ v, Real.exp (score j v) ∂cond μ A) ≤ 1)
    (lower : ∀ u ∈ E, threshold ≤ ∑ j ∈ Finset.range K, score j u) :
    μ.real E ≤ Real.exp (-threshold) := by
  let S := fun j u => ∑ i ∈ Finset.range j, score i u
  have mg (j : ℕ) (hj : j ≤ K) : (∫ u, Real.exp (S j u) ∂μ) ≤ 1 := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      have jK : j < K := hj
      simp only [S,Finset.sum_range_succ,Real.exp_add]
      have h := history_mul_le μ (history j) (fun u => Real.exp (S j u))
        (fun v => Real.exp (score j v)) 1 (fun _ => (Real.exp_pos _).le)
        (fun u v same => congrArg Real.exp (known j jK u v same)) (localBound j jK)
      exact (by simpa only [one_mul] using h : _ ≤ ∫ u, Real.exp (S j u) ∂μ).trans (ih jK.le)
  have pointwise (u) : E.indicator (fun _ => Real.exp threshold) u ≤ Real.exp (S K u) := by
    by_cases h : u ∈ E
    · rw [Set.indicator_of_mem h]
      exact Real.exp_le_exp.mpr (lower u h)
    · rw [Set.indicator_of_not_mem h]
      positivity
  have bound := (integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite pointwise).trans (mg K le_rfl)
  rw [integral_indicator_const _ (Set.to_countable E).measurableSet,smul_eq_mul] at bound
  rw [Real.exp_neg,← one_div]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr bound

end ExponentialEstimate

section ObservedSchedule

variable {A J : Type*} {N L M : ℕ} {ell H reward : ℝ}

def sameProposalPrefix (u v : Fin N → A) (t : ℕ) : Prop :=
  ∀ j : Fin N, j.val < t → u j = v j

private theorem sameProposalPrefix.mono {u v : Fin N → A} {s t : ℕ}
    (h : sameProposalPrefix u v t) (le : s ≤ t) : sameProposalPrefix u v s :=
  fun i hi => h i (hi.trans_le le)

private theorem sameProposalPrefix.symm {u v : Fin N → A} {t : ℕ}
    (h : sameProposalPrefix u v t) : sameProposalPrefix v u t :=
  fun i hi => (h i hi).symm

/-- Quantities read from the observed proposal path. The report of a live
trial is fixed by its final prefix, even when its short portion ends
earlier. -/
structure ObservedWeightedTrials (A J : Type*) (N L M : ℕ) (ell H reward : ℝ) where
  label : (Fin N → A) → ℕ → Option J
  parentVisit : (Fin N → A) → ℕ → Prop
  kill : (Fin N → A) → ℕ
  report : (Fin N → A) → ℕ → WeightedTrialReport
  killStop : ProposalStoppingRule kill
  killBound : ∀ u, kill u ≤ N
  labelKnown : ∀ t u v, sameProposalPrefix u v t → label u t = label v t
  reportKnown : ∀ t u v, t < kill u → weightedEligible (label u) L t →
    sameProposalPrefix u v (report u t).finish → report u t = report v t
  path : ∀ u, WeightedTrialPath (label u) (parentVisit u) (kill u) L (report u) reward
  parentCap : ∀ u, ((Finset.range (kill u)).filter (parentVisit u)).card ≤ M
  durationBound : ∀ u t, t < kill u → weightedEligible (label u) L t →
    (((report u t).shortEnd-t : ℕ):ℝ) ≤ H*ell^2

namespace ObservedWeightedTrials

variable (X : ObservedWeightedTrials A J N L M ell H reward)

noncomputable def start (j : ℕ) (u : Fin N → A) : ℕ :=
  weightedStart (X.label u) L (X.kill u) (X.report u) j

noncomputable def result (j : ℕ) (u : Fin N → A) : WeightedTrialReport :=
  weightedReportAt (X.report u) (X.kill u) (X.start j u)

noncomputable def duration (j : ℕ) (u : Fin N → A) : ℝ :=
  ((X.result j u).shortEnd-X.start j u : ℕ)

noncomputable def success (j : ℕ) (u : Fin N → A) : ℝ :=
  weightedSuccess (X.label u) L (X.kill u) (X.report u) j

noncomputable def charge (weight : J → ℝ) (j : ℕ) (u : Fin N → A) : ℝ :=
  weightedDuration (X.label u) weight L (X.kill u) (X.report u) j

private theorem start_le (j : ℕ) (u : Fin N → A) : X.start j u ≤ X.kill u :=
  weightedStart_le j

private theorem start_mono (u : Fin N → A) : Monotone (fun j => X.start j u) :=
  weightedStart_mono (X.path u)

private theorem finish_le_next (j : ℕ) (u : Fin N → A) : (X.result j u).finish ≤ X.start (j+1) u :=
  (weightedReport_intervals (X.path u) j).2.2.2

private theorem start_le_finish (j : ℕ) (u : Fin N → A) : X.start j u ≤ (X.result j u).finish :=
  let h := weightedReport_intervals (X.path u) j
  h.1.trans h.2.1

private theorem eligible_known {t : ℕ} {u v : Fin N → A} (same : sameProposalPrefix u v t) :
    weightedEligible (X.label u) L t ↔ weightedEligible (X.label v) L t := by
  have count (i : J) : weightedBallVisits (X.label u) i t = weightedBallVisits (X.label v) i t := by
    unfold weightedBallVisits
    congr 1
    ext r
    by_cases h : r ∈ Finset.range t
    · simp only [Finset.mem_filter,h,true_and]
      rw [X.labelKnown r u v (same.mono (Finset.mem_range.mp h).le)]
    · simp [h]
  simp only [weightedEligible, X.labelKnown t u v same, count]

private theorem live_known {t : ℕ} {u v : Fin N → A} (same : sameProposalPrefix u v t) :
    t < X.kill u ↔ t < X.kill v := by
  have one (u v) (h : sameProposalPrefix u v t) (alive : t < X.kill u) : t < X.kill v := by
    by_contra! dead
    have eq := X.killStop v u (h.symm.mono dead)
    omega
  exact ⟨one u v same,one v u same.symm⟩

private theorem result_known {j : ℕ} {u v : Fin N → A}
    (startEq : X.start j u = X.start j v)
    (same : sameProposalPrefix u v (X.result j u).finish) :
    X.result j u = X.result j v := by
  have early := same.mono (X.start_le_finish j u)
  by_cases live : X.start j u < X.kill u
  · have live' : X.start j v < X.kill v := startEq ▸ (X.live_known early).mp live
    have eligible : weightedEligible (X.label u) L (X.start j u) := weightedStart_eligible j live
    have rep := X.reportKnown (X.start j u) u v live eligible
      (by simpa [result,weightedReportAt,live] using same)
    have a : X.result j u = X.report u (X.start j u) := if_pos live
    have b : X.result j v = X.report v (X.start j v) := if_pos live'
    rwa [a,b,← startEq]
  · have padded : X.start j u = X.kill u := (X.start_le j u).antisymm (Nat.le_of_not_gt live)
    have killEq := X.killStop u v (early.mono padded.ge)
    have padded' : X.start j v = X.kill v := startEq.symm.trans (padded.trans killEq.symm)
    simp [result,weightedReportAt,padded,padded',killEq]

/-- Starting and finishing a trial both use stopping rules in the
proposal filtration. Searching at the finish preserves the stopping rule. -/
theorem clockRules (j : ℕ) :
    ProposalStoppingRule (X.start j) ∧ ProposalStoppingRule (fun u => (X.result j u).finish) := by
  have findRule (prev : (Fin N → A) → ℕ) (stopPrev : ProposalStoppingRule prev) :
      ProposalStoppingRule (fun u => trialSearch (X.label u) L (X.kill u) (prev u)) := by
    apply firstRecordTick_stop _ _ X.killStop
    intro t u v h
    have forward (u v) (hs : sameProposalPrefix u v t) :
        prev u ≤ t ∧ weightedEligible (X.label u) L t →
          prev v ≤ t ∧ weightedEligible (X.label v) L t := by
      rintro ⟨le,ready⟩
      exact ⟨(stopPrev u v (hs.mono le)).symm ▸ le,(X.eligible_known hs).mp ready⟩
    exact ⟨forward u v h,forward v u (sameProposalPrefix.symm h)⟩
  have finishRule (j) (rule : ProposalStoppingRule (X.start j)) :
      ProposalStoppingRule (fun u => (X.result j u).finish) := by
    intro u v hs
    have same : sameProposalPrefix u v (X.result j u).finish := hs
    have eq := rule u v (same.mono (X.start_le_finish j u))
    exact (congrArg WeightedTrialReport.finish (X.result_known eq.symm same)).symm
  induction j with
  | zero =>
    have startRule : ProposalStoppingRule (X.start 0) := findRule (fun _ => 0) (by intro u v h; rfl)
    exact ⟨startRule,finishRule 0 startRule⟩
  | succ j ih =>
    have startRule : ProposalStoppingRule (X.start (j+1)) :=
      findRule (fun u => (X.result j u).finish) ih.2
    exact ⟨startRule,finishRule (j+1) startRule⟩

noncomputable def history (j : ℕ) (u : Fin N → A) : ℕ × List A :=
  stoppedProposalHistory (X.start j) u

private theorem prefix_of_history {j : ℕ} {u v : Fin N → A} (eq : X.history j u = X.history j v) :
    sameProposalPrefix u v (X.start j u) := by
  let k := X.start j u
  have hk : k ≤ N := (X.start_le j u).trans (X.killBound u)
  have vIn : v ∈ (X.start j |> stoppedProposalHistory) ⁻¹' {stoppedProposalHistory (X.start j) u} := eq.symm
  rw [stoppedHistoryAtom (X.start j) (X.clockRules j).1 u hk] at vIn
  have vEq : proposalPrefix k hk v = proposalPrefix k hk u := vIn
  intro i hi
  exact (congrFun vEq (⟨i.val,hi⟩ : Fin k)).symm

private theorem prior_known {i j : ℕ} (ij : i < j) {u v : Fin N → A}
    (eq : X.history j u = X.history j v) :
    X.result i u = X.result i v ∧ X.start i u = X.start i v ∧
      X.label u (X.start i u) = X.label v (X.start i v) := by
  have same := X.prefix_of_history eq
  have early := same.mono (X.start_mono u ij.le)
  have startEq := ((X.clockRules i).1 u v early).symm
  have finish := (X.finish_le_next i u).trans (X.start_mono u (Nat.succ_le_of_lt ij))
  refine ⟨X.result_known startEq (same.mono finish),startEq,?_⟩
  rw [← startEq]
  exact X.labelKnown _ _ _ early

end ObservedWeightedTrials

end ObservedSchedule

section WeightedBound

variable {A J : Type*} {N L M : ℕ} {ell H reward : ℝ}
variable [Fintype J] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

namespace ObservedWeightedTrials

variable (X : ObservedWeightedTrials A J N L M ell H reward)
variable (μ : Measure (Fin N → A)) [IsProbabilityMeasure μ]

/-- The entrance, inward crossing and continuation estimates supply
these two conditional moments on each live stopped-history atom.
In the application the charge parameter θ is p b / ℓ. -/
def momentBounds (weight : J → ℝ) (C c : ℝ) : Prop :=
  ∀ j < Fintype.card J * L, ∀ u, X.start j u < X.kill u →
    let E := X.history j ⁻¹' {X.history j u}
    μ E ≠ 0 →
    ∃ θ ≥ 0, (∫ v, X.duration j v / ell^2 ∂cond μ E) ≤ C*θ ∧
      c*θ*ballWeight weight (X.label u (X.start j u)) ≤ ∫ v, X.success j v ∂cond μ E

omit [Fintype J] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem charge_eq (weight : J → ℝ) (j : ℕ) (u : Fin N → A) :
    X.charge weight j u = ballWeight weight (X.label u (X.start j u)) * X.duration j u := rfl

omit [Fintype J] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem success_eq (j : ℕ) (u : Fin N → A) :
    X.success j u = if (X.result j u).success then 1 else 0 := rfl

omit [Fintype J] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem normalizedDuration_bounds (ellPos : 0 < ell) (H0 : 0 ≤ H)
    (j : ℕ) (v : Fin N → A) : 0 ≤ X.duration j v / ell^2 ∧ X.duration j v / ell^2 ≤ H := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (sq_nonneg ell),(div_le_iff₀ (sq_pos_of_pos ellPos)).mpr ?_⟩
  by_cases live : X.start j v < X.kill v
  · have bound := X.durationBound v (X.start j v) live (weightedStart_eligible j live)
    simpa [duration,result,weightedReportAt,live] using bound
  · have eq := (X.start_le j v).antisymm (Nat.le_of_not_gt live)
    simpa [duration,result,weightedReportAt,eq] using mul_nonneg H0 (sq_nonneg ell)

/-- The weighted spent-centre inequality, with the uniform choice of
lambda fixed before the list, the scales and the proposal history. -/
theorem tail (weight : J → ℝ) (C c : ℝ) (Cpos : 0 < C) (cpos : 0 < c)
    (ellPos : 0 < ell) (H0 : 0 ≤ H) (rewardPos : 0 < reward)
    (weight0 : ∀ i, 0 ≤ weight i) (weight1 : ∀ i, weight i ≤ 1)
    (moments : X.momentBounds μ weight C c) :
    μ.real {u | ∀ i, L ≤ weightedBallVisits (X.label u) i (X.kill u+1)} ≤
      Real.exp (1+(M:ℝ)/reward-(weightedTrialLambda H C c/ell^2)*((L:ℝ)*∑ i, weight i-1)) := by
  let lam := weightedTrialLambda H C c
  obtain ⟨lamPos,lam1,margin⟩ := weightedTrialLambda_spec H C c Cpos cpos
  change 0 < lam at lamPos
  let E := {u | ∀ i, L ≤ weightedBallVisits (X.label u) i (X.kill u+1)}
  let score j u := lam/ell^2*X.charge weight j u-X.success j u
  let B := Fintype.card J * L
  let b := lam/ell^2*((L:ℝ)*∑ i, weight i-1)-(1+(M:ℝ)/reward)
  have bound := weightedTrial_exp_tail μ X.history score B E b ?_ ?_ ?_
  · simpa [b,lam,neg_sub] using bound
  · intro j hj u v same
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨rep,tick,label⟩ := X.prior_known (Finset.mem_range.mp hi) same
    simp only [score,charge_eq,duration,success_eq]
    rw [label,rep,tick]
  · intro j hj u past mass
    let P := cond μ past
    letI : IsProbabilityMeasure P := cond_isProbabilityMeasure mass
    have support : ∀ᵐ v ∂P, v ∈ past := ae_cond_mem (Set.to_countable past).measurableSet
    by_cases live : X.start j u < X.kill u
    · obtain ⟨θ,θ0,dur,earn⟩ := moments j hj u live mass
      let w := ballWeight weight (X.label u (X.start j u))
      have bw (a : Option J) : 0 ≤ ballWeight weight a ∧ ballWeight weight a ≤ 1 := by
        cases a <;> simp [ballWeight, weight0, weight1]
      have good := weightedStep_exp P (fun v => X.duration j v / ell^2) (X.success j)
        H C c θ w lam lamPos.le lam1 (bw _).1 (bw _).2 θ0 margin
        (X.normalizedDuration_bounds ellPos H0 j)
        (by intro v; rw [X.success_eq]; split <;> simp) dur earn
      have eq : (∫ v, Real.exp (score j v) ∂P) =
          ∫ v, Real.exp (lam*w*(X.duration j v / ell^2)-X.success j v) ∂P := by
        apply integral_congr_ae
        filter_upwards [support] with v seen
        have histEq : X.history j u = X.history j v :=
          (show X.history j v = X.history j u from seen).symm
        have time : X.start j u = X.start j v := congrArg Prod.fst histEq
        have lab := X.labelKnown _ _ _ (X.prefix_of_history histEq)
        simp only [score,charge_eq,w,← time,← lab]
        congr 2
        ring
      exact eq.trans_le good
    · have padded : X.start j u = X.kill u := (X.start_le j u).antisymm (Nat.le_of_not_gt live)
      have eq : (∫ v, Real.exp (score j v) ∂P) = ∫ _v, (1:ℝ) ∂P := by
        apply integral_congr_ae
        filter_upwards [support] with v seen
        have histEq : X.history j u = X.history j v :=
          (show X.history j v = X.history j u from seen).symm
        have time : X.start j u = X.start j v := congrArg Prod.fst histEq
        have kill := X.killStop u v ((X.prefix_of_history histEq).mono padded.ge)
        have eqv : X.start j v = X.kill v := time.symm.trans (padded.trans kill.symm)
        simp [score,charge_eq,duration,success_eq,result,weightedReportAt,eqv]
      exact eq.trans_le (by simp)
  · intro u spent
    have cost := weightedDuration_spent (X.path u) weight weight0 weight1 spent
    have paid := weightedSuccess_count (X.path u) B M rewardPos (X.parentCap u)
    have nonneg : 0 ≤ lam/ell^2 := by positivity
    simpa only [b,score,Finset.sum_sub_distrib,← Finset.mul_sum] using
      sub_le_sub (mul_le_mul_of_nonneg_left cost nonneg) paid

end ObservedWeightedTrials

end WeightedBound

section ProposalTrial

variable {G I L J : Type*} [AddCommGroup G] {N : ℕ}

noncomputable def proposalTrialPosition (T : Table G I L) (origin : G × I × Marks G I)
    (u : Fin N → Rows I L) (t : ℕ) : G :=
  (run T origin ((List.ofFn u).take t)).1

theorem proposalTrialPosition_known (T : Table G I L) (origin : G × I × Marks G I)
    (t : ℕ) (u v : Fin N → Rows I L) (same : sameProposalPrefix u v t) :
    proposalTrialPosition T origin u t = proposalTrialPosition T origin v t := by
  have rows_eq : (List.ofFn u).take t = (List.ofFn v).take t := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      have h : i < min t N := by simpa using hi
      simpa only [List.getElem_take,List.getElem_ofFn] using
        same ⟨i,h.trans_le (min_le_right _ _)⟩ (h.trans_le (min_le_left _ _))
  simp [proposalTrialPosition,rows_eq]

omit [AddCommGroup G] in
/-- The short-path radius and separated centres give the required
single-ball charge for a short portion. -/
theorem weightedShort_sameBall [PseudoMetricSpace G] (centre : J → G)
    {i j : J} {x y : G} (ell : ℝ) (ellPos : 0 < ell)
    (apart : ∀ i j, i ≠ j → 100*ell ≤ dist (centre i) (centre j))
    (hitStart : dist x (centre i) ≤ ell) (hitLater : dist y (centre j) ≤ ell)
    (shortPath : dist x y ≤ 32*ell) : i = j := by
  by_contra ne
  apply (not_lt_of_ge (apart i j ne))
  calc
    _ ≤ dist x (centre i)+dist x (centre j) := dist_triangle_left _ _ _
    _ ≤ ell+(32*ell+ell) := add_le_add hitStart ((dist_triangle x y (centre j)).trans
      (add_le_add shortPath hitLater))
    _ < _ := by linarith only [ellPos]

/-- Switching to the half-open continuation count costs at most the
finish tick. For the manuscript's threshold the remaining count is at
least half the original target. -/
theorem weightedHalfOpen_reward (parentVisit : ℕ → Prop) (s finish : ℕ) (target : ℝ)
    (large : 2 ≤ target)
    (visits : target ≤ (((Finset.Icc s finish).filter parentVisit).card : ℝ)) :
    target/2 ≤ (((Finset.Ico s finish).filter parentVisit).card : ℝ) := by
  let U := (Finset.Ico s finish).filter parentVisit
  have cover : (Finset.Icc s finish).filter parentVisit ⊆ insert finish U := by
    intro t ht
    obtain ⟨inIcc,paid⟩ := Finset.mem_filter.mp ht
    obtain ⟨start,endTick⟩ := Finset.mem_Icc.mp inIcc
    rcases endTick.lt_or_eq with early | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨start,early⟩,paid⟩)
    · exact Finset.mem_insert_self _ _
  have card : (((Finset.Icc s finish).filter parentVisit).card : ℝ) ≤ (U.card:ℝ)+1 := by
    exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_insert_le finish U)
  linarith

variable {Lcap Mcap : ℕ} {ell H reward : ℝ}

/-- Read the ball labels and parent visits from the actual ORRW proposal
path. The report conditions are the observed entrance, short motion and
continuation rules for this path. -/
noncomputable def observedProposalWeightedTrials (T : Table G I L) (origin : G × I × Marks G I)
    (ball : G → Option J) (parent : Set G)
    (kill : (Fin N → Rows I L) → ℕ) (report : (Fin N → Rows I L) → ℕ → WeightedTrialReport)
    (stop : ProposalStoppingRule kill) (fit : ∀ u, kill u ≤ N) :
    let label := fun u t => ball (proposalTrialPosition T origin u t)
    let paid := fun u t => proposalTrialPosition T origin u t ∈ parent
    (∀ t u v, t < kill u → weightedEligible (label u) Lcap t →
      sameProposalPrefix u v (report u t).finish → report u t = report v t) →
    (∀ u, WeightedTrialPath (label u) (paid u) (kill u) Lcap (report u) reward) →
    (∀ u, ((Finset.range (kill u)).filter (paid u)).card ≤ Mcap) →
    (∀ u t, t < kill u → weightedEligible (label u) Lcap t →
      (((report u t).shortEnd-t : ℕ):ℝ) ≤ H*ell^2) →
    ObservedWeightedTrials (Rows I L) J N Lcap Mcap ell H reward := by
  intro label paid known path cap duration
  exact ⟨label,paid,kill,report,stop,fit,
    fun t u v h => congrArg ball (proposalTrialPosition_known T origin t u v h),
    known,path,cap,duration⟩

omit [AddCommGroup G] in
/-- Lemma 3.7's weighted bound on the proposal clock, with interruption
priority and terminal visits included in the spent-centre event. -/
theorem proposalWeightedTrialBound [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype J]
    (a : ℝ≥0∞) (ha : a ≤ 1) (R c₀ : ℝ) (Rpos : 0 < R) (c₀pos : 0 < c₀)
    (X : ObservedWeightedTrials (Rows I L) J N Lcap Mcap ell H (c₀*R^2/2))
    (weight : J → ℝ) (C c : ℝ) (Cpos : 0 < C) (cpos : 0 < c)
    (ellPos : 0 < ell) (H0 : 0 ≤ H) (w0 : ∀ i, 0 ≤ weight i) (w1 : ∀ i, weight i ≤ 1)
    (moments : X.momentBounds (iid (tickLaw I L a ha) N) weight C c) :
    (iid (tickLaw I L a ha) N).real
      {u | ∀ i, Lcap ≤ weightedBallVisits (X.label u) i (X.kill u+1)} ≤
      Real.exp (1+2*Mcap/(c₀*R^2) -
        (weightedTrialLambda H C c/ell^2)*((Lcap:ℝ)*∑ i, weight i-1)) := by
  simpa only [div_div_eq_mul_div, mul_comm (Mcap:ℝ) 2] using
    X.tail (iid (tickLaw I L a ha) N) weight C c Cpos cpos ellPos H0 (by positivity) w0 w1 moments

end ProposalTrial

#print axioms ObservedWeightedTrials.clockRules
#print axioms weightedDuration_spent
#print axioms proposalWeightedTrialBound

end ORRW.Theorem11.Occupation
