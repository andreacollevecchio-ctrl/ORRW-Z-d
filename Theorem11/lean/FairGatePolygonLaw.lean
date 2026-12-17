import PeriodicCompactPathLimits
import NearestCompactClockAssembly

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock ORRW.ClippedJumpClock ORRW.JumpClockTimeChange
open private gateOf from HalfIdleReadyClock
open private prefix_pos from ProposalPolygonMarginal
variable {d : ℕ} {L : Type*} [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

abbrev GateStream := ℕ → Bool
noncomputable abbrev gateLaw := Measure.infinitePi (fun _ : ℕ => fairGate)
abbrev RowStream (L : Type*) := ℕ → Rows Unit L
noncomputable abbrev gatedLaw (L : Type*) [Fintype L] [Nonempty L] [MeasurableSpace L]
    (a : ℝ≥0∞) (ha : a≤1) := gateLaw.prod (Measure.infinitePi (fun _ : ℕ => tickLaw Unit L a ha))

def activeTicks (g : GateStream) (k : ℕ) := ((List.range k).filter g).length

theorem activeTicks_succ (g : GateStream) (k : ℕ) :
    activeTicks g (k+1) = activeTicks g k + (if g k then 1 else 0) := by
  simp only [activeTicks,List.range_succ,List.filter_append,List.length_append]
  cases hg : g k <;> simp [hg]

theorem measurable_activeTicks (k : ℕ) : Measurable (fun g => activeTicks g k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [activeTicks_succ]
    exact ih.add ((measurable_of_finite (fun b : Bool => if b then (1:ℕ) else 0)).comp (measurable_pi_apply k))

noncomputable abbrev rowPosition (T : Table (Cell d) Unit L) :=
  tickPos T () (fun k (w : RowStream L) => w k) (cellCoordinates d) (fun _ => 0)

noncomputable def gatedPosition (T : Table (Cell d) Unit L)
    (z : GateStream × RowStream L) (k : ℕ) := rowPosition T z.2 (activeTicks z.1 k)

omit [Nonempty L] in
set_option maxHeartbeats 900000 in
theorem measurable_gatedPosition (T : Table (Cell d) Unit L) (k : ℕ) :
    Measurable fun z => gatedPosition T z k := by
  have h : Measurable (fun p : RowStream L × ℕ => rowPosition T p.1 p.2) :=
    measurable_from_prod_countable (measurable_tickPos T () (fun j (w : RowStream L) => w j) (cellCoordinates d) (fun _ => 0) (fun j => measurable_pi_apply j))
  exact h.comp (measurable_snd.prodMk ((measurable_activeTicks k).comp measurable_fst))

private def mask {m : ℕ} (w : Fin m → Rows Unit (L×Bool)) (j : Fin m) := gateOf (w j)
private def slots {m : ℕ} (g : Fin m → Bool) := ((List.finRange m).filter g).length
private def stats {m : ℕ} (w : Fin m → Rows Unit (L×Bool)) := (mask w,activeProposals (List.ofFn w))
private def firstRows (m : ℕ) (z : GateStream × RowStream L) :=
  let g := fun j : Fin m => z.1 j
  (g,List.ofFn fun j : Fin (slots g) => z.2 j.val)

local instance : MeasurableSpace (List (Rows Unit L)) := ⊤
local instance : MeasurableSingletonClass (List (Rows Unit L)) := ⟨fun _ => trivial⟩

omit [Nonempty L] in
private theorem measurable_firstRows (m : ℕ) : Measurable (firstRows (L := L) m) := by
  let g := fun (z : GateStream × RowStream L) (j : Fin m) => z.1 j
  have mg : Measurable g := measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp measurable_fst
  have h (n : ℕ) : Measurable (fun w : RowStream L => List.ofFn (fun j : Fin n => w j.val)) :=
    (measurable_of_finite (fun w : Fin n → Rows Unit L => List.ofFn w)).comp (measurable_pi_lambda _ fun j : Fin n => measurable_pi_apply j.val)
  have mh : Measurable (fun q : RowStream L × ℕ => List.ofFn fun j : Fin q.2 => q.1 j.val) := measurable_from_prod_countable h
  exact mg.prodMk (mh.comp (measurable_snd.prodMk ((measurable_of_finite slots).comp mg)))

private theorem stats_law (a : ℝ≥0∞) (ha : a≤1) (m : ℕ) :
    (iid (tickLaw Unit (L×Bool) a ha) m).map stats = (gatedLaw L a ha).map (firstRows m) := by
  let ν := tickLaw Unit L a ha
  apply Measure.ext_of_singleton
  rintro ⟨g,p⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
    Measure.map_apply (measurable_firstRows _) (measurableSet_singleton _)]
  let A := {w : Fin (slots g) → Rows Unit L | List.ofFn w=p}
  let gr := fun (w : GateStream) (j : Fin m) => w j.val
  let rr := fun (w : RowStream L) (j : Fin (slots g)) => w j.val
  have eq : firstRows m ⁻¹' {(g,p)} = (gr ⁻¹' {g}) ×ˢ (rr ⁻¹' A) := by
    ext z
    change ((gr z.1,List.ofFn (fun j : Fin (slots (gr z.1)) => z.2 j.val))=(g,p)) ↔ gr z.1=g ∧ rr z.2 ∈ A
    by_cases hg : gr z.1=g
    · simp [hg,rr,A]
    · simp [hg]
  have mg : MeasurePreserving gr gateLaw (iid fairGate m) := ⟨measurable_pi_lambda _ fun j => measurable_pi_apply j.val,coordinate_law _ _⟩
  have mr : MeasurePreserving rr (Measure.infinitePi fun _ : ℕ => ν) (iid ν (slots g)) :=
    ⟨measurable_pi_lambda _ fun j => measurable_pi_apply j.val,coordinate_law _ _⟩
  rw [eq,Measure.prod_prod,mg.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    mr.measure_preimage A.to_countable.measurableSet.nullMeasurableSet]
  convert active_word_mask_law (L := L) a ha m g {p} using 2
  ext w
  simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_setOf_eq,stats,Prod.mk.injEq,funext_iff]
  rfl

private def countPrefix {m : ℕ} (g : Fin m → Bool) (k : ℕ) :=
  (((List.finRange m).take k).filter g).length

private theorem count_restrict (g : GateStream) {m k : ℕ} (hk : k≤m) :
    countPrefix (fun j : Fin m => g j) k = activeTicks g k := by
  have eq : ((List.finRange m).take k).map Fin.val = List.range k := by
    rw [List.map_take,List.map_coe_finRange,List.take_range,min_eq_left hk]
  unfold countPrefix activeTicks
  rw [← eq,List.filter_map,List.length_map]
  rfl

omit [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem count_mask {m : ℕ} (w : Fin m → Rows Unit (L×Bool)) (k : ℕ) :
    countPrefix (mask w) k = activeClock (List.ofFn w) k := by
  have eq : List.ofFn w = (List.finRange m).map w := by simp [List.finRange,List.map_ofFn,Function.comp_def]
  simp only [countPrefix,activeClock,activeProposals,eq,← List.map_take,List.filter_map,List.length_map]
  rfl

private theorem polygon_congr_grid {H c : ℝ} {n : ℕ} {u v : ℕ → Fin d → ℝ}
    (h : ∀ k < gridSize H n, u k=v k) : polygon H c n u=polygon H c n v := by
  apply ContinuousMap.ext
  intro t
  unfold polygon interp
  dsimp
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

/-- Independent fair insertion of unused proposal ticks has exactly the periodic
half-idle polygon law. The signed stream keeps the acceptance coin at every active tick. -/
theorem gated_polygon_law (T : Table (Cell d) Unit L) (a : ℝ≥0∞) (ha : a≤1) (H : ℝ) (n : ℕ) :
    lawOf (gatedLaw L a ha) (measurable_polygon (measurable_gatedPosition T) H n) =
    proposalPolygonLaw (halfIdleTable T) () (tickLaw Unit (L×Bool) a ha) H n := by
  let m := gridSize H n
  let ν := tickLaw Unit (L×Bool) a ha
  let poly := fun z : (Fin m → Bool) × List (Rows Unit L) =>
    polygon H (ORRW.ClippedJumpClock.scale n) n (fun k => cellCoordinates d (pos T () z.2 (countPrefix z.1 k)))
  let read := fun (w : RowStream (L×Bool)) (j : Fin m) => w j.val
  have mr : Measurable read := measurable_pi_lambda _ fun j => measurable_pi_apply j.val
  have orig (w : RowStream (L×Bool)) : poly (stats (read w)) =
      polygon H (ORRW.ClippedJumpClock.scale n) n (rowPosition (halfIdleTable T) w) := by
    apply polygon_congr_grid
    intro k hk
    change cellCoordinates d (pos T () (activeProposals (List.ofFn (read w))) (countPrefix (mask (read w)) k)) = _
    rw [count_mask,← halfIdle_pos_clock]
    exact prefix_pos _ _ _ hk.le
  have slow (z : GateStream × RowStream L) : poly (firstRows m z) =
      polygon H (ORRW.ClippedJumpClock.scale n) n (gatedPosition T z) := by
    apply polygon_congr_grid
    intro k hk
    let g := fun j : Fin m => z.1 j
    have len : slots g = activeTicks z.1 m := by
      simpa [countPrefix,slots,g,List.take_of_length_le (show (List.finRange m).length≤m by simp)] using count_restrict z.1 (le_refl m)
    have mk : activeTicks z.1 k ≤ slots g := by
      rw [len]
      exact (monotone_nat_of_le_succ fun t => by rw [activeTicks_succ]; omega : Monotone (activeTicks z.1)) hk.le
    change cellCoordinates d (pos T () (List.ofFn fun j : Fin (slots g) => z.2 j.val) (countPrefix g k))=_
    rw [count_restrict z.1 hk.le]
    exact prefix_pos _ _ _ mk
  apply Subtype.ext
  change (gatedLaw L a ha).map _ = (Measure.infinitePi fun _ : ℕ => ν).map _
  rw [show (fun z => polygon H (ORRW.ClippedJumpClock.scale n) n (gatedPosition T z))=poly ∘ firstRows m from (funext slow).symm,
    show (fun w => polygon H (ORRW.ClippedJumpClock.scale n) n (rowPosition (halfIdleTable T) w))=(poly ∘ stats) ∘ read from (funext orig).symm]
  have mp : Measurable poly := measurable_of_countable _
  rw [← Measure.map_map mp (measurable_firstRows m), ← stats_law, ← Measure.map_map (mp.comp (measurable_of_finite stats)) mr, show (Measure.infinitePi fun _ : ℕ => ν).map read = iid ν m from coordinate_law ν m, Measure.map_map mp (measurable_of_finite stats)]

end ORRW.Theorem11.Coupling
