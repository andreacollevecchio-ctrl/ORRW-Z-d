import JumpRetryClock
import GlobalSpliceStages

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum
open ORRW.Theorem11.GridCoupling.GenuineJump
open private ORRW.Theorem11.Coupling.section_real_le from GlobalSpliceStages

variable {d : ℕ} [NeZero d]

private abbrev origin : MarkedSite d := (0,∅)

def pairReadyWindows (a : ℝ≥0∞) (ha : a≤1) (H : ℕ) (V : ℝ)
    {i j : ℕ} (p : (Fin i → Choices d) × (Fin j → Choices d)) : Prop :=
  ∀ b, b+H ≤ j → ∃ t, b≤t ∧ t<b+H ∧
    canRetry a ha (jumpRun origin (List.ofFn p.1)) origin V p.2 t

noncomputable def splitObserved (i j : ℕ) (v : Fin (i+j) → JumpRow d) :
    (Fin i → Choices d) × (Fin j → Choices d) :=
  (proposalPrefix i (by omega) (fun k => observe (v k)),proposalSuffix i j le_rfl (fun k => observe (v k)))

private theorem splitObserved_law (a : ℝ≥0∞) (ha : a≤1) (i j : ℕ) :
    MeasurePreserving (splitObserved i j) (jumpRowsLaw d a ha (i+j))
      ((iid (choiceLaw a ha) i).prod (iid (choiceLaw a ha) j)) :=
  (proposalSplitLaw (choiceLaw a ha) (i+j) i j le_rfl).comp (choices_preserving a ha (i+j))

theorem jumpRun_prefix_append {B : Type*} {s t : ℕ} (w : Fin (s+t) → B) :
    List.ofFn (proposalPrefix s (by omega) w) ++ List.ofFn (proposalSuffix s t le_rfl w) =
      List.ofFn w := by
  rw [prefixList]
  apply Eq.trans _ (List.take_append_drop s (List.ofFn w))
  congr 1
  apply List.ext_getElem
  · simp
  · intro k _ _
    simp only [List.getElem_ofFn,List.getElem_drop]
    rfl

noncomputable def spliceSeparation (l : Fin d) {i j : ℕ}
    (p : (Fin i → Choices d) × (Fin j → Choices d)) : ℝ :=
  separation (jumpRun origin (List.ofFn p.1)) origin p.2 j l

/-- Both marked runs in the splice use the same suffix. The starting marks of
the continuing run are those accumulated during the observed prefix. -/
theorem directJumpError_choice_ae (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (l : Fin d) (i j : ℕ) :
    ∀ᵐ v ∂jumpRowsLaw d a ha (i+j),
      directJumpError l i j v = spliceSeparation l (splitObserved i j v) := by
  let ν := rowLaw' (Dir d) a ha
  have pm := selectRows ν (⟨Fin.castLE (Nat.le_add_right i j),Fin.castLE_injective _⟩ : Fin i ↪ Fin (i+j))
  have sm := selectRows ν (⟨Fin.natAdd i,fun x y h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩ : Fin j ↪ Fin (i+j))
  filter_upwards [choice_position_ae a ha ap (i+j),pm.quasiMeasurePreserving.ae (choice_position_ae a ha ap i),
    sm.quasiMeasurePreserving.ae (choice_position_ae a ha ap j)] with v full left right
  let w := fun k => observe (v k)
  let x := proposalPrefix i (by omega : i ≤ i+j) w
  let y := proposalSuffix i j le_rfl w
  change (jumpRun origin (List.ofFn w)).1 = _ at full
  change (jumpRun origin (List.ofFn x)).1 = rowPosition i (proposalPrefix i (by omega) v) at left
  change (jumpRun origin (List.ofFn y)).1 = rowPosition j (proposalSuffix i j le_rfl v) at right
  unfold directJumpError rowCoord
  rw [←full,←left,←right,←jumpRun_prefix_append w]
  change _ = ((separation (jumpRun origin (List.ofFn x)) origin y j l : ℤ) : ℝ)
  have takeY : (List.ofFn y).take j = List.ofFn y := List.take_of_length_le (by simp)
  simp [separation,atJump,jumpRun,List.foldl_append,origin,takeY] 
  ring

/-- The splice tail is bounded by one probability for exceptional windows on the actual
pair of paths, plus the geometric failure term. No uniform estimate over prefix marks is used. -/
theorem directJumpError_retry_bound (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (half : 1/2≤a.toReal)
    (l : Fin d) (i j H N : ℕ) (V : ℝ) (hV : 0≤V) :
    let ν := choiceLaw (d := d) a ha
    (jumpRowsLaw d a ha (i+j)).real
      {v | 2*((H:ℝ)+1)*(N+1:ℝ) < |directJumpError l i j v|} ≤
      ((iid ν i).prod (iid ν j)).real {p | ¬pairReadyWindows a ha H V p} +
      (1-Real.exp (-(4*(1-a.toReal)*V)))^(N+1) := by
  intro ν
  let P := iid ν i
  let Q := iid ν j
  let D := {p : (Fin i → Choices d) × (Fin j → Choices d) |
    2*((H:ℝ)+1)*(N+1:ℝ) < |spliceSeparation l p|}
  let G := {p : (Fin i → Choices d) × (Fin j → Choices d) | pairReadyWindows a ha H V p}
  let q := 1-Real.exp (-(4*(1-a.toReal)*V))
  have eq := (splitObserved_law a ha i j).measure_preimage (Set.to_countable D).measurableSet.nullMeasurableSet
  have lawEq : (jumpRowsLaw d a ha (i+j)).real {v | 2*((H:ℝ)+1)*(N+1:ℝ) < |directJumpError l i j v|} =
      (P.prod Q).real D := by
    unfold Measure.real
    rw [←eq]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [directJumpError_choice_ae a ha ap l i j] with v hv
    change (_ < |directJumpError l i j v|) = (_ < |spliceSeparation l (splitObserved i j v)|)
    rw [hv]
  rw [lawEq]
  have hq : 0≤q := by
    have le : a.toReal≤1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr le) hV]))
  have fiber (x : Fin i → Choices d) : Q.real (Prod.mk x ⁻¹' (G ∩ D)) ≤ q^(N+1) := by
    apply le_trans _ (jump_error_on_ready_windows a ha half (jumpRun origin (List.ofFn x)) origin j H N l V hV)
    exact measureReal_mono (fun y h => ⟨h.1, j,le_rfl,h.2⟩)
  have joint := ORRW.Theorem11.Coupling.section_real_le P Q (G ∩ D) (q^(N+1)) (pow_nonneg hq _) fiber
  calc
    (P.prod Q).real D ≤ (P.prod Q).real (Gᶜ ∪ (G ∩ D)) := measureReal_mono (by intro t ht; by_cases h : t ∈ G <;> aesop)
    _ ≤ (P.prod Q).real Gᶜ + (P.prod Q).real (G ∩ D) := measureReal_union_le _ _
    _ ≤ _ := add_le_add_left joint _

#print axioms directJumpError_choice_ae
#print axioms directJumpError_retry_bound
end ORRW.FreshLatticeSymmetry.NN
