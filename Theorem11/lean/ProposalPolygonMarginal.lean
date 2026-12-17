import VaryingPathCouplings
import SpliceCovarianceLimit
import PolicyStoppedComparison

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology Matrix InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock ORRW.ClippedJumpClock ORRW.JumpClockTimeChange
variable {d : ℕ} {I L : Type*}
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

def cellCoordinates (d : ℕ) : Cell d →+ (Fin d → ℝ) where
  toFun := WithLp.equiv 2 _
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def wordPolygon (T : Table (Cell d) I L) (i : I) (H : ℝ) (n : ℕ)
    {m : ℕ} (w : Fin m → Rows I L) : C(Interval H, Fin d → ℝ) :=
  polygon H (ORRW.ClippedJumpClock.scale n) n (fun k => cellCoordinates d (pos T i (List.ofFn w) k))

theorem wordPolygon_apply (T : Table (Cell d) I L) (i : I) (H : ℝ) (n : ℕ)
    {m : ℕ} (w : Fin m → Rows I L) (t : Interval H) :
    wordPolygon T i H n w t = ORRW.ClippedJumpClock.scale n • cellCoordinates d (proposalPath T i w (n * (t:ℝ))) := by
  unfold wordPolygon polygon
  dsimp only [ContinuousMap.coe_mk]
  rw [interp_eval _ _ (mul_nonneg (Nat.cast_nonneg _) t.2.1) (grid_covers n t)]
  rfl

private theorem prefix_pos (T : Table (Cell d) I L) (i : I) (w : ℕ → Rows I L)
    {m k : ℕ} (hk : k ≤ m) :
    cellCoordinates d (pos T i (List.ofFn fun j : Fin m => w j) k) =
    tickPos T i (fun j ω => ω j) (cellCoordinates d) (fun _ => 0) w k := by
  have eq : (List.ofFn fun j : Fin m => w j).take k = List.ofFn (fun j : Fin k => w j) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro j h h'; simp
  simp only [pos, tickPos, tickState, position, add_zero, eq]
  rfl

theorem wordPolygon_stream (T : Table (Cell d) I L) (i : I) (H : ℝ) (n : ℕ)
    (w : ℕ → Rows I L) : wordPolygon T i H n (fun j : Fin ⌈(n:ℝ)*H⌉₊ => w j) =
    polygon H (ORRW.ClippedJumpClock.scale n) n (tickPos T i (fun j ω => ω j) (cellCoordinates d) (fun _ => 0) w) := by
  ext t l
  let s := (n:ℝ)*(t:ℝ)
  let m := ⌈(n:ℝ)*H⌉₊
  have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) t.2.1
  have hsm : s ≤ (m:ℝ) := (mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)).trans (Nat.le_ceil _)
  have hk : ⌊s⌋₊ ≤ m := by exact_mod_cast (Nat.floor_le hs).trans hsm
  unfold wordPolygon polygon
  dsimp only [ContinuousMap.coe_mk]
  rw [interp_eval _ _ hs (grid_covers n t), interp_eval _ _ hs (grid_covers n t),prefix_pos T i w hk]
  by_cases hnext : ⌊s⌋₊+1 ≤ m
  · rw [prefix_pos T i w hnext]
  · have hkm : ⌊s⌋₊ = m := by omega
    have eq : s = (⌊s⌋₊:ℝ) := le_antisymm (hkm ▸ hsm) (Nat.floor_le hs)
    rw [sub_eq_zero.mpr eq,zero_smul,zero_smul]

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

noncomputable def proposalPolygonLaw (T : Table (Cell d) I L) (i : I)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (H : ℝ) (n : ℕ) :
    ProbabilityMeasure C(Interval H, Fin d → ℝ) :=
  lawOf (Measure.infinitePi (fun _ : ℕ => ν)) (measurable_polygon
    (measurable_tickPos T i (fun j ω => ω j) (cellCoordinates d) (fun _ => 0) (fun j => measurable_pi_apply j)) H n)

theorem wordPolygon_law (T : Table (Cell d) I L) (i : I) (ν : Measure (Rows I L))
    [IsProbabilityMeasure ν] (H : ℝ) (n : ℕ) :
    (words ν ⌈(n:ℝ)*H⌉₊).map (wordPolygon T i H n) = (proposalPolygonLaw T i ν H n : Measure _) := by
  let m := ⌈(n:ℝ)*H⌉₊
  let read := fun (w : ℕ → Rows I L) (j : Fin m) => w j
  have hm : Measurable read := measurable_pi_iff.2 fun j => measurable_pi_apply j.val
  change (words ν m).map _ = (Measure.infinitePi _).map _
  rw [show words ν m = (Measure.infinitePi (fun _ : ℕ => ν)).map read from
    (coordinate_law ν m).symm, Measure.map_map (measurable_of_finite _) hm]
  congr 1
  funext w
  exact wordPolygon_stream T i H n w
end ORRW.Theorem11.Coupling
