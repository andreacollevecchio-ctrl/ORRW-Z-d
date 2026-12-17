import HalfLineWeakConvergence
import JumpClockTimeChange

/-! Globally continuous interpolation of an arbitrary infinite sequence. -/
open Filter Set Topology
open ORRW.JumpClockTimeChange

namespace ORRW.HalfLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear interpolation with mesh 1/n, using any infinite sequence of values. -/
noncomputable def polygon (c : ℝ) (n : ℕ) (X : ℕ → E) : Path E := by
  let f := fun t : Time =>
    let s := (n : ℝ) * t.1
    let k := ⌊s⌋₊
    let u := s - k
    c • ((1-u) • X k + u • X (k+1))
  refine ⟨f, ?_⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  let H : ℝ := t₀.1 + 1
  let N : ℕ := ⌊(n : ℝ) * H⌋₊ + 2
  have hH : t₀.1 < H := by dsimp [H]; linarith
  have hc : ContinuousAt (fun t : Time =>
      c • interp N X ((n : ℝ) * t.1)) t₀ :=
    (continuous_const.smul ((continuous_interp _ _).comp
      (continuous_const.mul continuous_subtype_val))).continuousAt
  refine hc.congr ?_
  have ht : ∀ᶠ t : Time in 𝓝 t₀, t.1 < H :=
    continuous_subtype_val.continuousAt (Iio_mem_nhds hH)
  filter_upwards [ht] with t hlt
  have hfloor : ⌊(n : ℝ) * t.1⌋₊ ≤ ⌊(n : ℝ) * H⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg n))
  have hg : ⌊(n : ℝ) * t.1⌋₊ + 1 < N := Nat.lt_succ_of_le (Nat.succ_le_succ hfloor)
  change c • interp N X ((n : ℝ) * t.1) = f t
  rw [interp_eval _ _ (mul_nonneg (Nat.cast_nonneg _) t.2) hg]

theorem polygon_apply (c : ℝ) (n : ℕ) (X : ℕ → E) (t : Time) :
    let s := (n : ℝ) * t.1
    let k := ⌊s⌋₊
    let u := s - k
    polygon c n X t = c • ((1-u) • X k + u • X (k+1)) := rfl

theorem polygon_mesh (c : ℝ) (n : ℕ) (hn : 1 ≤ n) (X : ℕ → E) (k : ℕ) :
    polygon c n X ⟨(k : ℝ) / n, by change 0 ≤ (k : ℝ) / n; positivity⟩ =
      c • X k := by
  rw [polygon_apply]
  dsimp only
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have hs : (n : ℝ) * ((k : ℝ) / n) = k := by field_simp
  rw [hs, Nat.floor_natCast, sub_self, sub_zero, one_smul, zero_smul, add_zero]

/-- The global interpolation equals the finite hat-function construction
on every compact interval, including its right endpoint. -/
theorem restrict_polygon_apply (c : ℝ) (n : ℕ) (X : ℕ → E) (H : ℝ)
    (t : CompactTime H) :
    restrict H (polygon c n X) t =
      c • interp (⌊(n : ℝ) * H⌋₊ + 2) X ((n : ℝ) * t.1) := by
  have hfloor := Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n))
  have hg : ⌊(n : ℝ) * t.1⌋₊ + 1 < ⌊(n : ℝ) * H⌋₊ + 2 := by omega
  change polygon c n X (incl H t) = _
  rw [polygon_apply, interp_eval _ _ (mul_nonneg (Nat.cast_nonneg _) t.2.1) hg]
  rfl

end ORRW.HalfLine
