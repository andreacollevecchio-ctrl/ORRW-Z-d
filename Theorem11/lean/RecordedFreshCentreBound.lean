import ControllerWindowPredicates
import FreshRetryWindows
import PositiveCovariance
import RecordedLocalRetry

/-!
# Fresh-window bounds from estimates on the chronological proposal record

Reachable lattice cells admit a polynomial cover. Closed-ball ordinary tests on the full
fresh trajectory are compared with open-ball controller window predicates on that same
trajectory, with slack in the relaxation constant and the failure exponent.
The probability bound for controller predicates on this full record is an explicit input.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
open ORRW.ControllerWindowPredicates ORRW.ChildRestriction
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

/-! ## 1. The periodic lattice and the reachable centres -/

/-- The periodic lattice: every displacement of the table is a point of `ℤ^d ⊂ ℝ^d`. -/
def LatticeTable (T : Table (Cell d) I L) : Prop :=
  ∀ i l x t, T i l = some (x, t) → ∃ w : Fin d → ℤ, x = latticePoint w

theorem latticePoint_add (x y : Fin d → ℤ) :
    latticePoint (x + y) = latticePoint x + latticePoint y := by
  ext j
  simp [latticePoint]

theorem latticePoint_sub (x y : Fin d → ℤ) :
    latticePoint (x - y) = latticePoint x - latticePoint y := by
  ext j
  simp [latticePoint]

/-- Distinct lattice points are at distance at least `1`. -/
theorem one_le_norm_latticePoint {z : Fin d → ℤ} (hz : z ≠ 0) : 1 ≤ ‖latticePoint z‖ := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz (funext h)
  have h1 : (1:ℝ) ≤ |(z j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have h2 : (1:ℝ) ≤ ((z j : ℝ))^2 := by
    calc (1:ℝ) = 1^2 := by norm_num
      _ ≤ |(z j : ℝ)|^2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = ((z j : ℝ))^2 := sq_abs _
  have h3 : ((z j : ℝ))^2 ≤ ∑ k, ‖latticePoint z k‖^2 := by
    have e : ‖latticePoint z j‖^2 = ((z j : ℝ))^2 := by simp [latticePoint, sq_abs]
    rw [← e]
    exact Finset.single_le_sum (f := fun k => ‖latticePoint z k‖^2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
  rw [EuclideanSpace.norm_eq]
  calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (∑ k, ‖latticePoint z k‖^2) := Real.sqrt_le_sqrt (h2.trans h3)

theorem tick_mem_lattice {T : Table (Cell d) I L} (hT : LatticeTable T) (r : Rows I L)
    (z : Cell d × I × Marks (Cell d) I) (hz : ∃ w : Fin d → ℤ, z.1 = latticePoint w) :
    ∃ w : Fin d → ℤ, (tick T r z).1 = latticePoint w := by
  obtain ⟨x, i, m⟩ := z
  obtain ⟨w, hw⟩ := hz
  have hw' : x = latticePoint w := hw
  unfold tick localTick
  cases e : T i (r i).1 with
  | none => exact ⟨w, by simp [e, hw']⟩
  | some v =>
    obtain ⟨g, j⟩ := v
    obtain ⟨wg, hg⟩ := hT i (r i).1 g j e
    simp only [e]
    split_ifs
    · exact ⟨w + wg, by simp [hw', hg, latticePoint_add]⟩
    · exact ⟨w, by simp [hw']⟩

theorem run_mem_lattice {T : Table (Cell d) I L} (hT : LatticeTable T) (rows : List (Rows I L)) :
    ∀ z : Cell d × I × Marks (Cell d) I, (∃ w : Fin d → ℤ, z.1 = latticePoint w) →
      ∃ w : Fin d → ℤ, (run T z rows).1 = latticePoint w := by
  induction rows with
  | nil =>
    intro z hz
    simpa [run] using hz
  | cons r rs ih =>
    intro z hz
    have h1 : run T z (r :: rs) = run T (tick T r z) rs := rfl
    rw [h1]
    exact ih _ (tick_mem_lattice hT r z hz)

theorem pos_mem_lattice {T : Table (Cell d) I L} (hT : LatticeTable T) (j : I)
    (w : List (Rows I L)) (t : ℕ) : ∃ x : Fin d → ℤ, pos T j w t = latticePoint x :=
  run_mem_lattice hT (w.take t) (0, j, ∅) ⟨0, by simp⟩

/-- The positions of the fresh walk through tick `m`, over every proposal word. -/
noncomputable def reachableCentres [Fintype I] [Fintype L] (T : Table (Cell d) I L) (j : I)
    (m : ℕ) : Finset (Cell d) :=
  (Finset.univ : Finset ((Fin m → Rows I L) × Fin (m+1))).image
    (fun q => pos T j (List.ofFn q.1) q.2.val)

theorem pos_mem_reachable [Fintype I] [Fintype L] (T : Table (Cell d) I L) (j : I) (m : ℕ)
    (v : Fin m → Rows I L) {t : ℕ} (ht : t ≤ m) :
    pos T j (List.ofFn v) t ∈ reachableCentres T j m :=
  Finset.mem_image.mpr ⟨(v, ⟨t, by omega⟩), Finset.mem_univ _, rfl⟩

/-- **Reachable centres.**  At most `(1+2J)^d (m+1)^d`, uniformly in the type, the word and `b`. -/
theorem reachableCentres_card [Fintype I] [Fintype L] {T : Table (Cell d) I L}
    (hT : LatticeTable T) (J : ℝ) (J0 : 0 ≤ J)
    (step : ∀ (r : Rows I L) (z : Cell d × I × Marks (Cell d) I), ‖(tick T r z).1 - z.1‖ ≤ J)
    (j : I) (m : ℕ) :
    ((reachableCentres T j m).card : ℝ) ≤ (1 + 2 * J) ^ d * ((m : ℝ) + 1) ^ d := by
  have hsep : ∀ y ∈ reachableCentres T j m, ∀ z ∈ reachableCentres T j m, y ≠ z → 1 ≤ dist y z := by
    intro y hy z hz hne
    obtain ⟨⟨v, t⟩, -, hy'⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨v', t'⟩, -, hz'⟩ := Finset.mem_image.mp hz
    have hy2 : y = pos T j (List.ofFn v) t.val := hy'.symm
    have hz2 : z = pos T j (List.ofFn v') t'.val := hz'.symm
    obtain ⟨wy, hwy⟩ := pos_mem_lattice hT j (List.ofFn v) t.val
    obtain ⟨wz, hwz⟩ := pos_mem_lattice hT j (List.ofFn v') t'.val
    have hy3 : y = latticePoint wy := hy2.trans hwy
    have hz3 : z = latticePoint wz := hz2.trans hwz
    rw [hy3, hz3, dist_eq_norm, ← latticePoint_sub]
    apply one_le_norm_latticePoint
    intro h0
    exact hne (by rw [hy3, hz3, sub_eq_zero.mp h0])
  have hin : ∀ y ∈ reachableCentres T j m, dist y 0 ≤ J * m := by
    intro y hy
    obtain ⟨⟨v, t⟩, -, hy'⟩ := Finset.mem_image.mp hy
    have hy2 : y = pos T j (List.ofFn v) t.val := hy'.symm
    have hd := ORRW.ChildRestriction.run_dist T J
      (fun r z => by rw [dist_eq_norm]; exact step r z) ((List.ofFn v).take t.val)
      ((0 : Cell d), j, (∅ : Marks (Cell d) I))
    have len : ((List.ofFn v).take t.val).length ≤ m :=
      (List.length_take_le _ _).trans (by have := t.isLt; omega)
    have lenR : (((List.ofFn v).take t.val).length : ℝ) ≤ m := by exact_mod_cast len
    rw [hy2]
    calc dist (pos T j (List.ofFn v) t.val) 0
        = dist (run T ((0 : Cell d), j, (∅ : Marks (Cell d) I)) ((List.ofFn v).take t.val)).1
            ((0 : Cell d), j, (∅ : Marks (Cell d) I)).1 := rfl
      _ ≤ (((List.ofFn v).take t.val).length : ℝ) * J := hd
      _ ≤ (m : ℝ) * J := mul_le_mul_of_nonneg_right lenR J0
      _ = J * m := mul_comm _ _
  have h := centres_count (reachableCentres T j m) 0 J 1 m one_pos J0 hsep hin
  rwa [div_one] at h

/-! ## 2. Finite open cover of the closed unit ball -/

theorem exists_open_cover (d : ℕ) :
    ∃ N : Finset (Cell d), ∀ y : Cell d, ‖y‖ ≤ 1 → ∃ c ∈ N, ‖y - c‖ < 1 := by
  have hc : IsCompact (Metric.closedBall (0 : Cell d) 1) := isCompact_closedBall 0 1
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun c : Cell d => Metric.ball c 1)
    (fun c => Metric.isOpen_ball) (by
      intro y _
      exact Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self one_pos⟩)
  refine ⟨t, fun y hy => ?_⟩
  have hy' : y ∈ Metric.closedBall (0 : Cell d) 1 := by simpa using hy
  obtain ⟨c, hct, hcy⟩ := Set.mem_iUnion₂.mp (ht hy')
  exact ⟨c, hct, by rwa [Metric.mem_ball, dist_eq_norm] at hcy⟩

/-! ## 3. The record of the fresh walk and the trace -/

/-- The record of the fresh walk: the states of ticks `0, …, m`, one per tick (holds included). -/
noncomputable def freshRecord (T : Table (Cell d) I L) (i : I) (m : ℕ) (v : Fin m → Row) :
    List (St (Cell d) I) :=
  (List.range (m+1)).map (fun t => run T (0, i, ∅) ((List.ofFn v).take t))

theorem freshRecord_length (T : Table (Cell d) I L) (i : I) (m : ℕ) (v : Fin m → Row) :
    (freshRecord T i m v).length = m + 1 := by
  simp [freshRecord]

theorem freshRecord_take (T : Table (Cell d) I L) (i : I) (m : ℕ) (v : Fin m → Row) {k : ℕ}
    (hk : k ≤ m + 1) :
    (freshRecord T i m v).take k =
      (List.range k).map (fun t => run T (0, i, ∅) ((List.ofFn v).take t)) := by
  unfold freshRecord
  first
    | rw [List.map_take, List.take_range, min_eq_left hk]
    | (apply List.ext_getElem
       · simp [min_eq_left hk]
       · intro n h1 h2
         simp)

theorem freshRecord_getElem? (T : Table (Cell d) I L) (i : I) (m : ℕ) (v : Fin m → Row) {j : ℕ}
    (hj : j ≤ m) :
    (freshRecord T i m v)[j]? = some (run T (0, i, ∅) ((List.ofFn v).take j)) := by
  have hlt : j < m + 1 := by omega
  simp [freshRecord, List.getElem?_range, hlt]

theorem cellsThrough_fresh (T : Table (Cell d) I L) (i : I) (m : ℕ) (v : Fin m → Row) {j : ℕ}
    (hj : j ≤ m) :
    cellsThrough (freshRecord T i m v) j = traceSet (pos T i (List.ofFn v)) j := by
  unfold cellsThrough
  rw [freshRecord_take T i m v (Nat.succ_le_succ hj)]
  ext y
  simp [traceSet, pos, List.mem_range]

/-! ## 4. Open versus closed local ball: the shift of `K` -/

/-- Adding the cells at distance exactly `r`: closed-ball potential versus open-ball potential. -/
theorem potentialAt_closed_le {E : Type*} [NormedAddCommGroup E] (A : Finset E) (x : E) {r : ℝ}
    (hr : 0 < r) :
    potentialAt (A.filter (fun y => ‖y - x‖ ≤ r)) x ≤
      potentialAt (A.filter (fun y => ‖y - x‖ < r)) x + (A.card : ℝ) / r ^ 2 := by
  have sub : A.filter (fun y => ‖y - x‖ ≤ r) ⊆
      A.filter (fun y => ‖y - x‖ < r) ∪ A.filter (fun y => ‖y - x‖ = r) := by
    intro y hy
    obtain ⟨hyA, hyr⟩ := Finset.mem_filter.mp hy
    rcases lt_or_eq_of_le hyr with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyA, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyA, h⟩)
  have disj : Disjoint (A.filter (fun y => ‖y - x‖ < r)) (A.filter (fun y => ‖y - x‖ = r)) := by
    rw [Finset.disjoint_filter]
    intro y _ h1 h2
    exact absurd h2 (ne_of_lt h1)
  unfold potentialAt
  have step1 : ∑ y ∈ A.filter (fun y => ‖y - x‖ ≤ r), ((1 + ‖y - x‖)⁻¹) ^ 2 ≤
      ∑ y ∈ A.filter (fun y => ‖y - x‖ < r) ∪ A.filter (fun y => ‖y - x‖ = r),
        ((1 + ‖y - x‖)⁻¹) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  rw [Finset.sum_union disj] at step1
  have step2 : ∑ y ∈ A.filter (fun y => ‖y - x‖ = r), ((1 + ‖y - x‖)⁻¹) ^ 2 ≤ (A.card : ℝ) / r ^ 2 := by
    have h1 : ∀ y ∈ A.filter (fun y => ‖y - x‖ = r), ((1 + ‖y - x‖)⁻¹) ^ 2 ≤ 1 / r ^ 2 := by
      intro y hy
      have hy' : ‖y - x‖ = r := (Finset.mem_filter.mp hy).2
      have h2 : r ≤ 1 + ‖y - x‖ := by linarith
      have h3 : (1 + ‖y - x‖)⁻¹ ≤ r⁻¹ := inv_anti₀ hr h2
      calc ((1 + ‖y - x‖)⁻¹) ^ 2 ≤ (r⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        _ = 1 / r ^ 2 := by rw [inv_pow, one_div]
    calc _ ≤ (A.filter (fun y => ‖y - x‖ = r)).card • (1 / r ^ 2) :=
          Finset.sum_le_card_nsmul _ _ _ h1
      _ ≤ A.card • (1 / r ^ 2) :=
          nsmul_le_nsmul_left (by positivity) (Finset.card_filter_le _ _)
      _ = (A.card : ℝ) / r ^ 2 := by rw [nsmul_eq_mul]; ring
  linarith

/-- A tick relaxed for the controller (open local ball, constant `K_c`) is relaxed for the fresh
test (closed local ball, constant `K ≥ K_c + 1`), at the scale `b`, once `(m+1)/(b/100)^2 ≤ log b`. -/
theorem relaxedAt_of_relaxed (T : Table (Cell d) I L) (i : I) (m : ℕ) (v : Fin m → Row)
    (C : Conc (Cell d)) (b : ℕ) (K : ℝ) (hρ : C.rho = 1/100) (hR : C.S.R = (b:ℝ)) (hb : 1 ≤ b)
    (hK : C.K + 1 ≤ K)
    (shift : ((m:ℝ) + 1) / (((1/100:ℝ)) * (b:ℝ)) ^ 2 ≤ Real.log b)
    {j : ℕ} (hj : j ≤ m) (hrel : Relaxed C (freshRecord T i m v) j) :
    RelaxedAt (pos T i (List.ofFn v)) K b j := by
  obtain ⟨z, hz, hpot⟩ := hrel
  have hz' : z = run T (0, i, ∅) ((List.ofFn v).take j) := by
    rw [freshRecord_getElem? T i m v hj] at hz
    exact (Option.some.inj hz).symm
  have zY : z.1 = pos T i (List.ofFn v) j := by rw [hz']; rfl
  rw [cellsThrough_fresh T i m v hj, zY, hρ, hR] at hpot
  have hbR : (0:ℝ) < b := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have hr : (0:ℝ) < (1/100:ℝ) * b := by positivity
  have e : (traceSet (pos T i (List.ofFn v)) j).filter
        (fun y => y ∈ Metric.ball (pos T i (List.ofFn v) j) ((1/100:ℝ) * b)) =
      (traceSet (pos T i (List.ofFn v)) j).filter
        (fun y => ‖y - pos T i (List.ofFn v) j‖ < (1/100:ℝ) * b) :=
    Finset.filter_congr (fun y _ => by rw [Metric.mem_ball, dist_eq_norm])
  rw [e] at hpot
  have pe : pot ((traceSet (pos T i (List.ofFn v)) j).filter
        (fun y => ‖y - pos T i (List.ofFn v) j‖ < (1/100:ℝ) * b)) (pos T i (List.ofFn v) j) =
      potentialAt ((traceSet (pos T i (List.ofFn v)) j).filter
        (fun y => ‖y - pos T i (List.ofFn v) j‖ < (1/100:ℝ) * b)) (pos T i (List.ofFn v) j) := by
    unfold pot potentialAt
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [dist_eq_norm, inv_pow]
  rw [pe] at hpot
  have far := potentialAt_closed_le (traceSet (pos T i (List.ofFn v)) j)
    (pos T i (List.ofFn v) j) hr
  have card : ((traceSet (pos T i (List.ofFn v)) j).card : ℝ) ≤ (m:ℝ) + 1 := by
    have h1 := traceSet_card_le (pos T i (List.ofFn v)) j
    have h2 : ((traceSet (pos T i (List.ofFn v)) j).card : ℝ) ≤ (j:ℝ) + 1 := by exact_mod_cast h1
    have h3 : (j:ℝ) ≤ m := by exact_mod_cast hj
    linarith
  have far2 : ((traceSet (pos T i (List.ofFn v)) j).card : ℝ) / ((1/100:ℝ) * b) ^ 2 ≤
      ((m:ℝ) + 1) / ((1/100:ℝ) * b) ^ 2 := by gcongr
  have hlog0 : 0 ≤ Real.log (b:ℝ) := Real.log_nonneg (by exact_mod_cast hb)
  have h4 : (C.K + 1) * Real.log (b:ℝ) ≤ K * Real.log (b:ℝ) :=
    mul_le_mul_of_nonneg_right hK hlog0
  unfold RelaxedAt
  linarith

/-! ## 5. From a failing fresh window to a controller failure -/

theorem fresh_window_failsAt {T : Table (Cell d) I L} (i : I) (K : ℝ) (m : ℕ) (v : Fin m → Row)
    (C : Conc (Cell d)) (hR : C.S.R = (freshB m : ℝ)) (hh : C.S.h = freshh (freshB m))
    (hρ : C.rho = 1/100) (hK : C.K + 1 ≤ K) (hp : (3/4:ℝ) ≤ C.S.p)
    (hb : 1 ≤ freshB m)
    (shift : ((m:ℝ) + 1) / (((1/100:ℝ)) * (freshB m:ℝ)) ^ 2 ≤ Real.log (freshB m))
    {s : ℕ}
    (hsend : s + freshh (freshB m) ≤ m + 1)
    (hsrc : (rc (RelaxedAt (pos T i (List.ofFn v)) K (freshB m)) s (freshh (freshB m)) : ℝ) <
      3/4 * (freshh (freshB m) : ℝ)) :
    FailsAt C (freshRecord T i m v) C.S.p s C.S.h := by
  unfold FailsAt
  rw [hh]
  have hsum : ∑ i' ∈ Finset.Ico s (s + freshh (freshB m)),
      (if Relaxed C (freshRecord T i m v) i' then (1:ℝ) else 0) ≤
      (rc (RelaxedAt (pos T i (List.ofFn v)) K (freshB m)) s (freshh (freshB m)) : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have cast : (rc (RelaxedAt (pos T i (List.ofFn v)) K (freshB m)) s
          (freshh (freshB m)) : ℝ) =
        ∑ k ∈ Finset.range (freshh (freshB m)),
          (if RelaxedAt (pos T i (List.ofFn v)) K (freshB m) (s + k) then (1:ℝ) else 0) := by
      simp [rc]
    rw [cast]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk' : k < freshh (freshB m) := Finset.mem_range.mp hk
    by_cases hr : Relaxed C (freshRecord T i m v) (s + k)
    · rw [if_pos hr, if_pos (relaxedAt_of_relaxed T i m v C (freshB m) K hρ hR hb hK shift
        (by omega) hr)]
    · rw [if_neg hr]
      split_ifs <;> norm_num
  have hfinal : (3/4:ℝ) * (freshh (freshB m) : ℝ) ≤ C.S.p * (freshh (freshB m) : ℝ) :=
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
  linarith

theorem ctrl_fail_of_fresh {T : Table (Cell d) I L} (i : I) (K : ℝ) (m : ℕ) (v : Fin m → Row)
    (C : Conc (Cell d)) (hR : C.S.R = (freshB m : ℝ)) (hh : C.S.h = freshh (freshB m))
    (hρ : C.rho = 1/100) (hK : C.K + 1 ≤ K) (hp : (3/4:ℝ) ≤ C.S.p) (hcap : m + 1 < C.M)
    (hb : 1 ≤ freshB m)
    (shift : ((m:ℝ) + 1) / (((1/100:ℝ)) * (freshB m:ℝ)) ^ 2 ≤ Real.log (freshB m))
    {s : ℕ} (hsball : ‖pos T i (List.ofFn v) s - C.S.u‖ < (freshB m : ℝ))
    (hsend : s + freshh (freshB m) ≤ m + 1)
    (hsrc : (rc (RelaxedAt (pos T i (List.ofFn v)) K (freshB m)) s (freshh (freshB m)) : ℝ) <
      3/4 * (freshh (freshB m) : ℝ)) :
    BeforeCapFail (flConc C) (cpConc C) (freshRecord T i m v) := by
  have hlen := freshRecord_length T i m v
  have hpos : 0 < freshh (freshB m) := by
    apply Nat.pos_of_ne_zero
    intro h00
    simp [h00, rc] at hsrc
  have hsm : s ≤ m := by omega
  have hord : ordFail C ((freshRecord T i m v).take (s + freshh (freshB m))) := by
    unfold ordFail
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [List.length_take, hlen, hh]
      omega
    · refine (startIn_take C _ (by omega)).2 ?_
      unfold StartIn
      refine ⟨run T (0, i, ∅) ((List.ofFn v).take s), freshRecord_getElem? T i m v hsm, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, hR]
      exact hsball
    · refine (failsAt_take C _ C.S.p (show s + C.S.h ≤ s + freshh (freshB m) by omega)).2 ?_
      exact fresh_window_failsAt i K m v C hR hh hρ hK hp hb shift hsend hsrc
  unfold BeforeCapFail
  refine ⟨s + freshh (freshB m), by omega, Or.inl hord, ?_⟩
  intro k' hk' hle
  unfold cpConc at hle
  have hlen' : ((freshRecord T i m v).take k').length ≤ k' := List.length_take_le _ _
  have hvis := hle.trans (List.length_filter_le _ _)
  omega

theorem freshCentreBad_subset {T : Table (Cell d) I L} (i : I) (K : ℝ) (m : ℕ) (u : Cell d)
    (N : Finset (Cell d)) (hN : ∀ y : Cell d, ‖y‖ ≤ 1 → ∃ c ∈ N, ‖y - c‖ < 1)
    (Cf : Cell d → Conc (Cell d))
    (hu : ∀ c, (Cf c).S.u = c) (hR : ∀ c, (Cf c).S.R = (freshB m : ℝ))
    (hh : ∀ c, (Cf c).S.h = freshh (freshB m)) (hρ : ∀ c, (Cf c).rho = 1/100)
    (hK : ∀ c, (Cf c).K + 1 ≤ K) (hp : ∀ c, (3/4:ℝ) ≤ (Cf c).S.p)
    (hcap : ∀ c, m + 1 < (Cf c).M) (hb : 1 ≤ freshB m)
    (shift : ((m:ℝ) + 1) / (((1/100:ℝ)) * (freshB m:ℝ)) ^ 2 ≤ Real.log (freshB m)) :
    freshCentreBad T i K m u ⊆ ⋃ c ∈ N,
      {v : Fin m → Row | BeforeCapFail (flConc (Cf (u + (freshB m : ℝ) • c)))
        (cpConc (Cf (u + (freshB m : ℝ) • c))) (freshRecord T i m v)} := by
  intro v hv
  simp only [freshCentreBad, OrdinaryTest, Set.mem_setOf_eq] at hv
  push_neg at hv
  obtain ⟨s, hsball, hsend, hsrc⟩ := hv
  have hbpos : (0:ℝ) < (freshB m : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  let y : Cell d := (freshB m : ℝ)⁻¹ • (pos T i (List.ofFn v) s - u)
  have hy : ‖y‖ ≤ 1 := by
    have e : ‖y‖ = (freshB m : ℝ)⁻¹ * ‖pos T i (List.ofFn v) s - u‖ := by
      simp only [y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le)]
    rw [e]
    calc (freshB m : ℝ)⁻¹ * ‖pos T i (List.ofFn v) s - u‖
        ≤ (freshB m : ℝ)⁻¹ * (freshB m : ℝ) :=
          mul_le_mul_of_nonneg_left hsball (inv_nonneg.mpr hbpos.le)
      _ = 1 := inv_mul_cancel₀ hbpos.ne'
  obtain ⟨c, hcN, hc⟩ := hN y hy
  have hy' : (freshB m : ℝ) • y = pos T i (List.ofFn v) s - u := smul_inv_smul₀ hbpos.ne' _
  have e : pos T i (List.ofFn v) s - (u + (freshB m : ℝ) • c) = (freshB m : ℝ) • (y - c) := by
    rw [smul_sub, hy']
    abel
  have hdist : ‖pos T i (List.ofFn v) s - (u + (freshB m : ℝ) • c)‖ < (freshB m : ℝ) := by
    rw [e, norm_smul, Real.norm_of_nonneg hbpos.le]
    calc (freshB m : ℝ) * ‖y - c‖ < (freshB m : ℝ) * 1 := mul_lt_mul_of_pos_left hc hbpos
      _ = (freshB m : ℝ) := mul_one _
  refine Set.mem_iUnion₂.mpr ⟨c, hcN, ?_⟩
  have hu' := hu (u + (freshB m : ℝ) • c)
  exact ctrl_fail_of_fresh i K m v (Cf (u + (freshB m : ℝ) • c)) (hR _) (hh _) (hρ _) (hK _)
    (hp _) (hcap _) hb shift (by rw [hu']; exact hdist) hsend hsrc

/-! ## 6. The probability bound -/

theorem card_mul_rpow_le (n : ℕ) (b Pc P : ℝ) (hb : 1 ≤ b) (hn : (n : ℝ) ≤ b)
    (hP : P + 1 ≤ Pc) : (n : ℝ) * b ^ (-Pc) ≤ b ^ (-P) := by
  have hb0 : 0 < b := by linarith
  have e : b ^ ((1:ℝ) + -Pc) = b * b ^ (-Pc) := by rw [Real.rpow_add hb0, Real.rpow_one]
  calc (n : ℝ) * b ^ (-Pc) ≤ b * b ^ (-Pc) :=
        mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hb0.le _)
    _ = b ^ ((1:ℝ) + -Pc) := e.symm
    _ ≤ b ^ (-P) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)

/-- The size conditions on `m`, all true for `m` large, uniformly in the graph, the start and the word. -/
def FreshLarge (Cv : ℝ) (ncover : ℕ) (m : ℕ) : Prop :=
  m + 1 < visitCap Cv (freshB m) ∧ ncover ≤ freshB m ∧ 1 ≤ freshB m ∧
    ((m:ℝ) + 1) / (((1/100:ℝ)) * (freshB m:ℝ)) ^ 2 ≤ Real.log (freshB m)

theorem fresh_centre_bad_bound [MeasurableSpace L] {T : Table (Cell d) I L}
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (i : I) (K Pc P Cv : ℝ) (m : ℕ) (u : Cell d)
    (N : Finset (Cell d)) (hN : ∀ y : Cell d, ‖y‖ ≤ 1 → ∃ c ∈ N, ‖y - c‖ < 1)
    (large : FreshLarge Cv N.card m)
    (Cf : Cell d → Conc (Cell d))
    (hu : ∀ c, (Cf c).S.u = c) (hR : ∀ c, (Cf c).S.R = (freshB m : ℝ))
    (hh : ∀ c, (Cf c).S.h = freshh (freshB m)) (hρ : ∀ c, (Cf c).rho = 1/100)
    (hK : ∀ c, (Cf c).K + 1 ≤ K) (hp : ∀ c, (3/4:ℝ) ≤ (Cf c).S.p)
    (hM : ∀ c, (Cf c).M = visitCap Cv (freshB m))
    (ctrl : ∀ c : Cell d, (iid ν m).real {v | BeforeCapFail (flConc (Cf c)) (cpConc (Cf c))
      (freshRecord T i m v)} ≤ (freshB m : ℝ) ^ (-Pc))
    (hP : P + 1 ≤ Pc) :
    (iid ν m).real (freshCentreBad T i K m u) ≤ (freshB m : ℝ) ^ (-P) := by
  obtain ⟨hcap, hcard, hb, shift⟩ := large
  have sub := freshCentreBad_subset (T := T) i K m u N hN Cf hu hR hh hρ hK hp
    (fun c => by rw [hM c]; exact hcap) hb shift
  have union := fresh_window_failure (iid ν m) N
    (fun c => {v : Fin m → Rows I L | BeforeCapFail (flConc (Cf (u + (freshB m : ℝ) • c)))
      (cpConc (Cf (u + (freshB m : ℝ) • c))) (freshRecord T i m v)})
    ((freshB m : ℝ) ^ (-Pc)) (fun c _ => ctrl _)
  have hbR : (1:ℝ) ≤ (freshB m : ℝ) := by exact_mod_cast hb
  have hcardR : (N.card : ℝ) ≤ (freshB m : ℝ) := by exact_mod_cast hcard
  exact (measureReal_mono sub).trans (union.trans (card_mul_rpow_le N.card _ Pc P hbR hcardR hP))

/-! ## 7. The premise, verbatim, and its caller -/

theorem fresh_premise [Fintype I] [Fintype L] [MeasurableSpace L] {T : Table (Cell d) I L}
    (hT : LatticeTable T) (J : ℝ) (J0 : 0 ≤ J)
    (step : ∀ (r : Rows I L) (z : Cell d × I × Marks (Cell d) I), ‖(tick T r z).1 - z.1‖ ≤ J)
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (j : I) (K Pc P Cv : ℝ) (m : ℕ)
    (N : Finset (Cell d)) (hN : ∀ y : Cell d, ‖y‖ ≤ 1 → ∃ c ∈ N, ‖y - c‖ < 1)
    (large : FreshLarge Cv N.card m)
    (Cf : Cell d → Conc (Cell d))
    (hu : ∀ c, (Cf c).S.u = c) (hR : ∀ c, (Cf c).S.R = (freshB m : ℝ))
    (hh : ∀ c, (Cf c).S.h = freshh (freshB m)) (hρ : ∀ c, (Cf c).rho = 1/100)
    (hK : ∀ c, (Cf c).K + 1 ≤ K) (hp : ∀ c, (3/4:ℝ) ≤ (Cf c).S.p)
    (hM : ∀ c, (Cf c).M = visitCap Cv (freshB m))
    (ctrl : ∀ c : Cell d, (iid ν m).real {v | BeforeCapFail (flConc (Cf c)) (cpConc (Cf c))
      (freshRecord T j m v)} ≤ (freshB m : ℝ) ^ (-Pc))
    (hP : P + 1 ≤ Pc) :
    ∃ U : Finset (Cell d), (U.card : ℝ) ≤ (1 + 2 * J) ^ d * ((m : ℝ) + 1) ^ d ∧
      (∀ v : Fin m → Rows I L, ∀ t ≤ m, pos T j (List.ofFn v) t ∈ U) ∧
      (∀ u ∈ U, (iid ν m).real (freshCentreBad T j K m u) ≤ (freshB m : ℝ) ^ (-P)) :=
  ⟨reachableCentres T j m, reachableCentres_card hT J J0 step j m,
    fun v _ ht => pos_mem_reachable T j m v ht,
    fun u _ => fresh_centre_bad_bound ν j K Pc P Cv m u N hN large Cf hu hR hh hρ hK hp hM ctrl hP⟩

/-- **The retry inputs with the fresh-centre premise discharged.**  Same hypotheses as
`recorded_inputs_of_previous_green` except that its existential premise is replaced by the lattice
hypothesis, the controller estimate `ctrl` at scale `freshB (b^2)` and its parameter relations.  The
cover constant is `(1+2J)^d`, uniform in `b`, the start type and the word. -/
theorem recorded_inputs_of_controller {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i)) (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (h : ℕ) (height : ∀ i, G.parent^[h] i = G.root)
    (J : ℝ) (J0 : 0 ≤ J) (step : ∀ row s, ‖(tick T row s).1 - s.1‖ ≤ J)
    (hlat : LatticeTable T)
    (i : I) (x : Cell d) (b cap : ℕ) (B K C α P Pc Cv : ℝ) (C0 : 0 ≤ C)
    (p : List Row) (Gr : GreenBound T a ha C (b^2 - 1)) (big : 1 ≤ Real.log (b^2 : ℕ))
    (small : 2*(1 - a.toReal)*C*(3*(1+J)^2)^h*(B+K+3) ≤ α)
    (N : Finset (Cell d)) (hN : ∀ y : Cell d, ‖y‖ ≤ 1 → ∃ c ∈ N, ‖y - c‖ < 1)
    (large : FreshLarge Cv N.card (b^2))
    (Cf : Cell d → Conc (Cell d))
    (hu : ∀ c, (Cf c).S.u = c) (hR : ∀ c, (Cf c).S.R = (freshB (b^2) : ℝ))
    (hh : ∀ c, (Cf c).S.h = freshh (freshB (b^2))) (hρ : ∀ c, (Cf c).rho = 1/100)
    (hK : ∀ c, (Cf c).K + 1 ≤ K) (hp : ∀ c, (3/4:ℝ) ≤ (Cf c).S.p)
    (hM : ∀ c, (Cf c).M = visitCap Cv (freshB (b^2)))
    (ctrl : ∀ c : Cell d, (iid (tickLaw I L a ha) (b^2)).real
      {v | BeforeCapFail (flConc (Cf c)) (cpConc (Cf c))
        (freshRecord T (recordedState T i p p.length).2.1 (b^2) v)} ≤ (freshB (b^2) : ℝ) ^ (-Pc))
    (hP : P + 1 ≤ Pc) :
    let ν := tickLaw I L a ha
    let c := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    RecordedLocalInputs T i ν x B K ((1 + 2 * J) ^ d) P c α h G.label cap b p := by
  intro _ _
  have key := fresh_premise hlat J J0 step (tickLaw I L a ha) (recordedState T i p p.length).2.1
    K Pc P Cv (b^2) N hN large Cf hu hR hh hρ hK hp hM ctrl hP
  exact recorded_inputs_of_previous_green G noLoop a ha weak holdHalf h height J J0 step i x b cap
    B K C α ((1 + 2 * J) ^ d) P C0 p Gr big small key

/-! ## 8. The size conditions hold for all large `m` -/

theorem eventually_freshB_ge (n : ℕ) : ∀ᶠ m : ℕ in atTop, n ≤ freshB m := by
  filter_upwards [eventually_ge_atTop 1600, eventually_ge_atTop ⌈(40 * (n : ℝ)) ^ 2⌉₊] with m hm1 hm2
  have hm2' : (40 * (n : ℝ)) ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm2)
  have hs : 40 * (n : ℝ) ≤ Real.sqrt m := by
    have h := Real.sqrt_le_sqrt hm2'
    rwa [Real.sqrt_sq (by positivity)] at h
  have hb := freshB_ge hm1
  have : (n : ℝ) ≤ (freshB m : ℝ) := by linarith
  exact_mod_cast this

theorem eventually_log_freshB_ge (A : ℝ) : ∀ᶠ m : ℕ in atTop, A ≤ Real.log (freshB m) := by
  filter_upwards [eventually_freshB_ge ⌈Real.exp A⌉₊] with m hm
  have h1 : Real.exp A ≤ (freshB m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos A) h1)).2 h1

theorem fresh_large_eventually (Cv : ℝ) (hCv : 0 < Cv) (ncover : ℕ) :
    ∀ᶠ m : ℕ in atTop, FreshLarge Cv ncover m := by
  filter_upwards [fresh_cap_exceeds Cv hCv, eventually_freshB_ge (max ncover 1),
    eventually_log_freshB_ge 32000000, eventually_ge_atTop 1600] with m h1 h2 h3 h4
  have hn : ncover ≤ freshB m := (le_max_left _ _).trans h2
  have hb : 1 ≤ freshB m := (le_max_right _ _).trans h2
  refine ⟨h1, hn, hb, ?_⟩
  · have hb2 := freshB_sq_ge h4
    have den : (m:ℝ) / 16000000 ≤ ((1/100:ℝ) * (freshB m : ℝ)) ^ 2 := by
      have e : ((1/100:ℝ) * (freshB m : ℝ)) ^ 2 = (1/10000) * (freshB m : ℝ) ^ 2 := by ring
      rw [e]
      linarith
    have m1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have denpos : 0 < ((1/100:ℝ) * (freshB m : ℝ)) ^ 2 :=
      lt_of_lt_of_le (div_pos (by linarith) (by norm_num)) den
    rw [div_le_iff₀ denpos]
    calc (m:ℝ) + 1 ≤ 2 * m := by linarith
      _ = 32000000 * ((m:ℝ) / 16000000) := by ring
      _ ≤ Real.log (freshB m) * ((1/100:ℝ) * (freshB m : ℝ)) ^ 2 :=
        mul_le_mul h3 den (by positivity) (by linarith)

#print axioms reachableCentres_card
#print axioms exists_open_cover
#print axioms potentialAt_closed_le
#print axioms relaxedAt_of_relaxed
#print axioms ctrl_fail_of_fresh
#print axioms freshCentreBad_subset
#print axioms fresh_centre_bad_bound
#print axioms fresh_premise
#print axioms recorded_inputs_of_controller
#print axioms fresh_large_eventually
end ORRW.Theorem11.Coupling
