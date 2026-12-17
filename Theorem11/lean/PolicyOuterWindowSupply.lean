import PolicyOuterEntranceClock
import ControllerTracePacking

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d)
local notation "Word" => Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L
local notation "Y" => policyPath T i R N c C P
noncomputable def absoluteCell (w : Word) (t : ℕ) := (policyAt P ((List.ofFn w).take t)).1.1

open private policy_cell_in_lattice from ControllerTracePacking

theorem absoluteCell_lattice (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e)
    (contains : ∀ x, (∃ v : Fin d → ℤ, e.symm x = latticePoint v) → x ∈ F.lattice)
    (w : Word) (j : ℕ) : absoluteCell P w j ∈ F.lattice :=
  contains _ (policy_cell_in_lattice T e lat i R N c C P _)

/-- Rounding of both scale windows is absorbed before using the retry window. -/
theorem widths_fit : ∀ᶠ m : ℕ in Filter.atTop, ∀ u v : ℕ,
    1 ≤ u → 1 ≤ v → (u:ℝ)^(1.5:ℝ) ≤ m → (v:ℝ)^(1.5:ℝ) ≤ m →
    15 * max (hScale u) (hScale v) ≤ freshH m := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.005)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_ge_atTop 30, Filter.eventually_ge_atTop 1] with m hm one
  change (30:ℝ) ≤ (m:ℝ)^(0.005:ℝ) at hm
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast one
  have mp : (0:ℝ) < m := by linarith
  have bound (b : ℕ) (hb : 1 ≤ b) (scale : (b:ℝ)^(1.5:ℝ) ≤ m) :
      15 * hScale b ≤ freshH m := by
    have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
    have bp : (0:ℝ) ≤ b := Nat.cast_nonneg _
    have size : (hScale b : ℝ) ≤ 2*(b:ℝ)^(0.04:ℝ) := ceil_rpow_le b1 (by norm_num)
    have raise := Real.rpow_le_rpow (Real.rpow_nonneg bp _) scale (by norm_num : (0:ℝ) ≤ 0.03)
    rw [← Real.rpow_mul bp] at raise
    have exponent := Real.rpow_le_rpow_of_exponent_le b1 (by norm_num : (0.04:ℝ) ≤ 1.5*0.03)
    have product := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg mp.le (0.03:ℝ))
    rw [← Real.rpow_add mp] at product
    have hceil : (m:ℝ)^(0.035:ℝ) ≤ freshH m := Nat.le_ceil _
    have sum : (0.03:ℝ)+0.005 = 0.035 := by norm_num
    rw [sum] at product
    exact_mod_cast (show (15:ℝ)*(hScale b:ℝ) ≤ (freshH m:ℝ) by linarith)
  intro u v hu hv su sv
  rcases le_total (hScale u) (hScale v) with le|le
  · rw [max_eq_right le]; exact bound v hv sv
  · rw [max_eq_left le]; exact bound u hu su

/-- Each certificate keeps its originating window, scale, and starting cell. -/
def certified (w : Word) (width : ℝ) (hOuter first last j : ℕ) : Prop :=
  ∃ b, first ≤ b ∧ b ≤ j ∧
    ((F.tracked c (absoluteCell P w b) ∧ b + (F.test F.sc.r (absoluteCell P w b)).S.h ≤ last ∧
      j < b + (F.test F.sc.r (absoluteCell P w b)).S.h ∧
      Relaxed (F.test F.sc.r (absoluteCell P w b)) (through P w (clock P F w)) j) ∨
    (F.band c width (absoluteCell P w b) ∧ b+hOuter ≤ last ∧ j < b+hOuter ∧
      Relaxed (F.test F.coarse c) (through P w (clock P F w)) j))

/-- In a live search interval, the walk may cross the fine-domain boundary repeatedly.
Each full tile uses the appropriate test at its own start. The input on locations is
exactly confinement before exit, lattice membership, and hole avoidance. -/
theorem certified_density (w : Word) (b H hOuter : ℕ) (width margin J : ℝ)
    (kind : (width = 4*F.δ ∧ hOuter = (F.test F.coarse c).S.h) ∨
      (width = 5*F.sc.ξ ∧ hOuter = (F.test F.coarse c).S.h'))
    (fit : 15*max (hScale F.sc.r) hOuter ≤ H)
    (hInner : 0 < hScale F.sc.r) (hOut : 0 < hOuter)
    (pr : (3/4:ℝ) ≤ relaxedFraction F.sc.r) (ps : (3/4:ℝ) ≤ relaxedFraction F.coarse)
    (rpos : 0 < (F.sc.r:ℝ)) (leftWidth : 2*F.sc.ξ ≤ width) (rightWidth : margin ≤ width)
    (Jpos : 0 ≤ J) (step : ∀ (row : Rows I L) z, dist (tick T row z).1 z.1 ≤ J)
    (childFit : (hScale F.sc.r : ℝ)*J + (F.sc.r:ℝ)/100 ≤ 4*F.sc.r)
    (parentFit : (F.sc.t+margin)*F.sc.R + J ≤ 4*(R:ℝ))
    (complete : b+H ≤ clock P F w)
    (region : ∀ t, b ≤ t → t < b+H →
      absoluteCell P w t ∈ F.lattice ∧ ‖Y w t‖ ≤ (F.sc.t+margin)*F.sc.R ∧
        Y w t ∈ outsideHoles F.centres (5*F.sc.r)) :
    (13:ℝ)/20 * H ≤ rc (certified P F w width hOuter b (b+H)) b H := by
  apply marked_local_density_of_tiles _ _ _ _ fit
  intro a ba fits
  have room : a < b+H := by have := Nat.le_max_left (hScale F.sc.r) hOuter; omega
  obtain ⟨lattice, upper, holes⟩ := region a ba room
  let x := absoluteCell P w a
  have loc : Y w a = x-c := rfl
  have liftCount (V : Conc (Cell d)) (h : ℕ) (frac : (3/4:ℝ) ≤ V.S.p)
      (pass : V.S.p * h ≤ rc (fun j => Relaxed V (through P w (clock P F w)) j) a h)
      (imp : ∀ j, a ≤ j → j < a+h → Relaxed V (through P w (clock P F w)) j →
        certified P F w width hOuter b (b+H) j) : 3*h ≤ 4*rc (certified P F w width hOuter b (b+H)) a h := by
    have mono := rc_mono_pred _ _ a h imp
    have realMono : (rc (Relaxed V (through P w (clock P F w))) a h:ℝ) ≤ (rc (certified P F w width hOuter b (b+H)) a h:ℝ) := by exact_mod_cast mono
    have ineq : (3:ℝ)*h ≤ 4*(rc (certified P F w width hOuter b (b+H)) a h:ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr frac) (Nat.cast_nonneg h)]
    exact_mod_cast ineq
  by_cases inner : ‖x-c‖ ≤ (F.sc.t-2*F.sc.ξ)*F.sc.R
  · let V := F.test F.sc.r x
    let h := hScale F.sc.r
    let n := a+h-1
    have hn : n+1 = a+h := by dsimp [n,h]; omega
    have an : a ≤ n := by dsimp [h] at *; omega
    have hle : h ≤ max (hScale F.sc.r) hOuter := Nat.le_max_left ..
    have nt : n < clock P F w := by omega
    have hx : F.tracked c x := ⟨lattice,inner⟩
    have far : ∀ u ∈ F.centres, (F.sc.r:ℝ)/10 < dist (x-c) u := by
      intro u hu
      have bound := holes u hu
      rw [loc] at bound
      linarith
    have start : StartIn V (through P w n) a :=
      ⟨_, through_get P w an, Metric.mem_ball_self rpos⟩
    have close : ∀ z ∈ (through P w n).drop a, dist z.1 x ≤ (h:ℝ)*J := by
      intro z hz
      obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hz
      have index : (through P w n)[a+j]? = some z := by
        simpa only [List.getElem?_drop] using
          ((List.getElem?_eq_getElem hj).trans (congrArg some eq))
      rw [List.length_drop, through_length] at hj
      have ij : a+j ≤ n := by omega
      have state := Option.some.inj (index.symm.trans (through_get P w ij))
      have eqRun := policyPath_eq_run T i R N c C P J ((F.sc.t+margin)*F.sc.R) step parentFit w a j
        (fun k hk => (region (a+k) (by omega) (by omega)).2.1)
      change absoluteCell P w (a+j)-c = _-c at eqRun
      have posEq := sub_left_inj.mp eqRun
      rw [state]
      change dist (absoluteCell P w (a+j)) x ≤ _
      rw [posEq]
      have runBound := ORRW.ChildRestriction.run_dist T J step
        (((List.ofFn w).drop a).take j) (policyAt P ((List.ofFn w).take a)).1
      exact runBound.trans (mul_le_mul_of_nonneg_right (by
        exact_mod_cast (List.length_take_le _ _).trans (by omega : j ≤ h)) Jpos)
    have win z (hz : z ∈ (through P w n).drop a) : z.1 ∈ Metric.closedBall x (4*F.sc.r) := by
      rw [Metric.mem_closedBall]; have := close z hz; dsimp [h] at this; linarith
    have near z (hz : z ∈ (through P w n).drop a) :
        Metric.ball z.1 (V.rho*V.S.R) ⊆ Metric.closedBall x (4*F.sc.r) := by
      intro y hy
      change dist y z.1 < (1/100:ℝ)*F.sc.r at hy
      have := close z hz
      dsimp [h] at this
      rw [Metric.mem_closedBall]
      linarith [dist_triangle y z.1 x]
    refine ⟨h,hInner,hle,liftCount V h pr (fine_window P F nt hx far hn.symm start win near) ?_⟩
    exact fun j lo hi rj => ⟨a,ba,lo,.inl ⟨hx,by change a+h ≤ b+H; omega,hi,rj⟩⟩
  · have band : F.band c width x := by
      unfold FineData.band
      rw [abs_le]; rw [loc] at upper
      have nonneg : 0 ≤ (F.sc.R:ℝ) := Nat.cast_nonneg _
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr leftWidth) nonneg,
        mul_nonneg (sub_nonneg.mpr rightWidth) nonneg, lt_of_not_ge inner]
    have hle := Nat.le_max_right (hScale F.sc.r) hOuter
    refine ⟨hOuter,hOut,hle,liftCount (F.test F.coarse c) hOuter ps
      (band_window P F kind hOut (by omega) band) ?_⟩
    exact fun j lo hi rj => ⟨a,ba,lo,.inr ⟨band,by omega,hi,rj⟩⟩

/-- Every retry search completed on the original suffix before its regional comparison ends
has the marked-side *local test* count, including searches abutting the stopping tick. -/
theorem entrance_window_count (σ : Word → ℕ) (w : Word) (m offset hOuter : ℕ)
    (width margin J : ℝ)
    (kind : (width = 4*F.δ ∧ hOuter = (F.test F.coarse c).S.h) ∨
      (width = 5*F.sc.ξ ∧ hOuter = (F.test F.coarse c).S.h'))
    (fit : 15*max (hScale F.sc.r) hOuter ≤ freshH m)
    (hInner : 0 < hScale F.sc.r) (hOut : 0 < hOuter)
    (pr : (3/4:ℝ) ≤ relaxedFraction F.sc.r) (ps : (3/4:ℝ) ≤ relaxedFraction F.coarse)
    (rpos : 0 < (F.sc.r:ℝ)) (leftWidth : 2*F.sc.ξ ≤ width) (rightWidth : margin ≤ width)
    (Jpos : 0 ≤ J) (step : ∀ (row : Rows I L) z, dist (tick T row z).1 z.1 ≤ J)
    (childFit : (hScale F.sc.r : ℝ)*J + (F.sc.r:ℝ)/100 ≤ 4*F.sc.r)
    (parentFit : (F.sc.t+margin)*F.sc.R + J ≤ 4*(R:ℝ))
    (lat : ∀ j, absoluteCell P w j ∈ F.lattice) (active : σ w < clock P F w)
    (finished : σ w + (offset + freshH m) ≤ regionalEnd P F σ m
      (excRegion F.centres F.sc.t margin F.sc.r F.sc.R) w) :
    let b := σ w + offset
    (13:ℝ)/20 * freshH m ≤ rc (certified P F w width hOuter b (b+freshH m)) b (freshH m) := by
  obtain ⟨_, bound, stay⟩ := (through_regionalEnd_iff P F σ m _ w active.le _).1 finished
  apply certified_density P F w (σ w+offset) (freshH m) hOuter width margin J kind fit hInner hOut
    pr ps rpos leftWidth rightWidth Jpos step childFit parentFit (by omega)
  intro j lo hi
  have mem := stay (j-σ w) (by omega)
  rw [show σ w + (j-σ w) = j by omega] at mem
  exact ⟨lat j, by simpa only [Metric.mem_closedBall,dist_zero_right] using mem.1, mem.2⟩

end OuterEntrance
end ORRW.Theorem11.Coupling
