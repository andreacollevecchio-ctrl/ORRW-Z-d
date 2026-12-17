import FairGatePolygonLaw
import Mathlib.Probability.StrongLaw

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock ORRW.ClippedJumpClock ORRW.JumpClockTimeChange
open ORRW.FreshLatticeSymmetry.NN
open private ORRW.FreshLatticeSymmetry.NN.eval_law ORRW.FreshLatticeSymmetry.NN.rows_indep from LatticeJumpCalibration
variable {d : ℕ} {L : Type*} [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

theorem fairGate_clock : ∀ᵐ g ∂gateLaw, ClockPath (fun k => (activeTicks g k:ℝ)) (1/2) := by
  let f := fun b : Bool => if b then (1:ℝ) else 0
  let X := fun (k : ℕ) (g : GateStream) => f (g k)
  have mp := fun k => ORRW.FreshLatticeSymmetry.NN.eval_law fairGate k
  have mf : Measurable f := measurable_of_finite _
  have sum (g : GateStream) (k : ℕ) : (activeTicks g k:ℝ) = ∑ j ∈ Finset.range k, X j g := by
    induction k with
    | zero => simp [activeTicks]
    | succ k ih => rw [activeTicks_succ,Nat.cast_add,ih,Finset.sum_range_succ]; cases h : g k <;> simp [X,f,h]
  have mean : ∫ g,X 0 g ∂gateLaw = 1/2 := by
    change (∫ g,f (g 0) ∂gateLaw) = _
    have eq : (∫ g,f (g 0) ∂gateLaw) = ∫ b,f b ∂fairGate := by
      rw [← (mp 0).map_eq,integral_map (mp 0).measurable.aemeasurable mf.aestronglyMeasurable]
    rw [eq]
    rw [integral_fintype _ (.of_finite)]
    simp [f,Measure.real,fairGate,PMF.toMeasure_apply_singleton,PMF.uniformOfFintype_apply,Fintype.sum_bool]
  have ident (k : ℕ) : IdentDistrib (X k) (X 0) gateLaw gateLaw :=
    (show IdentDistrib (fun g : GateStream => g k) (fun g : GateStream => g 0) gateLaw gateLaw from
      ⟨(mp k).measurable.aemeasurable,(mp 0).measurable.aemeasurable,(mp k).map_eq.trans (mp 0).map_eq.symm⟩).comp mf
  have indep := (ORRW.FreshLatticeSymmetry.NN.rows_indep fairGate).comp (fun _ => f) (fun _ => mf)
  have ll := strong_law_ae_real X (((mp 0).integrable_comp mf.aestronglyMeasurable).mpr (.of_finite))
    (fun _ _ h => indep.indepFun h) ident
  rw [mean] at ll
  filter_upwards [ll] with g hg
  refine ⟨by simp [activeTicks],?_,?_,by simpa only [sum] using hg,by norm_num⟩
  · intro n; rw [activeTicks_succ,Nat.cast_add]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · intro n; rw [activeTicks_succ,Nat.cast_add]; cases h : g n <;> simp

private theorem active_between (g : GateStream) (hp : ClockPath (fun k => (activeTicks g k:ℝ)) (1/2))
    (m k : ℕ) (lo : invClock (fun j => (activeTicks g j:ℝ)) m ≤ k)
    (hi : k < invClock (fun j => (activeTicks g j:ℝ)) (m+1)) : activeTicks g k=m := by
  have mono : Monotone (activeTicks g) := monotone_nat_of_le_succ fun n => by rw [activeTicks_succ]; omega
  have h : (m:ℝ) ≤ (activeTicks g k:ℝ) := (hp.invClock_mem m).trans (by exact_mod_cast mono lo)
  have l : m≤activeTicks g k := by exact_mod_cast h
  by_contra ne
  have h' : (↑(m+1:ℕ):ℝ) ≤ activeTicks g k := by exact_mod_cast (show m+1 ≤ activeTicks g k by omega)
  exact (not_le_of_gt hi) (ClockPath.invClock_le _ _ h')

private theorem active_inverse (g : GateStream) (hp : ClockPath (fun k => (activeTicks g k:ℝ)) (1/2)) (m : ℕ) :
    activeTicks g (invClock (fun j => (activeTicks g j:ℝ)) m) = m := by
  apply le_antisymm _ (by exact_mod_cast hp.invClock_mem m)
  have h := hp.lt_succ m
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

/-- Undo the independent half-idle clock in the proposal path limit. The
signed proposal covariance is twice the half-idle proposal covariance. -/
theorem proposal_limit_remove_halfIdle (T : Table (Cell d) Unit L) (a : ℝ≥0∞) (ha : a≤1)
    (V : Matrix (Fin d) (Fin d) ℝ) (psd : V.PosSemidef) {H U : ℝ} (hH : 0<H)
    (fit : H/(1/2)<U) (weak : Tendsto (proposalPolygonLaw (halfIdleTable T) () (tickLaw Unit (L×Bool) a ha) U)
       atTop (𝓝 (jumpBrownianLaw U (lt_trans (div_pos hH (by norm_num)) fit) V))) :
    Tendsto (proposalPolygonLaw T () (tickLaw Unit L a ha) H) atTop (𝓝 (jumpBrownianLaw H hH ((2:ℝ) • V))) := by
  let P := gatedLaw L a ha
  let C := fun (z : GateStream × RowStream L) k => (activeTicks z.1 k:ℝ)
  let S := gatedPosition T
  have hS := measurable_gatedPosition T
  have hC (k : ℕ) : Measurable fun z => C z k := (measurable_of_countable (fun j : ℕ => (j:ℝ))).comp ((measurable_activeTicks k).comp measurable_fst)
  have hp : ∀ᵐ z ∂P, ClockPath (C z) (1/2) := Measure.quasiMeasurePreserving_fst.tendsto_ae fairGate_clock
  have hold : ∀ᵐ z ∂P, ∀ m k, invClock (C z) m≤k → k < invClock (C z) (m+1) → S z k=S z (invClock (C z) m) := by
    filter_upwards [hp] with z hz
    intro m k lo hi
    exact congrArg (rowPosition T z.2) ((active_between _ hz m k lo hi).trans (active_inverse _ hz m).symm)
  let J := tableBound T (cellCoordinates d) (fun _ => 0)
  have step : ∀ᵐ z ∂P, ∀ m, ‖S z (invClock (C z) (m+1))-S z (invClock (C z) m)‖≤J := by
    filter_upwards [hp] with z hz
    intro m
    change ‖rowPosition T z.2 (activeTicks _ _) - rowPosition T z.2 (activeTicks _ _)‖≤J
    rw [active_inverse _ hz,active_inverse _ hz]
    unfold rowPosition tickPos
    rw [tickState_succ]
    apply table_step
  have hU : 0<U := lt_trans (div_pos hH (by norm_num : (0:ℝ)<1/2)) fit
  have scaled := polygon_jump_limit P hS hC (by norm_num : (0:ℝ)<1/2) hH.le fit hp hold J step
    (jumpBrownianLaw U hU) (jumpBrownianLaw H hH) V (weak.congr (fun n => (gated_polygon_law T a ha U n).symm))
    (jumpBrownianLaw_timeChange H U (1/2) hH hU (by norm_num) fit.le V psd)
  have eq (n : ℕ) : lawOf P (measurable_jumpPolygon hS hC H n) = proposalPolygonLaw T () (tickLaw Unit L a ha) H n := by
    apply Subtype.ext
    let poly := fun w : RowStream L => polygon H (ORRW.ClippedJumpClock.scale n) n (rowPosition T w)
    have mp : Measurable poly := measurable_polygon (measurable_tickPos T () _ _ _ (fun k => measurable_pi_apply k)) H n
    change P.map _ = (Measure.infinitePi _).map poly
    have sndlaw : P.map Prod.snd = Measure.infinitePi (fun _ : ℕ => tickLaw Unit L a ha) := by simp [P,gatedLaw]
    rw [← sndlaw,Measure.map_map mp measurable_snd]
    apply Measure.map_congr
    filter_upwards [hp] with z hz
    apply congrArg (polygon H (ORRW.ClippedJumpClock.scale n) n)
    funext k
    exact congrArg (rowPosition T z.2) (active_inverse _ hz k)
  convert scaled.congr eq using 1
  norm_num

end ORRW.Theorem11.Coupling
