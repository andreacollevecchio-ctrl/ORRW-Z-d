import TangentTube
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace Family
open Tangent
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ} {x : Cell d}
    (f : Family d) (P : CoverPolicy T i R N x (f.tests R x))
    {U : Finset (Cell d)} {n : ℕ} (point : Cell d → Fin n → Cell d)
    (l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2))
local notation "W" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "D" => f.test P U (Prod.fst l)
local notation "E" => f.scale R (Prod.fst l)
local notation "valU" => (fun j : U => (Subtype.val j))
local notation "ptU" => (fun j : U => point (Subtype.val j))
local notation "Y" => absoluteCell P
local notation "r" => (↑(E) : ℝ)
local notation "B" => (Real.rpow (r) (0.999:ℝ))
local notation "mB" => (⌈(B)^2⌉₊)
variable (A₀ : ℝ) (b : f.WeightConstants)
local notation "q" => f.schedule P point l A₀ (WeightConstants.c₀ b)
local notation "L₀" => (ORRW.ControllerTriggers.Test.spend (D))
local notation "M₀" => (visitCap f.Cv R)
variable (tm : f.Timing P point l A₀ b)
local notation "X" => f.observedList P point l A₀ b tm
local notation "Z" => f.observedInner P point l A₀ b tm
local notation "G" => f.gateTime P point l A₀ b tm
variable {supports : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop}
    (ready : f.listReady P point l b supports)
local notation "pathY" => policyPath T i R N x (f.tests R x) P
local notation "holes" => (Finset.image (fun z => z-x) (slotSet U (Prod.fst (Prod.snd l))))
local notation "kill" => (ObservedWeightedTrials.kill (X))

local notation "mT" => (⌈A₀*r^2⌉₊)
local notation "outerRad" => (63*r/4-2*r^(0.992:ℝ))
local notation "center" => (fun j w a => f.tangentCentre P point l w (ObservedWeightedTrials.start (X) j w) a)

local notation "S₀" => f.searchTime P point l A₀ b tm
local notation "passEvt" => f.entrancePass P point l A₀ b tm

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

set_option maxHeartbeats 1600000 in
include ready in
theorem tube_of_relaxed (μ : Measure (W)) [IsProbabilityMeasure μ]
    (J : ℝ) (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (sr : E ≤ R) (move : (hScale r:ℝ)*J ≤ r) (spare : 2*hScale r ≤ visitCap f.Cv E)
    (sep : 2*r^(0.992:ℝ) < 7*B/8) (time : 0 < mT)
    (j : ℕ) (v : W) (live : (X).start j v < kill v)
    (parent : dist ((Y) v ((X).start j v)) x ≤ 2*R)
    (pos : μ (histAtom ((X).start j) v) ≠ 0)
    (tube : ∀ u ∈ histAtom ((X).start j) v,
      (S₀) j u < kill u → f.restartAt P l u ((X).start j u) ((S₀) j u) →
      μ (histAtom ((S₀) j) u) ≠ 0 →
      r^(-0.0001:ℝ) ≤ (cond μ (histAtom ((S₀) j) u)).real (f.directed P point l A₀ b tm j)) :
    r^(-0.0001:ℝ) ≤ (cond μ (histAtom ((X).start j) v)).real ((passEvt) j) := by
  let A := histAtom ((X).start j) v
  let H := stoppedProposalHistory ((S₀) j)
  let p := r^(-0.0001:ℝ)
  let D₀ := f.directed P point l A₀ b tm j
  have rule := f.search_rule P point l A₀ b tm j
  have bound (u) := (f.search_bounds P point l A₀ b tm j u).2.1.trans ((X).killBound u)
  have sub (u) (hu : u ∈ A) : H ⁻¹' {H u} ⊆ A := by
    intro w hw
    exact (history_eq_of_hit (X) j rule bound
      (fun w => (f.search_bounds P point l A₀ b tm j w).1) hw).trans
        (show (X).history j u = (X).history j v from hu)
  have inc : A ∩ D₀ ⊆ (passEvt) j := by
    rintro u ⟨hu,dir⟩
    have alive := f.live_on P point l A₀ b tm j v u live hu
    obtain ⟨eq,take⟩ := atom_take_eq ((X).start j) hu
    have near : dist ((Y) u ((X).start j u)) x ≤ 2*R := by
      unfold absoluteCell
      rw [eq,take]
      exact parent
    exact f.directed_pass P point l A₀ b tm ready sep time j u alive
      (f.no_early_cut P point l A₀ b tm ready J hj step sr move spare j u alive near) dir
  have mix := mix_integrals μ A pos H sub (fun _ => p) (D₀.indicator (fun _ => (1:ℝ))) (by
    intro u hu F nz
    haveI : IsProbabilityMeasure (cond μ F) := cond_isProbabilityMeasure nz
    rw [integral_const,show (cond μ F).real Set.univ = 1 by simp [Measure.real],one_smul]
    rcases lt_or_ge ((S₀) j u) (kill u) with al|dead
    · rw [indicator_mean,mul_one]
      exact tube u hu al ((f.search_bounds P point l A₀ b tm j u).2.2 al) nz
    · have all : F ⊆ D₀ := by
        intro w hw
        have pref := prefix_of_hist rule bound (w:=w) (v:=u) hw
        have eq : (S₀) j w = (S₀) j u := congrArg Prod.fst (show H w = H u from hw)
        have no : kill w ≤ (S₀) j w := by rw [eq,stop_iff (X).killStop pref]; exact dead
        exact ⟨fun s hs _ alive => False.elim ((not_le.mpr alive) (no.trans hs)),
          fun alive => False.elim ((not_le.mpr alive) (no.trans (Nat.le_add_right ..)))⟩
      rw [event_on_atom μ nz all]
      exact Real.rpow_le_one_of_one_le_of_nonpos tm.scale (by norm_num))
  haveI : IsProbabilityMeasure (cond μ A) := cond_isProbabilityMeasure pos
  rw [integral_const,show (cond μ A).real Set.univ = 1 by simp [Measure.real],one_smul,
    indicator_mean,mul_one] at mix
  exact mix.trans (cond_real_mono_on μ (Set.to_countable A).measurableSet pos inc)
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

