import OuterPhysicalSuffix
import PolicyOuterWindowSupply
import PolicyInterruptedExcursions
import ControllerInductionSupply

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
namespace OuterEntrance
universe u v
variable {d : ℕ} {I : Type u} {L : Type v} {F : Type*}
local notation "Row" => Rows I L

/-- Conditional-free marked input: only actual policy cells in the comparison region,
at the certified ticks of complete physical search windows. A single Bp is chosen
before any scales and reinforcement. -/
def CertifiedPotentialBound {T : Table (Cell d) I L} {i : I} {N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (cfg : FineData d)
    (P : CoverPolicy T i cfg.sc.R N c C) (Bp width : ℝ) (hOuter : ℕ) : Prop :=
  let R := cfg.sc.R
  let region := excRegion cfg.centres cfg.sc.t cfg.sc.ξ cfg.sc.r R
  let D : Set (Cell d) := {y | y-c ∈ region}
  ∀ (σ : (Fin (N+1+(hScale (R:ℝ)+1)) → Row) → ℕ),
    occupationStop (fun s w => policyHist R w s) σ →
    ∀ w, σ w < clock P cfg w →
    ∀ m, cfg.sc.r^2 ≤ m → m ≤ 4*R^2 →
    ∀ offset, σ w+(offset+freshH m) ≤ regionalEnd P cfg σ m region w →
    ∀ j, σ w+offset ≤ j → j < σ w+offset+freshH m →
    certified P cfg w width hOuter (σ w+offset) (σ w+offset+freshH m) j →
      let x := policyAt P ((List.ofFn w).take j)
      potentialAt ((policyCells x).filter (· ∈ D)) x.1.1 ≤ Bp * Real.log m

/-- All completed physical windows have the certified count; translating the
certificate to suffix coordinates does not change it. -/
theorem outer_suffix_certificates {T : Table (Cell d) I L} {i : I} {N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (cfg : FineData d)
    (P : CoverPolicy T i cfg.sc.R N c C) (Bp width J : ℝ) (hOuter m : ℕ)
    (kind : (width = 4*cfg.δ ∧ hOuter = (cfg.test cfg.coarse c).S.h) ∨
      (width = 5*cfg.sc.ξ ∧ hOuter = (cfg.test cfg.coarse c).S.h'))
    (fit : 15*max (hScale cfg.sc.r) hOuter ≤ freshH m)
    (hInner : 0 < hScale cfg.sc.r) (hOut : 0 < hOuter)
    (pr : (3/4:ℝ) ≤ relaxedFraction cfg.sc.r) (ps : (3/4:ℝ) ≤ relaxedFraction cfg.coarse)
    (rpos : 0 < (cfg.sc.r:ℝ)) (leftWidth : 2*cfg.sc.ξ ≤ width) (rightWidth : cfg.sc.ξ ≤ width)
    (Jpos : 0 ≤ J) (step : ∀ (row : Row) z, dist (tick T row z).1 z.1 ≤ J)
    (childFit : (hScale cfg.sc.r : ℝ)*J + (cfg.sc.r:ℝ)/100 ≤ 4*cfg.sc.r)
    (parentFit : (cfg.sc.t+cfg.sc.ξ)*cfg.sc.R + J ≤ 4*(cfg.sc.R:ℝ))
    (lat : ∀ w j, absoluteCell P w j ∈ cfg.lattice)
    (pot : CertifiedPotentialBound cfg P Bp width hOuter)
    (lo : cfg.sc.r^2 ≤ m) (hi : m ≤ 4*cfg.sc.R^2)
    (σ : (Fin (N+1+(hScale (cfg.sc.R:ℝ)+1)) → Row) → ℕ)
    (hs : occupationStop (fun s w => policyHist cfg.sc.R w s) σ)
    (w : Fin (N+1+(hScale (cfg.sc.R:ℝ)+1)) → Row)
    (active : σ w < clock P cfg w) :
    let R := cfg.sc.R
    let region := excRegion cfg.centres cfg.sc.t cfg.sc.ξ cfg.sc.r R
    let D : Set (Cell d) := {y | y-c ∈ region}
    let p := (List.ofFn w).take (σ w)
    let kill := policyRegionKill T (policyAt P p).1 D (suffixTerminal (clock P cfg) w (σ w) m)
    ∀ x j, j+freshH m ≤ kill x →
      ∃ cert : ℕ → Prop, (13:ℝ)/20 * freshH m ≤ rc cert j (freshH m) ∧
        ∀ t, j ≤ t → t < j+freshH m → cert t →
          outerMarkedPotential T i R N c C P p D Bp x t := by
  intro R region D p kill x j complete
  let k := σ w
  let v := suffixExtend w k m x
  let ρ := (cfg.sc.t+cfg.sc.ξ)*cfg.sc.R
  have reg : ∀ y ∈ region, ‖y‖ ≤ ρ := fun y hy => by
    exact (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy.1)
  have cb (z) : clock P cfg z ≤ N+1+(hScale (R:ℝ)+1) := by
    have h := (clock_le_policyHorizon P cfg z).trans (policyHorizon_le T i R N c C P z)
    omega
  have activeV : k < clock P cfg v := suffixExtend_active w k x _ (stoppingRule P cfg) active
  have same : σ v = k := (stoppingRule_of_policyOccupationStop R σ hs) w v (fun z hz => by
    change w z = suffixExtend w k m x z
    unfold suffixExtend
    rw [dif_neg (by omega)])
  have lim : kill x ≤ min m (clock P cfg v-k) := (firstRecordTick_spec _ _).1
  have pathEq (t : ℕ) (ht : t ≤ kill x) :
      policyPath T i R N c C P v (k+t) = (run T (policyAt P p).1 ((List.ofFn x).take t)).1-c :=
    outer_suffix_path i R N c C P J ρ step parentFit region reg w k (clock P cfg) cb x activeV.le t ht
  have stay (t : ℕ) (ht : t < j+freshH m) : policyPath T i R N c C P v (k+t) ∈ region := by
    rw [pathEq t (by omega)]
    exact not_not.mp ((firstRecordTick_spec _ _).2.1 t (show t < kill x by omega))
  have finished : σ v+(j+freshH m) ≤ regionalEnd P cfg σ m region v := by
    apply (through_regionalEnd_iff P cfg σ m region v (by rw [same]; exact activeV.le) _).2
    refine ⟨by omega, by rw [same]; omega, ?_⟩
    intro t ht
    rw [same]
    exact stay t ht
  have count := entrance_window_count P cfg σ v m j hOuter width cfg.sc.ξ J kind fit hInner hOut
    pr ps rpos leftWidth rightWidth Jpos step childFit parentFit (lat v)
    (by rw [same]; exact activeV) finished
  let cert := certified P cfg v width hOuter (σ v+j) (σ v+j+freshH m)
  refine ⟨fun t => cert (k+t), ?_, ?_⟩
  · rw [rc_shift, ← same]
    exact count
  · intro t lower upper ht
    have hp := pot σ hs v (by rw [same]; exact activeV) m lo hi j finished (k+t)
      (by omega) (by omega) ht
    have pre := suffixExtend_take_append w k t x (by omega : t ≤ m)
      (by have cv := cb v; change clock P cfg v ≤ N+1+(hScale (cfg.sc.R:ℝ)+1) at cv; change k < clock P cfg v at activeV; omega)
    change potentialAt ((policyCells (policyAt P (p++(List.ofFn x).take t))).filter (· ∈ D))
      (policyAt P (p++(List.ofFn x).take t)).1.1 ≤ Bp*Real.log m
    change potentialAt ((policyCells (policyAt P ((List.ofFn v).take (k+t)))).filter (· ∈ D))
      (policyAt P ((List.ofFn v).take (k+t))).1.1 ≤ Bp*Real.log m at hp
    rw [pre] at hp
    exact hp

end OuterEntrance
end ORRW.Theorem11.Coupling
