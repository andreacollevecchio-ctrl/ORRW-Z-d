import TangentEntrance
import TangentContinuation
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
local notation "B" => ((r)^(0.999:ℝ))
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
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
local notation "passed" => f.entrancePass P point l A₀ b tm
local notation "delay" => f.remainder P point l A₀ b tm

noncomputable def scaledWeight (a : Terms l) := b.factor l.1 * roundedWeight l a

/-- Per-list analytic obligations at actual observed histories. A successful
entrance means that the tangent stage is live, or the list has already died. -/
structure LocalEstimates (μ : Measure (W)) : Prop where
  csmall : b.c ≤ 1
  Cbig : 4 ≤ b.C
  tube : ∀ j < Fintype.card (Terms l) * L₀, ∀ u, (X).start j u < (X).kill u →
    μ (histAtom ((X).start j) u) ≠ 0 →
    r^(-0.0001:ℝ) ≤ (cond μ (histAtom ((X).start j) u)).real ((passed) j)
  tangent : ∀ j < Fintype.card (Terms l) * L₀, ∀ v, (X).start j v < (X).kill v →
    (G) j v < ((Z) j).hit v → μ (histAtom ((G) j) v) ≠ 0 →
    let ρ := cond μ (histAtom ((G) j) v)
    (∫ w, (delay) j w ∂ρ) ≤ (b.C-4)*(B/r) ∧ b.c*(B/r) ≤ ρ.real ((Z) j).occurred
  escape : ∀ j < Fintype.card (Terms l) * L₀, ∀ v, v ∈ ((Z) j).occurred →
    ((Z) j).hit v < (X).kill v → μ (histAtom ((Z) j).hit v) ≠ 0 →
    ∀ a, (X).label v ((X).start j v) = some a →
    f.scaledWeight l b a ≤ (cond μ (histAtom ((Z) j).hit v)).real ((Z) j).cont

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
include ready in
theorem weight_range (a : Terms l) :
    0 ≤ f.scaledWeight l b a ∧ f.scaledWeight l b a ≤ 1 := by
  have h := ready.1 a
  have p : 0 ≤ roundedWeight l a := (by positivity : (0:ℝ) ≤ 1/((2*f.g.holes+2:ℕ):ℝ)).trans h.1
  exact ⟨mul_nonneg (b.factor0 _) p,mul_le_one₀ (b.factor1 _) p h.2⟩

set_option maxHeartbeats 1100000 in
include ready in
theorem actual_moments (μ : Measure (W)) [IsProbabilityMeasure μ]
    (h : f.LocalEstimates P point l A₀ b tm μ) :
    (X).momentBounds μ (f.scaledWeight l b) b.C b.c := by
  apply momentBounds_of_innerHit (X) μ _ _ _
    (fun a => (f.weight_range P point l b ready a).1) (Z)
  · intro j hj u live pos
    have h1 := f.entrance_moments P point l A₀ b tm μ h.csmall h.Cbig j u live pos
      (h.tube j hj u live pos) (fun v hv => h.tangent j hj v
        (f.live_on P point l A₀ b tm j u v live hv))
    exact ⟨_,h1⟩
  · intro j hj u live v hv occ nz
    obtain ⟨a,lab,_⟩ := (show weightedEligible ((X).label u) L₀ ((X).start j u) from
      weightedStart_eligible j live)
    rw [lab,ballWeight]
    have time : (X).start j v = (X).start j u := congrArg Prod.fst hv
    have label : (X).label v ((X).start j v) = some a := by
      rw [time,← lab]
      apply (X).labelKnown
      exact prefix_of_hist ((X).clockRules j).1
        (fun w => (show (X).start j w ≤ (X).kill w from weightedStart_le j).trans
          ((X).killBound w)) (w:=v) (v:=u) hv
    rcases lt_or_ge (((Z) j).hit v) ((X).kill v) with prior|dead
    · exact h.escape j hj v occ prior nz a label
    · have win := event_on_atom μ nz (f.reward_if_interrupted P point l A₀ b tm j v dead) 1
      rw [indicator_mean,mul_one] at win
      exact (f.weight_range P point l b ready a).2.trans win.ge

/-- This has the required ListTrials type for trialInputs_of_weighted_estimates. -/
noncomputable def actualListTrials (μ : Measure (W)) [IsProbabilityMeasure μ]
    (ok : f.listReady P point l b supports)
    (h : f.LocalEstimates P point l A₀ b tm μ) :
    ListTrials μ valU ptU (D) l (f.extra P l) M₀ b.H (b.c₀*(R:ℝ)^2/2) b.C b.c (b.factor l.1) where
  observed := X
  kill _ := rfl
  sameVisits := (f.record_identity P point l A₀ b tm supports ok).2
  moments := f.actual_moments P point l A₀ b tm ok μ h
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

