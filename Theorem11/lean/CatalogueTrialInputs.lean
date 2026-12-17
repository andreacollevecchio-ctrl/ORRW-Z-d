import CatalogueListClock
import CatalogueSimultaneous
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)}
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
namespace Family
variable (f : Family d) (P : CoverPolicy T i R N c C)

theorem list_packing (Jp M : ℕ) (Cp : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ c U, f.Enumerates R c U → ∀ n : ℕ, (n:ℝ) ≤ Cp*(R:ℝ)^(3*d) →
      Nonempty (CataloguePacking f.g.Tag U (Fin n) R d f.g.holes Jp M) := by
  obtain ⟨Cc,cc,pack⟩ := controller_tracked_centres f.e
  let Cs : ℝ := Fintype.card (Option f.g.Tag)
  filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (Cs * (Cc + 1) ^ f.g.holes * (Cc * Cp * ((M:ℝ)+1)+1)^Jp)] with R one big
  intro c U enum n points
  obtain ⟨V,mem,sz⟩ := pack c R one
  have eq : U = V := Finset.ext (fun y => (enum y).trans (mem y).symm)
  subst V
  refine ⟨⟨Cs,Cc,Cp,by unfold Cs; positivity,cc,?_,?_,?_,big⟩⟩
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast one)
  · rw [Fintype.card_coe,← Real.rpow_natCast]
    exact sz
  · rwa [Fintype.card_fin]

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]


structure TrialInputs (U : Finset (Cell d)) (μ : Measure (Word)) (Jp M : ℕ) (Cp Pc : ℝ) where
  n : ℕ
  points : (n:ℝ) ≤ Cp*(R:ℝ)^(3*d)
  point : U → Fin n → Cell d
  escape : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop
  cEscape : Option f.g.Tag → ℝ
  budget : Budget (Option f.g.Tag) (f.test P U) cEscape
  radius : budget.R = R
  slack : (d * f.g.holes + 4*d*Jp + 2 : ℕ) + Pc + 5 ≤ budget.C₀
  denom : 2*Jp + 2 ≤ M
  large : ∀ a, 2*((⌈4/eta d⌉₊:ℝ)+1) ≤ cEscape a * Real.sqrt (f.test P U a).threshold
  witness : ∀ a w, f.validTag P a w → (f.test P U a).hit (fun j : U => j.val) w →
    let D := f.test P U a
    let F := D.finalFlags (fun j : U => j.val) w
    Nonempty (EscapeWitness (fun j : U => j.val) point F D.ell (cEscape a) D.threshold Jp (escape a F))
  trials : ∀ l : f.ListId U (Fin n) Jp M,
    Ready (fun j : U => j.val) point (f.test P U) escape cEscape l →
    ListTrials μ (fun j : U => j.val) point (f.test P U l.1) l (f.extra P l) budget.cap budget.H
      (budget.c₀ * budget.R ^ 2 / 2) budget.C budget.c (budget.factor l.1)

variable {U : Finset (Cell d)} {Jp M : ℕ} {Cp Pc : ℝ}

def listUnion {μ : Measure (Word)} (A : f.TrialInputs P U μ Jp M Cp Pc) : Set (Word) :=
  ⋃ l : f.ListId U (Fin A.n) Jp M, badList (fun j : U => j.val) A.point
    (f.test P U) A.escape A.cEscape (f.extra P) l

omit [Fintype I] [Fintype L] [MeasurableSingletonClass L] in
theorem missing_subset {μ : Measure (Word)} {J : ℝ} (sc : f.Scales R J) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (enum : f.Enumerates R c U) (lat : TableInLattice T f.e)
    (A : f.TrialInputs P U μ Jp M Cp Pc) :
    missingCandidate P (f.catalogue R c U) (f.paid P U) ⊆
      (⋃ F ∈ f.catalogue R c U, candidateBad P F) ∪ f.listUnion P A := by
  intro w miss
  by_cases bad : w ∈ ⋃ F ∈ f.catalogue R c U, candidateBad P F
  · exact Or.inl bad
  right
  obtain ⟨a,ok,hit,no⟩ := f.missing_trigger P sc hj step U enum lat w miss
  have hp : 0 < (f.test P U a).spend := by
    have h := A.budget.enoughTicks a
    have q := spend_ge _ h
    rw [A.budget.spend_eq]
    exact_mod_cast (show (0:ℝ) < ((⌈A.budget.C₀ * (f.test P U a).ell ^ 2 *
      Real.log (f.test P U a).ell⌉₊ / 2 : ℕ):ℝ) by linarith)
  exact trigger_mem_list (fun j : U => j.val) A.point (f.test P U) A.escape A.cEscape
    (fun l : f.ListId U (Fin A.n) Jp M => f.extra P l) a w
    (zero_lt_one.trans_le (A.budget.ell1 a)) A.denom (A.large a) no
    (f.trigger_packing P sc U enum a w hp) (A.witness a w ok hit)
    (f.no_extra P enum w miss.2.1 bad A.point a ok)

theorem list_cost {μ : Measure (Word)} [IsProbabilityMeasure μ] (A : f.TrialInputs P U μ Jp M Cp Pc)
    (pack : CataloguePacking f.g.Tag U (Fin A.n) R d f.g.holes Jp M) :
    μ.real (f.listUnion P A) ≤ (R:ℝ)^(-Pc-5) := by
  have packing : CataloguePacking f.g.Tag U (Fin A.n) A.budget.R d f.g.holes Jp M :=
    by rw [A.radius]; exact pack
  have h := trial_union_cost μ (fun j : U => j.val) A.point (f.test P U)
    A.escape A.cEscape (fun l : f.ListId U (Fin A.n) Jp M => f.extra P l)
    A.budget d Pc packing A.slack A.trials
  rw [A.radius] at h
  exact h

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

