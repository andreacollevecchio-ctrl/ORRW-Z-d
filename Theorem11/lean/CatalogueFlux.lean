import CatalogueSpheres
import CatalogueObservedStop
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

/-- Unrounded escape data. There are no finite alphabet, cardinality or snapping inputs. -/
structure Flux {U : Finset (Cell d)} (F : Finset U) (ell c : ℝ) (k : ℕ)
    (supports : U → Cell d → ℝ → Prop) where
  centres : Finset U
  subset : centres ⊆ F
  apart : separated (fun j : U => j.val) (100 * ell) centres
  original : U → Cell d
  tangent : ∀ j ∈ centres, dist (original j) j.val = 16*ell
  raw : U → ℝ
  raw0 : ∀ j, 0 ≤ raw j
  raw1 : ∀ j, raw j ≤ 1
  supports_lower : ∀ j ∈ centres, ∀ a, 0 ≤ a → a ≤ raw j → supports j (original j) a
  mass : c * Real.sqrt k ≤ ∑ j ∈ centres, raw j
  outside : ∀ i ∈ centres, ∀ j ∈ F, 16 * ell ≤ dist (original i) j.val

/-- Given raw escape weights, use the common sphere grid and the first-trigger
packing theorem for all valid tests. The only probabilistic input here is the fixed-list
trial construction, with the observed list clock proved in list_observed. -/
theorem trialInputs_of_flux [MeasurableSpace L] {J : ℝ} (sc : f.Scales R J)
    (U : Finset (Cell d)) (enum : f.Enumerates R c U)
    (μ : Measure (Word)) (Pc : ℝ)
    (n : ℕ) (count : (n:ℝ) ≤ (2*129^d)*(R:ℝ)^(3*d))
    (point : Cell d → Fin n → Cell d)
    (snap : ∀ a : Option f.g.Tag, ∀ x z : Cell d, dist z x = 16*(f.scale R a:ℝ) →
        ∃ j, dist (point x j) z ≤ (1/(f.scale R a:ℝ)^2)/2 ∧
          dist (point x j) x = 16*(f.scale R a:ℝ))
    (escape : Option f.g.Tag → Finset U → U → Cell d → ℝ → Prop)
    (cEscape : Option f.g.Tag → ℝ)
    (B : Budget (Option f.g.Tag) (f.test P U) cEscape) (radius : B.R = R)
    (slack : (d*f.g.holes + 4*d*f.g.holes + 2 : ℕ) + Pc + 5 ≤ B.C₀)
    (large : ∀ a, 2*((⌈4/eta d⌉₊:ℝ)+1) ≤ cEscape a * Real.sqrt (f.test P U a).threshold)
    (flux : ∀ a w, f.validTag P a w → (f.test P U a).hit (fun j : U => j.val) w →
      let D := f.test P U a
      let F := D.finalFlags (fun j : U => j.val) w
      Nonempty (Flux F D.ell (cEscape a) D.threshold (escape a F)))
    (trials : ∀ l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2),
      Ready (fun j : U => j.val) (fun j : U => point j.val) (f.test P U) escape cEscape l →
      ListTrials μ (fun j : U => j.val) (fun j : U => point j.val) (f.test P U l.1) l
        (f.extra P l) B.cap B.H (B.c₀ * B.R ^ 2 / 2) B.C B.c (B.factor l.1)) :
    Nonempty (f.TrialInputs P U μ f.g.holes (2*f.g.holes+2) (2*129^d) Pc) := by
  refine ⟨⟨n,count,fun j => point j.val,escape,cEscape,B,radius,slack,le_rfl,large,?_,trials⟩⟩
  intro a w ok hit D F
  obtain ⟨g⟩ := flux a w ok hit
  have hp : 0 < (f.test P U a).spend := by
    have h := B.enoughTicks a
    have q := spend_ge _ h
    rw [B.spend_eq]
    exact_mod_cast (show (0:ℝ) < ((⌈B.C₀ * (f.test P U a).ell ^ 2 *
      Real.log (f.test P U a).ell⌉₊ / 2 : ℕ):ℝ) by linarith)
  refine ⟨⟨g.centres,g.subset,g.apart,?_,g.original,g.raw,g.raw0,g.raw1,
    g.supports_lower,g.mass,g.outside,fun j hj => snap a j.val _ (g.tangent j hj)⟩⟩
  apply f.trigger_packing P sc U enum a w hp g.centres g.subset
  intro x hx y hy ne
  exact le_trans (by unfold D; linarith [B.ell1 a] : D.ell/10 ≤ 100*D.ell) (g.apart hx hy ne)

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

