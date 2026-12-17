import FineReversedHit
import FineTriggerEscape
import CoarseEscapeInduction
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
namespace OuterEntrance.Family
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling
variable {I L : Type*}

/-- Parameter choices are deterministic and can be made after the fine
threshold and desired clearance have been fixed. -/
def FineFit (d m : ℕ) (par : FineEscapeParams) : Prop :=
  ∃ (J : ℝ) (a : ℕ), 20*(d:ℝ) ≤ J ∧ fineLateCut d m (2*par.D₁) < a ∧
    2*fineLateCut d m (fineFar d m par.D₁) ≤ a^2 ∧
    par.M₁ = (3*J+4)*a ∧ par.T₁ = 4*a^2

theorem fineFit_exists (hd : 4 ≤ d) (m : ℕ) {D : ℝ} (hD : 1 ≤ D) (a₀ : ℕ) :
    ∃ par : FineEscapeParams, par.D₁ = D ∧ a₀ ≤ par.T₁ ∧ FineFit d m par := by
  let a := 1+a₀+fineLateCut d m (2*D)+2*fineLateCut d m (fineFar d m D)
  have ap : 0 < a := by unfold a; omega
  have sq : a ≤ a^2 := by nlinarith
  refine ⟨fineEscapeParamsFor hD (J:=20*d) (by positivity) ap,rfl,?_,20*d,a,
    le_rfl,?_,?_,rfl,rfl⟩
  · change a₀ ≤ 4*a^2
    unfold a at *
    omega
  · change fineLateCut d m (2*D) < a
    unfold a
    omega
  · change 2*fineLateCut d m (fineFar d m D) ≤ a^2
    unfold a at *
    omega

def FineNetsAt (f : Family d) (I L : Type*) (R : ℕ) (q : Cell d → ℝ≥0)
    (par : FineEscapeParams) (mass cap : ℝ) : Prop :=
  ∀ (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (P : CoverPolicy T i R N c C) (U : Finset (Cell d)) (b : f.g.Tag)
    (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L),
    let D := f.test P U (some b)
    let F := D.finalFlags (fun j : U => j.val) w
    D.hit (fun j : U => j.val) w →
    Nonempty (TangentNet F D.ell mass cap D.threshold (f.escapeSupportAt q R c par (some b) F))

/-- The constants are uniform even in the fine threshold. A net is
chosen for the realized rate of the comparison, after the history. -/
theorem fine_trigger_tangentNet_at_rate (hd : 4 ≤ d) :
    ∃ (mass cap : ℝ), 0 < mass ∧ 1 ≤ cap ∧
      ∀ f : Family d, 0 < f.Cv → 1 ≤ f.g.k₁ →
      ∀ᶠ R : ℕ in atTop, 1 ≤ rScale d R ∧ ∀ q, RealizedRate q →
        ∀ par, FineFit d f.g.k₁ par → f.FineNetsAt I L R q par mass cap := by
  obtain ⟨p,hp,prepare⟩ := fine_trigger_net_of_grid_mass (I:=I) (L:=L) hd
  let b := tubeP d 0 2*(FineBridge.hitCoeff d/2)
  have bp : 0 < b := mul_pos (tubeP_pos d 0 2) (half_pos (FineBridge.hitCoeff_pos d))
  refine ⟨3/4*p*b,max 1 (3/4*p*fineRawCap d),by positivity,le_max_left _ _,?_⟩
  intro f cv kp
  obtain ⟨l₀,grid⟩ := eventually_atTop.mp (FineBridge.fine_grid_mass hd f.g.k₁)
  have large : Tendsto (fun R : ℕ => (rScale d R : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun R : ℕ => Nat.le_ceil ((R:ℝ)^eta d))
    exact (tendsto_rpow_atTop (eta_pos (by omega : 1 ≤ d))).comp tendsto_natCast_atTop_atTop
  filter_upwards [prepare f cv kp,large.eventually_ge_atTop (↑(max 1 l₀):ℝ)] with R ready big
  have sz : max 1 l₀ ≤ rScale d R := by exact_mod_cast big
  refine ⟨by omega,?_⟩
  rintro q ⟨Ω,ms,B,rfl⟩ ⟨D,M,T₁,hD,hM⟩ ⟨J,a,hJ,ha,late,h₁,h₂⟩
    T i N c C P U tag w test F hit
  change M = (3*J+4)*a at h₁
  change T₁ = 4*a^2 at h₂
  subst M T₁
  obtain ⟨cover,sp,finish⟩ := ready T i N c C P U tag w hit
  have far : 16 < fineFar d f.g.k₁ D := by
    unfold fineFar
    linarith [show (0:ℝ) ≤ 20*d*fineLateCut d f.g.k₁ 8 by positivity]
  exact finish Ω B D J b a hD hJ ha
    (grid _ (by omega) a _ R c kp U F cover sp _ J far hJ late Ω B)
end OuterEntrance.Family
end ORRW.Theorem11.Coupling
