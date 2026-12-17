import FreshLatticeJumpSymmetry

/-! For the manuscript's one independent proposal stream per genuine jump,
quantify the probability of forcing the first proposal at specified visits,
conditional on a prescribed reference path. -/

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal Classical
namespace ORRW.Theorem11.GridCoupling
namespace GenuineJump
variable {L : Type*} [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

abbrev Row (L : Type*) := ℕ → L × Bool
noncomputable abbrev rowLaw' (L : Type*) [Fintype L] [Nonempty L] [MeasurableSpace L]
    (a : ℝ≥0∞) (ha : a ≤ 1) := Measure.infinitePi (fun _ : ℕ => proposalLaw (L := L) a ha)

def directionEvent (old : L → Bool) (l : L) : Set (Row L) :=
  ⋃ n, hits (acceptable old)ᶜ (acceptedAt old l) n

def forcedDirection (l : L) : Set (Row L) := {v | v 0 = (l,true)}

omit [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem forced_subset (old : L → Bool) (l : L) : forcedDirection l ⊆ directionEvent old l := by
  intro v hv
  apply Set.mem_iUnion.mpr
  refine ⟨0,?_⟩
  intro k hk
  have k0 : k=0 := by simpa using hk
  subst k
  have at0 : v 0 = (l,true) := hv
  cases h : old l <;> simp [at0,acceptedAt,h]

theorem forced_mass (a : ℝ≥0∞) (ha : a ≤ 1) (l : L) :
    (rowLaw' L a ha).real (forcedDirection l) = a.toReal/(Fintype.card L:ℝ) := by
  let ν := proposalLaw (L := L) a ha
  let C := acceptedAt (fun _ : L => false) l
  have eq : forcedDirection l = hits (∅ : Set (L × Bool)) C 0 := by
    ext v
    constructor
    · intro ok k hk
      have k0 : k=0 := by simpa using hk
      subst k
      have at0 : v 0=(l,true) := ok
      simp [at0,C,acceptedAt]
    · intro ok
      have h := ok 0 (by simp : 0 ∈ (Finset.range (0+1) : Set ℕ))
      change v 0=(l,true)
      simpa [C,acceptedAt,Prod.ext_iff] using h
  rw [measureReal_def,eq,hitLaw ν _ _ MeasurableSet.empty (Set.to_countable C).measurableSet]
  simp [C,ν,acceptedWeight,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]

/-- A lower bound for the joint probability of the observed direction and
a forcing first proposal. This works for every initial marking. -/
theorem forced_joint_lower (a : ℝ≥0∞) (ha : a ≤ 1) (ap : 0<a) (old : L → Bool) (l : L) :
    a.toReal^2 * (rowLaw' L a ha).real (directionEvent old l) ≤
      (rowLaw' L a ha).real (directionEvent old l ∩ forcedDirection l) := by
  let w (u : L) : ℝ≥0∞ := if old u then 1 else a
  let c (u : L) := (w u).toReal
  have af := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have av : 0<a.toReal := ENNReal.toReal_pos ap.ne' af
  have a1 : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have wf (u : L) : w u ≠ ⊤ := by dsimp [w]; split <;> simp_all
  have lo (u : L) : a.toReal ≤ c u := by
    dsimp [c,w]; split <;> simp_all [ENNReal.toReal_le_toReal af ENNReal.one_ne_top]
  have hi (u : L) : c u ≤ 1 := by
    dsimp [c,w]; split <;> simp_all
  have dpos : (0:ℝ)< Fintype.card L := by exact_mod_cast Fintype.card_pos
  have total : (Fintype.card L:ℝ)*a.toReal ≤ ∑ u, c u := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun u _ => lo u)
  have pos : 0<∑ u,c u := (mul_pos dpos av).trans_le total
  have law : (rowLaw' L a ha).real (directionEvent old l) = c l/(∑ u,c u) := by
    have eq : rowLaw' L a ha (directionEvent old l) = w l / ∑ u,w u := (genuineJumpLaw old a ha ap).1 l
    rw [measureReal_def,eq,ENNReal.toReal_div,ENNReal.toReal_sum (fun u _ => wf u)]
  rw [Set.inter_eq_right.mpr (forced_subset old l),forced_mass,law]
  rw [← mul_div_assoc,div_le_div_iff₀ pos dpos]
  nlinarith only [mul_le_mul_of_nonneg_left total av.le,
    mul_le_mul_of_nonneg_left (hi l) (mul_nonneg (sq_nonneg a.toReal) dpos.le)]

/-- A prescribed direction path determines the marks before each departure.
For its selected departures, demanding a forcing first proposal costs at most
one factor `a²` per selected departure. -/
theorem forced_path_lower {n : ℕ} (a : ℝ≥0∞) (ha : a ≤ 1) (ap : 0<a)
    (old : Fin n → L → Bool) (path : Fin n → L) (visits : Finset (Fin n)) :
    let μ := Measure.pi (fun _ : Fin n => rowLaw' L a ha)
    let pathEvent := Set.pi Set.univ (fun j => directionEvent (old j) (path j))
    let forced := Set.pi (visits : Set (Fin n)) (fun j => forcedDirection (path j))
    (a.toReal^2)^visits.card * μ.real pathEvent ≤ μ.real (pathEvent ∩ forced) := by
  intro μ pathEvent forced
  let D (j : Fin n) := directionEvent (old j) (path j)
  let F (j : Fin n) := forcedDirection (path j)
  let S (j : Fin n) := if j ∈ visits then D j ∩ F j else D j
  have rect : pathEvent ∩ forced = Set.pi Set.univ S := by
    ext v
    change ((∀ j ∈ (Set.univ : Set (Fin n)), v j ∈ D j) ∧
      (∀ j ∈ visits, v j ∈ F j)) ↔ ∀ j ∈ (Set.univ : Set (Fin n)), v j ∈ S j
    simp only [Set.mem_univ,true_implies]
    constructor
    · rintro ⟨h,k⟩ j
      by_cases hj : j ∈ visits
      · simpa [S,hj,h j] using k j hj
      · simpa [S,hj] using h j
    · intro h
      constructor
      · intro j; have loc := h j
        by_cases hj : j ∈ visits
        · exact (show v j ∈ D j ∩ F j by simpa [S,hj] using loc).1
        · simpa [S,hj] using loc
      · intro j hj
        exact (show v j ∈ D j ∩ F j by simpa [S,hj] using h j).2
  have product (E : Fin n → Set (Row L)) : μ.real (Set.pi Set.univ E) = ∏ j,(rowLaw' L a ha).real (E j) := by
    simp only [μ,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  let f (j : Fin n) := if j ∈ visits then a.toReal^2 else 1
  have factor : (∏ j, f j) = (a.toReal^2)^visits.card := by classical simp [f]
  rw [rect,product D,product S,← factor,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro j _; exact mul_nonneg (by dsimp [f]; split <;> positivity) ENNReal.toReal_nonneg
  · intro j _
    by_cases hj : j ∈ visits
    · simpa [S,D,F,f,hj] using forced_joint_lower a ha ap (old j) (path j)
    · simp [S,f,hj]

#print axioms forced_mass
#print axioms forced_joint_lower
#print axioms forced_path_lower
end GenuineJump
end ORRW.Theorem11.GridCoupling
